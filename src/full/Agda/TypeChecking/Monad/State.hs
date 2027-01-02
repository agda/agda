-- | Lenses for 'TCState' and more.

module Agda.TypeChecking.Monad.State where

import qualified Control.Exception as E

import Control.DeepSeq           (rnf)
import Control.Exception         (evaluate)
import Control.Monad.Trans       (MonadIO, liftIO)
import Control.Monad.Trans.Maybe (MaybeT(MaybeT), runMaybeT)

import Data.Maybe
import qualified Data.EnumMap.Strict as EnumMap
import qualified Data.HashMap.Strict as HMap
import qualified Data.Map as Map
import Data.Set (Set)
import qualified Data.Set as Set

import Agda.Benchmarking

import Agda.Compiler.Backend.Base (pattern Backend, backendName, mayEraseType)

import Agda.Interaction.Library ( classifyBuiltinModule_ )
import Agda.Interaction.Response
  (InteractionOutputCallback, Response)

import Agda.Syntax.Common
import Agda.Syntax.Scope.Base
import qualified Agda.Syntax.Concrete.Name as C
import Agda.Syntax.Abstract (PatternSynDefn, PatternSynDefns)
import Agda.Syntax.Abstract.PatternSynonyms
import Agda.Syntax.TopLevelModuleName
import Agda.Syntax.Common.Pretty
import Agda.Syntax.Abstract.Name
import Agda.Syntax.Internal
import Agda.Syntax.Position

import Agda.TypeChecking.Monad.Base
import Agda.TypeChecking.Warnings

import Agda.TypeChecking.Monad.Debug (reportS, reportSDoc, reportSLn, verboseS)
import Agda.TypeChecking.Positivity.Occurrence
import Agda.TypeChecking.CompiledClause

import qualified Agda.Utils.BiMap as BiMap
import qualified Agda.Utils.List1 as List1
import Agda.Utils.FileId ( File, getIdFile, registerFileId' )
import Agda.Utils.Atomic
import Agda.Utils.Maybe
import Agda.Utils.Monad
import Agda.Utils.Tuple
import Agda.Utils.Lens
import Agda.Utils.Tuple.Strict (Pair(..))
import Agda.Utils.Tuple.Strict qualified as Strict
import Agda.Utils.Maybe.Strict qualified as Strict

import Agda.Utils.Impossible
import qualified Control.Monad.Catch as Catch

-- | Resets the non-persistent part of the type checking state.

resetState :: TCM ()
resetState = modifyTC \ s -> initStateFromPersistentState (s ^. lensPersistentState)

-- | Resets all of the type checking state.
--
--   Keep only the session state (backend information, 'Benchmark', file ids).

resetAllState :: TCM ()
resetAllState = modifyTC \ s -> initStateFromSessionState (stPersistentSession (stPersistentState s))

-- | Set the 'TCState', preserving any parts of the state which should
-- persist through speculation (e.g., statistics).
putTCPreservingStats :: TCState -> TCM ()
putTCPreservingStats = bracket_ get put . putTC where
  get = useTC stStatistics
  put = setTCLens stStatistics

-- | Restore 'TCState' after performing subcomputation.
--
-- Parts of the state which should not be reset on speculation (e.g.,
-- statistics) will not be reset.
localTCState :: TCM a -> TCM a
localTCState = bracket_ getTC putTCPreservingStats

-- | Same as 'localTCState', but also returns the state in which we were
-- just before reverting it.
localTCStateSaving :: TCM a -> TCM (a, TCState)
localTCStateSaving compute = localTCState $ liftA2 (,) compute getTC

-- | Same as 'localTCState' but keep all warnings.
localTCStateSavingWarnings :: TCM a -> TCM a
localTCStateSavingWarnings compute = do
  (result, newState) <- localTCStateSaving compute
  modifyTC $ over stTCWarnings $ const $ newState ^. stTCWarnings
  return result

-- | A fresh TCM instance.
--
-- The computation is run in a fresh state, with the exception that
-- the persistent state is preserved. If the computation changes the
-- state, then these changes are ignored, except for changes to the
-- persistent state. (Changes to the persistent state are also ignored
-- if errors other than type errors or IO exceptions are encountered.)

freshTCM :: TCM a -> TCM (Either TCErr a)
freshTCM m = do

  -- Run m in fresh TCM that only kept the current persistent state.
  ps <- useTC lensPersistentState
  let s0 = initStateFromPersistentState ps
  r <- liftIO $ (Right <$> runTCM initEnv s0 m) `E.catch` (return . Left)

  -- Keep m's changes to the persistent state, if possible.
  let keepPersistent s = setTCLens lensPersistentState $ s ^. lensPersistentState
  case r of
    Right (a, s) -> Right a <$ keepPersistent s
    Left err -> Left err <$
      case err of
        TypeError { tcErrState = s } -> keepPersistent s
        IOException (Just s) _ _     -> keepPersistent s
        IOException Nothing  _ _     -> return ()
        GenericException _           -> return ()
        ParserError _                -> return ()
        PatternErr _                 -> return ()

---------------------------------------------------------------------------
-- * Lens for persistent states and its fields
---------------------------------------------------------------------------

updatePersistentState
  :: (PersistentTCState -> PersistentTCState) -> (TCState -> TCState)
updatePersistentState f s = s { stPersistentState = f (stPersistentState s) }

modifyPersistentState :: (PersistentTCState -> PersistentTCState) -> TCM ()
modifyPersistentState = modifyTC . updatePersistentState

-- | Lens for 'stAccumStatistics'.

lensAccumStatisticsP :: Lens' PersistentTCState Statistics
lensAccumStatisticsP f s = f (stAccumStatistics s) <&> \ a ->
  s { stAccumStatistics = a }

lensAccumStatistics :: Lens' TCState Statistics
lensAccumStatistics =  lensPersistentState . lensAccumStatisticsP

---------------------------------------------------------------------------
-- * Scope
---------------------------------------------------------------------------

{-# INLINE getScope #-}
-- | Get the current scope.
getScope :: ReadTCState m => m ScopeInfo
getScope = useR stScope

{-# INLINE setScope #-}
-- | Set the current scope.
setScope :: ScopeInfo -> TCM ()
setScope scope = modifyScope (const scope)

{-# INLINE modifyScope #-}
-- | Modify the current scope without updating the inverse maps.
modifyScope :: MonadTCState m => (ScopeInfo -> ScopeInfo) -> m ()
modifyScope f = stScope `modifyTCLens` f

{-# INLINE recomputeInverseScope #-}
-- | Recompute inverse names, inverse modules and InScopeSet-s.
recomputeInverseScope :: MonadTCState m => m ()
recomputeInverseScope = modifyScope recomputeInverseScope'

{-# INLINE useScope #-}
-- | Get a part of the current scope.
useScope :: ReadTCState m => Lens' ScopeInfo a -> m a
useScope l = useR $ stScope . l

{-# INLINE locallyScope #-}
-- | Run a computation in a modified scope.
locallyScope :: ReadTCState m => Lens' ScopeInfo a -> (a -> a) -> m b -> m b
locallyScope l = locallyTCState $ stScope . l

{-# INLINE withScope #-}
-- | Run a computation in a local scope.
withScope :: ReadTCState m => ScopeInfo -> m a -> m (a, ScopeInfo)
withScope s m = locallyTCState stScope (const s) $ (,) <$> m <*> getScope

{-# INLINE evalWithScope #-}
-- | Same as 'withScope', but discard the scope from the computation.
evalWithScope :: ReadTCState m => ScopeInfo -> m a -> m a
evalWithScope s m = fst <$> withScope s m

-- | Discard any changes to the scope by a computation.
localScope :: TCM a -> TCM a
localScope m = do
  scope <- getScope
  x <- m
  setScope scope
  return x

-- | Scope error.
notInScopeError :: C.QName -> TCM a
notInScopeError x = do
  printScope "unbound" 25 ""
  typeError $ NotInScope x

notInScopeWarning :: C.QName -> TCM ()
notInScopeWarning x = do
  printScope "unbound" 25 ""
  warning $ NotInScopeW x

-- | Debug print the scope.
printScope :: String -> Int -> String -> TCM ()
printScope tag v s = verboseS ("scope." ++ tag) v $ do
  scope <- getScope
  reportS ("scope." ++ tag) v $ vcat [ text s, pretty scope ]

---------------------------------------------------------------------------
-- * Signature
---------------------------------------------------------------------------

-- ** Lens for 'stSignature' and 'stImports'

{-# INLINE modifySignature  #-}
modifySignature :: MonadTCState m => (Signature -> Signature) -> m ()
modifySignature f = stSignature `modifyTCLens` f

{-# INLINE modifyImportedSignature #-}
modifyImportedSignature :: MonadTCState m => (Signature -> Signature) -> m ()
modifyImportedSignature f = stImports `modifyTCLens` f

{-# INLINE getSignature #-}
getSignature :: ReadTCState m => m Signature
getSignature = useR stSignature

{-# INLINE modifyGlobalSignature #-}
-- | The same caveats as with |modifyGlobalDefinition|, applied changes will not
-- persist outside the current module!
modifyGlobalSignature ::
  MonadTCState m
  => (Signature -> Signature)
       -- ^ Function to map over the signatures
  -> m ()
modifyGlobalSignature f = do
  modifySignature f
  modifyImportedSignature f

{-# SPECIALIZE modifyGlobalDefinition :: QName -> (Definition -> Definition) -> TCM () #-}
-- | Update a possibly imported definition. Warning: changes made to imported
--   definitions (during type checking) will not persist outside the current
--   module. This function is currently used to update the compiled
--   representation of a function during compilation.
modifyGlobalDefinition :: MonadTCState m => QName -> (Definition -> Definition) -> m ()
modifyGlobalDefinition q f = do
  modifySignature         $ updateDefinition q f
  modifyImportedSignature $ updateDefinition q f

{-# INLINE setSignature #-}
setSignature :: MonadTCState m => Signature -> m ()
setSignature sig = modifySignature $ const sig

{-# SPECIALIZE withSignature :: Signature -> TCM a -> TCM a #-}
-- | Run some computation in a different signature, restore original signature.
withSignature :: (ReadTCState m, MonadTCState m) => Signature -> m a -> m a
withSignature sig m = do
  sig0 <- getSignature
  setSignature sig
  r <- m
  setSignature sig0
  return r

-- ** Modifiers for rewrite rules
addRewriteRulesFor ::
     QName
       -- ^ Head symbol of rewrite rules
  -> GlobalRewriteRules
       -- ^ Rewrite rules
  -> [QName]
       -- ^ Matchable symbols
  -> TCM ()
addRewriteRulesFor f rews matchables = do
  modifySignature $ over sigRewriteRules $ HMap.insertWith mappend f rews
  modifyGlobalSignature $ updateDefinitions $ updateDefsForRewrites f rews matchables

updateDefsForRewrites ::
     QName
        -- ^ Head symbol of rewrite rules
  -> GlobalRewriteRules
        -- ^ Rewrites
  -> [QName]
        -- ^ Matchable symbols
  -> Definitions
        -- ^ Definitions we need to update
  -> Definitions
        -- ^ Updated definitions
updateDefsForRewrites f rews matchables
  = HMap.adjust (updateTheDef setNotInjective . setCopatternLHS) f
  . setMatchableSymbols' f matchables
    where
      setNotInjective def@Function{} = def { funInv = NotInjective }
      setNotInjective def            = def

      setCopatternLHS =
        updateDefCopatternLHS (|| any grHasProjectionPattern rews)

setMatchableSymbols ::
     QName
       -- ^ Head symbol
  -> [QName]
       -- ^ Matchable symbols
  -> Signature
       -- ^ Current signature
  -> Signature
       -- ^ Updated signature
setMatchableSymbols f matchables
  = updateDefinitions $ setMatchableSymbols' f matchables

setMatchableSymbols' ::
     QName
       -- ^ Head symbol
  -> [QName]
       -- ^ Matchable symbols
  -> Definitions
       -- ^ Current definitions
  -> Definitions
       -- ^ Updated definitions
setMatchableSymbols' f matchables =
  foldr ((.) . (\g -> HMap.adjust setMatchable g)) id matchables
    where
      setMatchable def = def { defMatchable = Set.insert f $ defMatchable def }

-- ** 'modify' methods for the signature

modifyRecEta :: MonadTCState m => QName -> (EtaEquality -> EtaEquality) -> m ()
modifyRecEta q f =
  modifySignature $ updateDefinition q $ over (lensTheDef . lensRecord . lensRecEta) f

-- ** Modifiers for parts of the signature

lookupDefinition :: QName -> Signature -> Maybe Definition
lookupDefinition q sig = HMap.lookup q $ sig ^. sigDefinitions

updateDefinitions :: (Definitions -> Definitions) -> Signature -> Signature
updateDefinitions = over sigDefinitions

updateDefinition :: QName -> (Definition -> Definition) -> Signature -> Signature
updateDefinition q f = updateDefinitions $ HMap.adjust f q

updateTheDef :: (Defn -> Defn) -> (Definition -> Definition)
updateTheDef f def = def { theDef = f (theDef def) }

updateDefType :: (Type -> Type) -> (Definition -> Definition)
updateDefType f def = def { defType = f (defType def) }

updateDefArgOccurrences :: ([Occurrence] -> [Occurrence]) -> (Definition -> Definition)
updateDefArgOccurrences f def = def { defArgOccurrences = f (defArgOccurrences def) }

updateDefPolarity :: ([Polarity] -> [Polarity]) -> (Definition -> Definition)
updateDefPolarity f def = def { defPolarity = f (defPolarity def) }

updateDefCompiledRep :: (CompiledRepresentation -> CompiledRepresentation) -> (Definition -> Definition)
updateDefCompiledRep f def = def { defCompiledRep = f (defCompiledRep def) }

addCompilerPragma :: BackendName -> CompilerPragma -> Definition -> Definition
addCompilerPragma backend pragma = updateDefCompiledRep $ Map.insertWith (++) backend [pragma]

updateFunClauses :: ([Clause] -> [Clause]) -> (Defn -> Defn)
updateFunClauses f def@Function{ funClauses = cs} = def { funClauses = f cs }
updateFunClauses f _                              = __IMPOSSIBLE__

updateCovering :: ([Clause] -> [Clause]) -> (Defn -> Defn)
updateCovering f def@Function{ funCovering = cs} = def { funCovering = f cs }
updateCovering f _                               = __IMPOSSIBLE__

updateCompiledClauses :: (Maybe CompiledClauses -> Maybe CompiledClauses) -> (Defn -> Defn)
updateCompiledClauses f def@Function{ funCompiled = cc} = def { funCompiled = f cc }
updateCompiledClauses f _                              = __IMPOSSIBLE__

updateDefCopatternLHS :: (Bool -> Bool) -> Definition -> Definition
updateDefCopatternLHS f def@Defn{ defCopatternLHS' = b } = def { defCopatternLHS' = f b }

updateDefBlocked :: (Blocked_ -> Blocked_) -> Definition -> Definition
updateDefBlocked f def@Defn{ defBlocked = b } = def { defBlocked = f b }

---------------------------------------------------------------------------
-- * File identification
---------------------------------------------------------------------------

-- | Translate an absolute path to a file id, and register a new file id
--   if the path has not seen before.
--   Also register whether the path belongs to one of Agda's builtin modules.
--
registerFileIdWithBuiltin :: File -> FileDictWithBuiltins -> (FileId, FileDictWithBuiltins)
registerFileIdWithBuiltin f (FileDictWithBuiltins d b primLibDir) =
  (fi, FileDictWithBuiltins d' b' primLibDir)
  where
    ((fi, new), d') = registerFileId' f d
    b' = case classifyBuiltinModule_ primLibDir f of
      Nothing -> b
      Just c  -> EnumMap.insert fi c b

instance (MonadIO m, Catch.MonadMask m) => MonadFileId (TCMT m) where
  fileFromId fi = useSession lensFileDict <&> (`getIdFile` fi)
  idFromFile = stateSessionLens lensFileDict . registerFileIdWithBuiltin

instance MonadFileId ReduceM where
  fileFromId fi = useSession lensFileDict <&> (`getIdFile` fi)
  idFromFile = __IMPOSSIBLE__
    -- we cannot write to the state here, so we cannot do sth like
    -- stateTCLens stFileDict . registerFileIdWithBuiltin

-- | Does the given 'FileId' belong to one of Agda's builtin modules?

{-# INLINABLE isBuiltinModule #-}
isBuiltinModule :: ReadTCState m => FileId -> m (Maybe IsBuiltinModule)
isBuiltinModule fi = EnumMap.lookup fi <$> useSession lensBuiltinModuleIds

-- | Does the given 'FileId' belong to one of Agda's builtin modules that only uses safe postulates?
--
-- Implies @isJust . 'isBuiltinModule'@.

{-# INLINABLE isBuiltinModuleWithSafePostulates #-}
isBuiltinModuleWithSafePostulates :: ReadTCState m => FileId -> m Bool
isBuiltinModuleWithSafePostulates fi = do
  isBuiltinModule fi <&> \case
    Nothing                                -> False
    Just IsBuiltinModule                   -> False
    Just IsBuiltinModuleWithSafePostulates -> True
    Just IsAgdaPrimitive                   -> True
    Just IsAgdaPrimitiveCubical            -> True

-- | Is the current module, if any, a builtin module that only uses
-- safe postulates?

{-# INLINABLE currentModuleIsBuiltinModuleWithSafePostulates #-}
currentModuleIsBuiltinModuleWithSafePostulates ::
  ReadTCState m => m Bool
currentModuleIsBuiltinModuleWithSafePostulates = do
  f <- useTC stFileId
  case f of
    Strict.Nothing -> return False
    Strict.Just f  -> isBuiltinModuleWithSafePostulates f

---------------------------------------------------------------------------
-- * Top level module
---------------------------------------------------------------------------

-- | Tries to convert a raw top-level module name to a top-level
-- module name.

topLevelModuleName :: RawTopLevelModuleName -> TCM TopLevelModuleName
topLevelModuleName raw = do
  (BiMap.lookup raw <$> useR stTopLevelModuleNames) >>= \case
    Just hash -> return (unsafeTopLevelModuleName raw hash)
    Nothing   -> do
      let hash = hashRawTopLevelModuleName raw
      when (hash == noModuleNameHash) $ typeError $ ModuleNameHashCollision raw Nothing
      (BiMap.invLookup hash <$> useR stTopLevelModuleNames) >>= \case
        raw'@Just{} -> typeError $ ModuleNameHashCollision raw raw'
        Nothing -> do
          stTopLevelModuleNames `modifyTCLens'`
            BiMap.insert (killRange raw) hash
          return (unsafeTopLevelModuleName raw hash)

-- | Set the top-level module. This affects the global module id of freshly
--   generated names.

setTopLevelModule :: TopLevelModuleName -> TCM ()
setTopLevelModule top = do
  let hash = moduleNameId top
  stFreshNameId `setTCLens'` NameId 0 hash
  stFreshOpaqueId `setTCLens'` OpaqueId 0 hash
  stFreshMetaId `setTCLens'`
    MetaId { metaId     = 0
           , metaModule = hash
           }

-- | The name of the current top-level module, if any.
{-# SPECIALIZE
    currentTopLevelModule :: TCM (Maybe TopLevelModuleName) #-}
{-# SPECIALIZE
    currentTopLevelModule :: ReduceM (Maybe TopLevelModuleName) #-}
{-# INLINABLE currentTopLevelModule #-}
currentTopLevelModule ::
  (MonadTCEnv m, ReadTCState m) => m (Maybe TopLevelModuleName)
currentTopLevelModule = do
  useR stCurrentModule >>= \case
    Strict.Just (_ :!: top) -> return (Just top)
    Strict.Nothing          -> listToMaybe <$> viewTC eImportStack

-- | Use a different top-level module for a computation. Used when generating
--   names for imported modules.
withTopLevelModule :: TopLevelModuleName -> TCM a -> TCM a
withTopLevelModule x m = do
  nextN <- useTC stFreshNameId
  nextM <- useTC stFreshMetaId
  nextO <- useTC stFreshOpaqueId
  setTopLevelModule x
  y <- m
  stFreshMetaId `setTCLens` nextM
  stFreshNameId `setTCLens` nextN
  stFreshOpaqueId `setTCLens` nextO
  return y

{-# SPECIALIZE currentModuleNameHash :: TCM ModuleNameHash #-}
{-# INLINABLE currentModuleNameHash #-}
currentModuleNameHash :: ReadTCState m => m ModuleNameHash
currentModuleNameHash = do
  NameId _ h <- useTC stFreshNameId
  return h

-- | Get a function that completes 'TopLevelModuleName's
--   with their 'SourceFile' to 'TopLevelModuleNameWithSourceFile's.
topLevelModuleNameWithSourceFileCompleter :: ReadTCState m
  => m (TopLevelModuleName -> TopLevelModuleNameWithSourceFile)
topLevelModuleNameWithSourceFileCompleter = do
  ModuleToSource _dict m2s <- useSession lensModuleToSource
  return \ m -> TopLevelModuleNameWithSourceFile m $ Map.findWithDefault __IMPOSSIBLE__ m m2s

---------------------------------------------------------------------------
-- * Backends and foreign code
---------------------------------------------------------------------------

-- | Look for a backend of the given name.

{-# INLINABLE lookupBackend #-}
lookupBackend :: ReadTCState m => BackendName -> m (Maybe Backend)
lookupBackend name = useSession lensBackends <&> \ backends ->
  listToMaybe [ b | b@(Backend b') <- backends, backendName b' == name ]

-- | Get the currently active backend (if any).

activeBackend :: TCM (Maybe Backend)
activeBackend = runMaybeT $ do
  bname <- MaybeT $ viewTC eActiveBackendName
  lift $ fromMaybe __IMPOSSIBLE__ <$> lookupBackend bname

-- | Ask the active backend whether a type may be erased.
--   See issue #3732.

activeBackendMayEraseType :: QName -> TCM Bool
activeBackendMayEraseType q = do
  Backend b <- fromMaybe __IMPOSSIBLE__ <$> activeBackend
  mayEraseType b q

addForeignCode :: BackendName -> String -> TCM ()
addForeignCode backend code = do
  r <- viewTC eRange -- can't use TypeChecking.Monad.Trace.getCurrentRange without cycle
  modifyTCLens (stForeignCode . key backend) $
    Just . ForeignCodeStack . (ForeignCode r code :) . maybe [] getForeignCodeStack

---------------------------------------------------------------------------
-- * Interaction output callback
---------------------------------------------------------------------------

{-# INLINE getInteractionOutputCallback #-}
getInteractionOutputCallback :: ReadTCState m => m InteractionOutputCallback
getInteractionOutputCallback = useSession lensInteractionOutputCallback

appInteractionOutputCallback :: Response -> TCM ()
appInteractionOutputCallback r = getInteractionOutputCallback >>= \ cb -> cb r

setInteractionOutputCallback :: InteractionOutputCallback -> TCM ()
setInteractionOutputCallback = setSession lensInteractionOutputCallback

---------------------------------------------------------------------------
-- * Pattern synonyms
---------------------------------------------------------------------------

{-# INLINABLE getPatternSyns #-}
getPatternSyns :: ReadTCState m => m PatternSynDefns
getPatternSyns = useR stPatternSyns

setPatternSyns :: PatternSynDefns -> TCM ()
setPatternSyns m = modifyPatternSyns (const m)

-- | Lens for 'stPatternSyns'.
modifyPatternSyns :: (PatternSynDefns -> PatternSynDefns) -> TCM ()
modifyPatternSyns f = stPatternSyns `modifyTCLens` f

{-# INLINABLE getPatternSynImports #-}
getPatternSynImports :: ReadTCState m => m PatternSynDefns
getPatternSynImports = useR stPatternSynImports

-- | Get both local and imported pattern synonyms
getAllPatternSyns :: ReadTCState m => m PatternSynDefns
getAllPatternSyns = Map.union <$> getPatternSyns <*> getPatternSynImports

lookupPatternSyn :: AmbiguousQName -> TCM PatternSynDefn
lookupPatternSyn ambX = do
  let xs = getAmbiguous ambX
  defs <- traverse lookupSinglePatternSyn xs
  case mergePatternSynDefs defs of
    Just def   -> return def
    Nothing    -> typeError $ CannotResolveAmbiguousPatternSynonym $ List1.zip xs defs

lookupSinglePatternSyn :: QName -> TCM PatternSynDefn
lookupSinglePatternSyn x = do
    s <- getPatternSyns
    case Map.lookup x s of
        Just d  -> return d
        Nothing -> do
            si <- getPatternSynImports
            case Map.lookup x si of
                Just d  -> return d
                Nothing -> notInScopeError $ qnameToConcrete x

---------------------------------------------------------------------------
-- * Instance definitions
---------------------------------------------------------------------------

-- | Lens for 'stInstanceDefs'.
updateInstanceDefs :: (TempInstanceTable -> TempInstanceTable) -> (TCState -> TCState)
updateInstanceDefs = over stInstanceDefs

modifyInstanceDefs :: (TempInstanceTable -> TempInstanceTable) -> TCM ()
modifyInstanceDefs = modifyTC . updateInstanceDefs

getAllInstanceDefs :: TCM TempInstanceTable
getAllInstanceDefs = do
  (table, xs) <- useTC stInstanceDefs
  itable <- useTC (stImports . sigInstances)
  let table' = table <> itable
  () <- liftIO $ evaluate (rnf table')
  return (table', xs)

getAnonInstanceDefs :: TCM (Set QName)
getAnonInstanceDefs = snd <$> getAllInstanceDefs

-- | Remove an instance from the set of unresolved instances.
clearUnknownInstance :: QName -> TCM ()
clearUnknownInstance q = modifyInstanceDefs $ second $ Set.delete q

-- | Add an instance whose type is still unresolved.
addUnknownInstance :: QName -> TCM ()
addUnknownInstance x = do
  reportSLn "tc.decl.instance" 10 $
    "adding definition " ++ prettyShow x ++
    " to the instance table (the type is not yet known)"
  modifyInstanceDefs $ second $ Set.insert x
