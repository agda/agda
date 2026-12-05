-- {-# OPTIONS_GHC -ddump-simpl -dsuppress-all -dno-suppress-type-signatures -ddump-to-file -dno-typeable-binds #-}

module Agda.TypeChecking.Monad.Context where

import Data.Text (Text)
import qualified Data.Text as T

import Control.Monad                ( (<=<), forM, when )
import Control.Monad.Except
import Control.Monad.Reader
import Control.Monad.State
import Control.Monad.Trans.Control  ( MonadTransControl(..), liftThrough )
import Control.Monad.Trans.Except ( throwE )
import Control.Monad.Trans.Identity ( IdentityT )
import Control.Monad.Trans.Maybe

import Data.Foldable
import qualified Data.HashMap.Strict as HMap
import qualified Data.IntMap as IntMap
import qualified Data.List as List
import qualified Data.Map as Map
import qualified Data.Set as Set
import Data.Set (Set)

import Agda.Syntax.Abstract.Name
import Agda.Syntax.Common
import Agda.Syntax.Common.Pretty
import Agda.Syntax.Concrete.Name (NameInScope(..), LensInScope(..), nameRoot, nameToRawName)
import Agda.Syntax.Concrete.Name qualified as C
import Agda.Syntax.Internal
import Agda.Syntax.Position
import Agda.Syntax.Scope.Base

import Agda.TypeChecking.Free (Free, freeVarList)
import Agda.TypeChecking.Monad.Base
import Agda.TypeChecking.Monad.Debug
import Agda.TypeChecking.Substitute
import Agda.TypeChecking.Monad.Open
import Agda.TypeChecking.Monad.State
import Agda.TypeChecking.Warnings (warning, MonadWarning)

import Agda.Utils.Function
import Agda.Utils.Functor
import Agda.Utils.Impossible
import Agda.Utils.Lens
import Agda.Utils.List
import Agda.Utils.ListT
import Agda.Utils.List1 (List1, pattern (:|))
import qualified Agda.Utils.List1 as List1
import qualified Agda.Utils.Set1 as Set1
import Agda.Utils.Maybe
import Agda.Utils.Monad (mzero, void, MonadPlus)
import Agda.Utils.Null (empty)
import Agda.Utils.Size
import Agda.Utils.Tuple
import Agda.Utils.Update
import Agda.Utils.Writer ( WriterT )


import Agda.Utils.StrictReader qualified as Strict
import Agda.Utils.StrictWriter qualified as Strict
import Agda.Utils.StrictState  qualified as Strict

import Agda.Utils.Impossible
import Agda.Utils.CallStack (HasCallStack)


-- * Modifying the context

-- | Modify a 'Context' in a computation.  Warning: does not update
--   the checkpoints. Use @updateContext@ instead.
{-# INLINE unsafeModifyContext #-}
unsafeModifyContext :: MonadTCEnv tcm => (Context -> Context) -> tcm a -> tcm a
unsafeModifyContext f = localTC (over eContext f)

-- | Turn a context into a flat telescope: all entries live in the whole context.
-- @
--    (Γ : Context) -> [Type Γ]
-- @
flattenContext :: Context -> [ContextEntry]
flattenContext = loop 1 [] . cxEntries
  where
    loop n tel []       = tel
    loop n tel (ce:ctx) = loop (n + 1) (raise n ce : tel) ctx

-- | Remove all local rewrite rules (unsafe!)
clearLocalRewriteRules :: MonadAddContext tcm => tcm a -> tcm a
clearLocalRewriteRules = locallyTC eLocalRewriteRules (const empty)

-- | Remove and re-add all local rewrite rules
refreshLocalRewriteRules :: MonadAddContext tcm => tcm a -> tcm a
refreshLocalRewriteRules ret = clearLocalRewriteRules $ do
  doms <- mapMaybe (rewDom . ceType) . flattenContext <$> getContext
  foldr addRewDom ret doms

{-# INLINE modifyContextInfo #-}
-- | Modify the 'Dom' part of context entries.
modifyContextInfo :: MonadTCEnv tcm => (forall e. Dom e -> Dom e) -> tcm a -> tcm a
modifyContextInfo f = unsafeModifyContext $ fmap $ \case
    (CtxVar x a)   -> CtxVar x (f a)

-- | Change to top (=empty) context. Resets the checkpoints.
{-# INLINE inTopContext #-}
inTopContext :: (MonadTCEnv tcm, ReadTCState tcm) => tcm a -> tcm a
inTopContext cont =
  unsafeModifyContext (const CxEmpty)
        $ locallyTC eCurrentCheckpoint (const 0)
        $ locallyTC eCheckpoints (const $ Map.singleton 0 IdS)
        $ locallyScope scopeLocals (const [])
        $ locallyTC eLetBindings (const Map.empty)
        $ locallyTC eLocalRewriteRules (const empty)
        $ withoutModuleCheckpoints
        $ cont

-- | Change to top (=empty) context, but don't update the checkpoints. Totally
--   not safe!
{-# INLINE unsafeInTopContext #-}
unsafeInTopContext :: (MonadTCEnv m, ReadTCState m) => m a -> m a
unsafeInTopContext cont =
  locallyScope scopeLocals (const []) $
  locallyTC eLocalRewriteRules (const empty) $
    unsafeModifyContext (const CxEmpty) cont

-- | Delete the last @n@ bindings from the context.
--
--   Doesn't update checkpoints! Use `escapeContext` or `updateContext
--   rho (drop n)` instead, for an appropriate substitution `rho`.
{-# INLINE unsafeEscapeContext #-}
unsafeEscapeContext :: MonadTCM tcm => Int -> tcm a -> tcm a
unsafeEscapeContext n = unsafeModifyContext $ cxDrop n

{-# INLINE escapeContext #-}
-- | Delete the last @n@ bindings from the context. Any occurrences of
--   these variables are replaced with the given @err@.
--
--   Does not (currently) delete local rewrite rules (but perhaps it should)
escapeContext :: MonadAddContext m => Impossible -> Int -> m a -> m a
escapeContext err n = updateContext (strengthenS err n) $ cxDrop n

-- * Manipulating checkpoints --

-- {-# NOINLINE checkpoint' #-}
-- checkpoint' :: Substitution -> TCM a -> TCM a
-- checkpoint' = checkpoint

{-# INLINE checkpoint #-}
-- | Add a new checkpoint. Do not use directly!
--   Also updates head symbols of local rewrite rules with variable heads
checkpoint :: Substitution -> TCM a -> TCM a
checkpoint sub k = do
  unlessDebugPrinting $ reportSLn "tc.cxt.checkpoint" 105 $ "New checkpoint {"
  old <- viewTC eCurrentCheckpoint
  tc <- getTC
  let oldChkpts = tc ^. stModuleCheckpoints
  let chkpt     = tc ^. freshLens
  putTC $! tc & freshLens .~ (nextFresh' chkpt)

  unlessDebugPrinting $ verboseS "tc.cxt.checkpoint" 105 $ do
    cxt <- getContextTelescope
    cps <- viewTC eCheckpoints
    let cps' = Map.insert chkpt IdS $ fmap (applySubst sub) cps
        prCps cps = vcat [ pshow c <+> ": " <+> pretty s | (c, s) <- Map.toList cps ]
    reportS "tc.cxt.checkpoint" 105 $ nest 2 $ vcat
      [ "old =" <+> pshow old
      , "new =" <+> pshow chkpt
      , "sub =" <+> pretty sub
      , "cxt =" <+> pretty cxt
      , "mods =" <+> pretty oldChkpts
      , "old substs =" <+> prCps cps
      , "new substs =" <?> prCps cps'
      ]

  x <- localTC (  set eCurrentCheckpoint chkpt
                . over eCheckpoints (Map.insert chkpt IdS . fmap (applySubst sub))
                . over eLocalRewriteRules (updateLocalRewriteHeads sub)
               )
               k

  unlessDebugPrinting $ verboseS "tc.cxt.checkpoint" 105 $ do
    newChkpts <- useTC stModuleCheckpoints
    reportS "tc.cxt.checkpoint" 105 $ nest 2 $
      "mods before unwind =" <+> pretty newChkpts

  -- Set the checkpoint for introduced modules to the old checkpoint when the
  -- new one goes out of scope. #2897: This isn't actually sound for modules
  -- created under refined parent parameters, but as long as those modules
  -- aren't named we shouldn't look at the checkpoint. The right thing to do
  -- would be to not store these modules in the checkpoint map, but todo..

  -- [HACK: Repairing module checkpoints after state resets]
  -- Ideally, we could just walk up the current module checkpoint stack
  -- until we hit the the @old@ checkpoint. This works in most cases, but breaks if
  -- @k@ resets the typechecking state to a state defined *before* the call to
  -- @checkpoint@: this can result in us discarding module checkpoints.
  --
  -- To prevent this, we walk up the current module checkpoint stack until
  -- we hit our previous checkpoint, and add any module checkpoints onto
  -- the checkpoint stack we had before we ran @k@.
  unwindModuleCheckpointsOnto old oldChkpts

  unlessDebugPrinting $ verboseS "tc.cxt.checkpoint" 105 $ do
    unwoundChkpts <- useTC stModuleCheckpoints
    reportS "tc.cxt.checkpoint" 105 $ nest 2 $
      "unwound mods =" <+> pretty unwoundChkpts

  unlessDebugPrinting $ reportSLn "tc.cxt.checkpoint" 105 "}"
  return x

-- | Update heads of local rewrite rules for the new context
updateLocalRewriteHeads ::
  Substitution -> LocalRewriteRuleMap -> LocalRewriteRuleMap
updateLocalRewriteHeads sub = over lrewsVarHeaded (IntMap.mapKeys subHead)
  where
    subHead x = fromMaybe __IMPOSSIBLE__ $ lookupSVar sub x

-- | Add a module checkpoint for the provided @ModuleName@.
{-# SPECIALIZE setModuleCheckpoint :: ModuleName -> CheckpointId -> TCM () #-}
setModuleCheckpoint :: (MonadTCState m) => ModuleName -> CheckpointId -> m ()
setModuleCheckpoint !mname !newChkpt =
  modifyTCLens' stModuleCheckpoints \case
      (ModuleCheckpointsSection chkpts mnames chkpt) | chkpt == newChkpt ->
        ModuleCheckpointsSection chkpts (Set.insert mname mnames) chkpt
      chkpts -> ModuleCheckpointsSection chkpts (Set.singleton mname) newChkpt

-- | Set every module checkpoint in the checkpoint stack to the provided @CheckpointId@.
{-# SPECIALIZE setAllModuleCheckpoints :: CheckpointId -> TCM () #-}
setAllModuleCheckpoints :: (MonadTCState m) => CheckpointId -> m ()
setAllModuleCheckpoints !chkpt =
  modifyTCLens' stModuleCheckpoints \case
    ModuleCheckpointsTop -> ModuleCheckpointsTop
    ModuleCheckpointsSection chkpts siblings _ -> setAll siblings chkpts
  where
    setAll :: Set ModuleName -> ModuleCheckpoints -> ModuleCheckpoints
    setAll acc ModuleCheckpointsTop = ModuleCheckpointsSection ModuleCheckpointsTop acc chkpt
    setAll acc (ModuleCheckpointsSection chkpts siblings _) = setAll (Set.union siblings acc) chkpts

-- | Unwind the current module checkpoint stack until we reach a target @CheckpointId@,
--   and place the checkpoints onto the provided @ModuleCheckpoints@ stack.
{-# SPECIALIZE NOINLINE unwindModuleCheckpointsOnto :: CheckpointId -> ModuleCheckpoints -> TCM () #-} -- TODO
unwindModuleCheckpointsOnto :: (MonadTCState m) => CheckpointId -> ModuleCheckpoints -> m ()
unwindModuleCheckpointsOnto !unwindTo !oldChkpts =
  -- We know that the checkpoints in the stack are sorted,
  -- so we can do a preliminary check to see if there's
  -- any work to be done.
  modifyTCLens' stModuleCheckpoints \case
    ModuleCheckpointsSection chkpts siblings chkpt | unwindTo < chkpt -> unwind siblings chkpts
    _ -> oldChkpts
  where
    unwind :: Set ModuleName -> ModuleCheckpoints -> ModuleCheckpoints
    unwind acc ModuleCheckpointsTop =
      ModuleCheckpointsSection ModuleCheckpointsTop acc unwindTo
    unwind acc (ModuleCheckpointsSection chkpts siblings chkpt)
      | chkpt < unwindTo =
        -- If the unwind target isnt present in the stack, we add it
        -- ourselves.
        ModuleCheckpointsSection oldChkpts acc unwindTo
      | chkpt == unwindTo =
        -- Make sure to avoid adding duplicate entries into the unwind
        -- stack: this would break later unwinds!
        ModuleCheckpointsSection oldChkpts (Set.union siblings acc) chkpt
      | otherwise = unwind (Set.union siblings acc) chkpts

{-# INLINE withoutModuleCheckpoints #-}
-- | Run a computation with no module checkpoints set.
withoutModuleCheckpoints :: (ReadTCState m) => m a -> m a
withoutModuleCheckpoints = locallyTCState stModuleCheckpoints (const ModuleCheckpointsTop)

{-# SPECIALIZE checkpointSubstitution :: CheckpointId -> TCM Substitution #-}
-- | Get the substitution from the context at a given checkpoint to the current context.
checkpointSubstitution :: MonadTCEnv tcm => CheckpointId -> tcm Substitution
checkpointSubstitution = maybe __IMPOSSIBLE__ return <=< checkpointSubstitution'

{-# SPECIALIZE checkpointSubstitution' :: CheckpointId -> TCM (Maybe Substitution) #-}
-- | Get the substitution from the context at a given checkpoint to the current context.
checkpointSubstitution' :: MonadTCEnv tcm => CheckpointId -> tcm (Maybe Substitution)
checkpointSubstitution' chkpt = viewTC (eCheckpoints . key chkpt)

-- | Get the @CheckpointId@ of a module name.
getModuleCheckpoint :: ModuleName -> ModuleCheckpoints -> Maybe CheckpointId
getModuleCheckpoint mname ModuleCheckpointsTop = Nothing
getModuleCheckpoint mname (ModuleCheckpointsSection chkpts siblings chkid)
  | Set.member mname siblings = Just chkid
  | otherwise = getModuleCheckpoint mname chkpts

{-# SPECIALIZE getModuleParameterSub :: ModuleName -> TCM (Maybe Substitution) #-}
-- | Get substitution @Γ ⊢ ρ : Γm@ where @Γ@ is the current context
--   and @Γm@ is the module parameter telescope of module @m@.
--
--   Returns @Nothing@ in case the we don't have a checkpoint for @m@.
getModuleParameterSub :: (MonadTCEnv m, ReadTCState m) => ModuleName -> m (Maybe Substitution)
getModuleParameterSub m = do
  chkpt <- getModuleCheckpoint m <$> useTC stModuleCheckpoints
  traverse checkpointSubstitution chkpt

-- * Adding to the context

class MonadTCEnv m => MonadAddContext m where
  -- | @addCtx x arg cont@ add a variable to the context.
  --
  --   Chooses an unused 'Name'.
  --
  --   Warning: Does not update module parameter substitution!
  addCtx :: HasCallStack => Name -> Dom Type -> m a -> m a

  -- | Add a let bound variable to the context
  addLetBinding' ::
       IsAxiom   -- ^ Does this let binding come from a 'LetAxiom'?
    -> Origin -> Name -> Term -> Dom Type -> m a -> m a

  -- | Adds a local rewrite rule to the context
  addLocalRewrite :: RewriteRule -> m a -> m a

  -- | Update the context
  --   Requires a substitution that transports things living in the old context
  --   to the new and also needs to know whether local rewrite rules
  --   should be refreshed.
  updateContext' ::
    RewsValid -> Substitution -> (Context -> Context) -> m a -> m a

  withFreshName :: Range -> ArgName -> (Name -> m a) -> m a

  {-# INLINE addCtx #-}
  default addCtx
    :: (MonadAddContext n, MonadTransControl t, t n ~ m)
    => Name -> Dom Type -> m a -> m a
  addCtx x a = liftThrough $ addCtx x a

  {-# INLINE addLetBinding' #-}
  default addLetBinding'
    :: (MonadAddContext n, MonadTransControl t, t n ~ m)
    => IsAxiom -> Origin -> Name -> Term -> Dom Type -> m a -> m a
  addLetBinding' isAxiom o x u a = liftThrough $ addLetBinding' isAxiom o x u a

  {-# INLINE addLocalRewrite #-}
  default addLocalRewrite
    :: (MonadAddContext n, MonadTransControl t, t n ~ m)
    => RewriteRule -> m a -> m a
  addLocalRewrite r = liftThrough $ addLocalRewrite r

  {-# INLINE updateContext' #-}
  default updateContext'
    :: (MonadAddContext n, MonadTransControl t, t n ~ m)
    => RewsValid -> Substitution -> (Context -> Context) -> m a -> m a
  updateContext' r sub f = liftThrough $ updateContext' r sub f

  {-# INLINE withFreshName #-}
  default withFreshName
    :: (MonadAddContext n, MonadTransControl t, t n ~ m)
    => Range -> ArgName -> (Name -> m a) -> m a
  withFreshName r x cont = do
    st <- liftWith $ \ run -> do
      withFreshName r x $ run . cont
    restoreT $ return st

-- | Update the context
--   Requires a substitution that transports things living in the old context
--   to the new.
--   Assumes the substitution does not invalidate any local rewrite rules.
{-# INLINE updateContext #-}
updateContext :: MonadAddContext m
  => Substitution -> (Context -> Context) -> m a -> m a
updateContext = updateContext' RewsValid

{-# INLINE defaultAddCtx #-}
-- | Default implementation of addCtx in terms of updateContext
defaultAddCtx :: (MonadAddContext m, HasCallStack) => Name -> Dom Type -> m a -> m a
defaultAddCtx x a ret = applyWhenJust (rewDom a) addRewDom $
  updateContext (raiseS 1) (CxExtendVar x a) ret

addRewDom :: (MonadAddContext m, HasCallStack) => RewDom -> m a -> m a
addRewDom rew = case rewDomRew rew of
  Just r  -> addLocalRewrite r
  Nothing -> __IMPOSSIBLE__

{-# INLINE withFreshName_ #-}
withFreshName_ :: (MonadAddContext m) => ArgName -> (Name -> m a) -> m a
withFreshName_ = withFreshName noRange

instance MonadAddContext m => MonadAddContext (ChangeT m)
instance MonadAddContext m => MonadAddContext (ExceptT e m)
instance MonadAddContext m => MonadAddContext (IdentityT m)
instance MonadAddContext m => MonadAddContext (MaybeT m)
instance MonadAddContext m => MonadAddContext (ReaderT r m)
instance MonadAddContext m => MonadAddContext (StateT r m)
instance (Monoid w, MonadAddContext m) => MonadAddContext (WriterT w m)
instance MonadAddContext m => MonadAddContext (Strict.ReaderT r m)
instance MonadAddContext m => MonadAddContext (Strict.StateT r m)
instance (Monoid w, MonadAddContext m) => MonadAddContext (Strict.WriterT w m)
deriving instance MonadAddContext m => MonadAddContext (BlockT m)

instance MonadAddContext m => MonadAddContext (ListT m) where
  addCtx x a             = liftListT $ addCtx x a
  addLetBinding' isAxiom o x u a = liftListT $ addLetBinding' isAxiom o x u a
  addLocalRewrite r      = liftListT $ addLocalRewrite r
  updateContext' r sub f = liftListT $ updateContext' r sub f
  withFreshName r x cont = ListT $ withFreshName r x $ runListT . cont

instance MonadAddContext TCM where
  {-# INLINE addCtx #-}
  addCtx !x !a !ret = defaultAddCtx x a ret

  {-# INLINE addLetBinding' #-}
  addLetBinding' isAxiom o x u a ret = defaultAddLetBinding' isAxiom o x u a ret

  {-# INLINE addLocalRewrite #-}
  addLocalRewrite = defaultAddLocalRewrite

  {-# INLINE updateContext' #-}
  updateContext' r !sub !f !ret = do
    unsafeModifyContext f $ checkpoint sub $
      applyWhen (rewsInvalid r) refreshLocalRewriteRules ret

  withFreshName r x m = freshName r x >>= m
  {-# INLINE withFreshName #-}

{-# INLINE defaultAddLocalRewrite #-}
-- | Adds a rewrite rule to the local typechecking environment
defaultAddLocalRewrite :: (MonadTCEnv m, ReadTCState m)
  => RewriteRule -> m a -> m a
defaultAddLocalRewrite rew ret = do
  rew' <- makeOpen rew
  case rewHead rew of
    RewVarHead x -> locallyTC (eLocalRewriteRules . lrewsVarHeaded)
      (IntMap.insertWith mappend x [rew']) ret
    RewDefHead f -> locallyTC (eLocalRewriteRules . lrewsDefHeaded)
      (HMap.insertWith mappend f [rew']) ret

{-# INLINE addRecordNameContext #-}
addRecordNameContext
  :: (MonadAddContext m, MonadFresh NameId m)
  => Dom Type -> m b -> m b
addRecordNameContext dom ret = do
  x <- setNotInScope <$> freshRecordName
  addCtx x dom ret

-- | Various specializations of @addCtx@.
class AddContext b where
  addContext :: (MonadAddContext m, HasCallStack) => b -> m a -> m a
  contextSize :: b -> Nat

-- | Wrapper to tell 'addContext' not to mark names as
--   'NotInScope'. Used when adding a user-provided, but already type
--   checked, telescope to the context.
newtype KeepNames a = KeepNames a

instance {-# OVERLAPPABLE #-} AddContext a => AddContext [a] where
  addContext = flip (foldr addContext); {-# INLINABLE addContext #-}
  contextSize = sum . map' contextSize

instance AddContext Context where
  addContext = flip (foldl $ flip addContext); {-# INLINABLE addContext #-}
  contextSize = size

instance AddContext ContextEntry where
  addContext (CtxVar x a) = addCtx x a
  {-# INLINE addContext #-}
  contextSize _ = 1

instance AddContext (Name, Dom Type) where
  {-# INLINE addContext #-}
  addContext = uncurry addCtx;
  contextSize _ = 1

instance AddContext (Dom (Name, Type)) where
  {-# INLINE addContext #-}
  addContext = addContext . distributeF
  contextSize _ = 1

instance AddContext (Dom (String, Type)) where
  {-# INLINE addContext #-}
  addContext = addContext . distributeF
  contextSize _ = 1

instance AddContext ([Name], Dom Type) where
  {-# INLINE addContext #-}
  addContext (xs, dom) = addContext (bindsToTel' id xs dom)
  contextSize (xs, _) = length xs

instance AddContext (List1 Name, Dom Type) where
  {-# INLINE addContext #-}
  addContext (xs, dom) = addContext (bindsToTel'1 id xs dom)
  contextSize (xs, _) = length xs

instance AddContext ([WithHiding Name], Dom Type) where
  {-# INLINE addContext #-}
  addContext ([]    , dom) = id
  addContext (x : xs, dom) = addContext (x :| xs, dom)
  contextSize (xs, _) = length xs

instance AddContext (List1 (WithHiding Name), Dom Type) where
  {-# INLINE addContext #-}
  addContext (WithHiding h x :| xs, dom) =
    addContext (x , mapHiding (mappend h) dom) .
    addContext (xs, raise 1 dom)
  contextSize (xs, _) = length xs

instance AddContext ([Arg Name], Type) where
  {-# INLINE addContext #-}
  addContext (xs, t) = addContext ((map' . fmap) unnamed xs :: [NamedArg Name], t)
  contextSize (xs, _) = length xs

instance AddContext (List1 (Arg Name), Type) where
  {-# INLINE addContext #-}
  addContext (xs, t) = addContext ((fmap . fmap) unnamed xs :: List1 (NamedArg Name), t)
  contextSize (xs, _) = length xs

instance AddContext ([NamedArg Name], Type) where
  {-# INLINE addContext #-}
  addContext ([], _)     = id
  addContext (x : xs, t) = addContext (x :| xs, t)
  contextSize (xs, _) = length xs

instance AddContext (List1 (NamedArg Name), Type) where
  {-# INLINE addContext #-}
  addContext (x :| xs, t) =
    addContext (namedArg x, t <$ domFromNamedArgName x) .
    addContext (xs, raise 1 t)
  contextSize (xs, _) = length xs

instance AddContext ([Dom Name], Type) where
  {-# INLINE addContext #-}
  addContext ([], _)     = id
  addContext (x : xs, t) = addContext (x :| xs, t)
  contextSize (xs, _) = length xs

instance AddContext (List1 (Dom Name), Type) where
  {-# INLINE addContext #-}
  addContext (x :| xs, t) =
    addContext (unDom x, x $> t) .
    addContext (xs, raise 1 t)
  contextSize (xs, _) = length xs

instance AddContext (String, Dom Type) where
  {-# INLINE addContext #-}
  addContext (s, dom) ret =
    withFreshName noRange s $ \x -> addCtx (setNotInScope x) dom ret
  contextSize _ = 1

instance AddContext (Text, Dom Type) where
  {-# INLINE addContext #-}
  addContext (s, dom) ret = addContext (T.unpack s, dom) ret
  contextSize _ = 1

instance AddContext (KeepNames String, Dom Type) where
  {-# INLINE addContext #-}
  addContext (KeepNames s, dom) ret =
    withFreshName noRange s $ \ x -> addCtx x dom ret
  contextSize _ = 1

instance AddContext (Dom Type) where
  {-# INLINE addContext #-}
  addContext dom = addContext ("_" :: String, dom)
  contextSize _ = 1

instance AddContext Name where
  {-# INLINE addContext #-}
  addContext x = addContext (x, __DUMMY_DOM__)
  contextSize _ = 1

instance {-# OVERLAPPING #-} AddContext String where
  {-# INLINE addContext #-}
  addContext s = addContext (s, __DUMMY_DOM__)
  contextSize _ = 1

instance AddContext (KeepNames Telescope) where
  {-# INLINE addContext #-}
  addContext (KeepNames tel) ret = loop tel where
    loop EmptyTel          = ret
    loop (ExtendTel t tel) = underAbstraction' KeepNames t tel loop
  contextSize (KeepNames tel) = size tel
{-# SPECIALIZE addContext :: KeepNames Telescope -> TCM a -> TCM a #-}

instance AddContext Telescope where
  {-# INLINE addContext #-}
  addContext tel ret = loop tel where
    loop EmptyTel          = ret
    loop (ExtendTel t tel) = underAbstraction' id t tel loop
  contextSize = size
{-# SPECIALIZE addContext :: Telescope -> TCM a -> TCM a #-}

{-# NOINLINE extendReduceEnv #-}
extendReduceEnv :: String -> Dom Type -> ReduceEnv -> ReduceEnv
extendReduceEnv x !a !env =
  let !tcs          = redSt env
      (!nid, !tcs') = nextFresh tcs
      ~n            = let x' = case x of "" -> "x"; _ -> x
                          cn = C.Name noRange InScope (C.stringNameParts x')
                      in Name nid cn cn noRange noFixity' False
      !re           = redEnv env
      !ec           = re ^. eContext
      !ec'          = CxExtendVar n a ec
      !re'          = re & eContext .~ ec'
  in env {redEnv = re', redSt = tcs'}

{-# INLINE underAbsReduceM #-}
-- | Go under an abstraction in 'ReduceM'. This performs the minimal adjustment to make 'reduce'
--   work, which is to extend the local 'Context' with a name and a type.
underAbsReduceM :: Dom Type -> Abs a -> (a -> ReduceM b) -> ReduceM b
underAbsReduceM a t k = ReduceM \env -> case t of
  Abs   x t -> unReduceM (k t) $! extendReduceEnv x a env
  NoAbs _ t -> unReduceM (k t) env

{-# INLINE underAbsReduceM_ #-}
-- | Go under an abstraction in 'ReduceM' while adding a dummy type to the context.
underAbsReduceM_ :: Abs a -> (a -> ReduceM b) -> ReduceM b
underAbsReduceM_ = underAbsReduceM __DUMMY_DOM__

-- | Go under an abstraction.  Do not extend context in case of 'NoAbs'.
{-# SPECIALIZE underAbstraction :: Subst a => Dom Type -> Abs a -> (a -> TCM b) -> TCM b #-}
underAbstraction :: (Subst a, MonadAddContext m, HasCallStack) => Dom Type -> Abs a -> (a -> m b) -> m b
underAbstraction = underAbstraction' id

underAbstraction' ::
     (Subst a, MonadAddContext m, AddContext (name, Dom Type), HasCallStack)
  => (String -> name) -> Dom Type -> Abs a -> (a -> m b) -> m b
underAbstraction' _ _ (NoAbs _ v) k = k v
underAbstraction' wrap t a k = underAbstractionAbs' wrap t a k

{-# INLINE underAbstractionAbs #-}
-- | Go under an abstraction, treating 'NoAbs' as 'Abs'.
underAbstractionAbs :: (Subst a, MonadAddContext m, HasCallStack) => Dom Type -> Abs a -> (a -> m b) -> m b
underAbstractionAbs = underAbstractionAbs' id

{-# INLINE underAbstractionAbs' #-}
underAbstractionAbs'
  :: (Subst a, MonadAddContext m, AddContext (name, Dom Type), HasCallStack)
  => (String -> name) -> Dom Type -> Abs a -> (a -> m b) -> m b
underAbstractionAbs' wrap t a k =
  addContext (wrap $ realName $ absName a, t) $ k $ absBody a
  where
    realName s = if isNoName s then "x" else argNameToString s

-- | Go under an abstract without worrying about the type to add to the context.
{-# INLINE underAbstraction_  #-}
underAbstraction_ :: (Subst a, MonadAddContext m) => Abs a -> (a -> m b) -> m b
underAbstraction_ = underAbstraction __DUMMY_DOM__

{-# INLINE mapAbstraction #-}
-- | Map a monadic function on the thing under the abstraction, adding
--   the abstracted variable to the context.
mapAbstraction
  :: (Subst a, MonadAddContext m)
  => Dom Type -> (a -> m b) -> Abs a -> m (Abs b)
mapAbstraction dom f x = (x $>) <$> underAbstraction dom x f

mapAbstraction_
  :: (Subst a, MonadAddContext m)
  => (a -> m b) -> Abs a -> m (Abs b)
mapAbstraction_ = mapAbstraction __DUMMY_DOM__

{-# SPECIALIZE getLetBindings :: TCM [(Name, LetBinding)] #-}
getLetBindings :: MonadTCEnv tcm => tcm [(Name, LetBinding)]
getLetBindings = do
  bs <- viewTC eLetBindings
  forM (Map.toList bs) $ \ (n, o) -> (,) n <$> getOpen o

-- | Add a let bound variable.
{-# INLINE defaultAddLetBinding' #-}
defaultAddLetBinding' :: (ReadTCState m, MonadTCEnv m)
  => IsAxiom   -- ^ Does this let binding come from a 'LetAxiom'?
  -> Origin -> Name -> Term -> Dom Type -> m a -> m a
defaultAddLetBinding' isAxiom o x v t ret = do
    vt <- makeOpen $ LetBinding isAxiom o v t
    localTC (over eLetBindings (Map.insert x vt)) ret

-- | If a rewrite rule turns out to be invalid, we either raise a warning (if
--   we are checking it for the first time), or hard error (if we are
--   rechecking a local rewrite rule after a substitution)
illegalRule :: (MonadWarning m, MonadPlus m)
  => RewriteOrigin -> IllegalRewriteRuleReason -> m a
illegalRule s r
  | LocalRewrite i <- s
  ,  lrewSmartWith $ lrewInfoOrigin i
  = typeError $ IllegalSmartWithRewriteRule i r
  | otherwise = warnRule s r >> mzero

-- | Warn about a rewrite rule
warnRule :: MonadWarning m => RewriteOrigin -> IllegalRewriteRuleReason
            -> m ()
warnRule s r = warning (IllegalRewriteRule (defName <$> s) r)

-- | Add a let bound variable.
{-# INLINE addLetBinding #-}
addLetBinding :: (MonadWarning m) => ArgInfo -> Origin -> Name -> Term -> Type -> m a -> m a
addLetBinding info o x v t0 =
  addLetBinding' NoAxiom o x v (defaultArgDom info t0)

-- | Add a let bound variable without a definition.
{-# INLINE addLetAxiom #-}
addLetAxiom :: (MonadWarning m) => ArgInfo -> Origin -> Name -> Term -> Type -> m a -> m a
addLetAxiom info o x v t0 ret =
  addLetBinding' YesAxiom o x v (defaultArgDom info t0) ret

{-# INLINE removeLetBinding #-}
-- | Remove a let bound variable.
removeLetBinding :: MonadTCEnv m => Name -> m a -> m a
removeLetBinding x = localTC (over eLetBindings (Map.delete x))

{-# INLINE removeLetBindingsFrom #-}
-- | Remove a let bound variable and all let bindings introduced after it. For instance before
--   printing its body to avoid folding the binding itself, or using bindings defined later.
--   Relies on the invariant that names introduced later are sorted after earlier names.
removeLetBindingsFrom :: MonadTCEnv m => Name -> m a -> m a
removeLetBindingsFrom x = localTC (over eLetBindings (fst . Map.split x))

-- * Querying the context

-- | Get the current context.
{-# SPECIALIZE getContext :: TCM Context #-}
getContext :: MonadTCEnv m => m Context
getContext = viewTC eContext

-- | Get the size of the current context.
{-# SPECIALIZE getContextSize :: TCM Nat #-}
getContextSize :: (MonadTCEnv m) => m Nat
getContextSize = size <$> getContext

{-# SPECIALIZE getContextVars :: TCM [(Int, Dom Name)] #-}
getContextVars :: (MonadTCEnv m) => m [(Int, Dom Name)]
getContextVars = contextVars <$> getContext

{-# SPECIALIZE getContextVars' :: TCM [(Int, Dom Name)] #-}
getContextVars' :: (MonadTCEnv m) => m [(Int, Dom Name)]
getContextVars' = contextVars' <$> getContext

contextVars :: Context -> [(Int, Dom Name)]
contextVars = reverse . contextVars'

contextVars' :: Context -> [(Int, Dom Name)]
contextVars' = cxWithIndex mkVar
  where
    mkVar i (CtxVar x a) = (i, a $> x)

-- | Generate @[var (n - 1), ..., var 0]@ for all bound variables in the context.
{-# SPECIALIZE getContextArgs :: TCM Args #-}
getContextArgs :: (MonadTCEnv m) => m Args
getContextArgs = contextArgs <$> getContext

contextArgs :: Context -> Args
contextArgs = map' (\(i,x) -> var i <$ argFromDom x) . contextVars

-- | Generate @[var (n - 1), ..., var 0]@ for all declarations in the context.
{-# SPECIALIZE getContextTerms :: TCM [Term] #-}
getContextTerms :: (MonadTCEnv m) => m [Term]
getContextTerms = map' unArg <$> getContextArgs

contextTerms :: Context -> [Term]
contextTerms = map' unArg . contextArgs

-- | Get the current context as a 'Telescope'.
{-# SPECIALIZE getContextTelescope :: TCM Telescope #-}
getContextTelescope :: (MonadTCEnv m) => m Telescope
getContextTelescope = contextToTel <$> getContext

contextToTel :: Context -> Telescope
contextToTel = go EmptyTel
  where
    go !tel CxEmpty              = tel
    go tel (CxExtendVar x a ctx) = let !x' = nameToArgName x
                                   in go (ExtendTel a (Abs x' tel)) ctx

-- | Get the names of all declarations in the context.
{-# SPECIALIZE getContextNames :: TCM [Name] #-}
getContextNames :: (MonadTCEnv m) => m [Name]
getContextNames = contextNames <$> getContext

{-# SPECIALIZE getContextNames' :: TCM [Name] #-}
getContextNames' :: (MonadTCEnv m) => m [Name]
getContextNames' = contextNames' <$> getContext

contextNames :: Context -> [Name]
contextNames = map' (unDom . snd) . contextVars

contextNames' :: Context -> [Name]
contextNames' = map' (unDom . snd) . contextVars'

-- | get type of bound variable (i.e. deBruijn index)
--
lookupBV_ :: Nat -> Context -> Maybe ContextEntry
lookupBV_ n ctx = raise (n + 1) <$> cxLookup n ctx

{-# SPECIALIZE lookupBV' :: Nat -> TCM (Maybe ContextEntry) #-}
lookupBV' :: MonadTCEnv m => Nat -> m (Maybe ContextEntry)
lookupBV' n = lookupBV_ n <$> getContext

{-# SPECIALIZE lookupBV :: Nat -> TCM ContextEntry #-}
lookupBV :: (MonadDebug m, MonadTCEnv m) => Nat -> m ContextEntry
lookupBV n = do
  let failure = do
        ctx <- getContext
        __IMPOSSIBLE_VERBOSE__ $ unwords
          [ "de Bruijn index out of scope:", show n
          , "in context", prettyShow $ map' ctxEntryName $ cxEntries ctx
          ]
  caseMaybeM (lookupBV' n) failure return

ctxEntryName :: ContextEntry -> Name
ctxEntryName (CtxVar x _) = x

ctxEntryDom :: ContextEntry -> Dom Type
ctxEntryDom (CtxVar _ a) = a

ctxEntryType :: ContextEntry -> Type
ctxEntryType = unDom . ctxEntryDom

{-# SPECIALIZE domOfBV :: Nat -> TCM (Dom Type) #-}
domOfBV :: (MonadDebug m, MonadTCEnv m) => Nat -> m (Dom Type)
domOfBV n = ctxEntryDom <$> lookupBV n

{-# SPECIALIZE typeOfBV :: Nat -> TCM Type #-}
typeOfBV :: (MonadDebug m, MonadTCEnv m) => Nat -> m Type
typeOfBV i = unDom <$> domOfBV i

{-# SPECIALIZE nameOfBV' :: Nat -> TCM (Maybe Name) #-}
nameOfBV' :: (MonadTCEnv m) => Nat -> m (Maybe Name)
nameOfBV' n = fmap ctxEntryName <$> lookupBV' n

{-# SPECIALIZE nameOfBV :: Nat -> TCM Name #-}
nameOfBV :: (MonadDebug m, MonadTCEnv m) => Nat -> m Name
nameOfBV n = ctxEntryName <$> lookupBV n

-- | Get the term corresponding to a named variable. If it is a lambda bound
--   variable the deBruijn index is returned and if it is a let bound variable
--   its definition is returned.
{-# SPECIALIZE getVarInfo :: Name -> TCM (Term, Dom Type) #-}
getVarInfo :: (MonadDebug m, MonadFail m, MonadTCEnv m) => Name -> m (Term, Dom Type)
getVarInfo x =
    do  ctx <- getContextVars'
        def <- viewTC eLetBindings
        case List.findIndex ((== x) . unDom . snd) ctx of
            Just n -> do
                t <- domOfBV n
                return (var n, t)
            _       ->
                case Map.lookup x def of
                    Just vt -> do
                      LetBinding _isAxiom _origin v t <- getOpen vt
                      return (v, t)
                    _ -> fail $ unwords
                      [ "unbound variable"
                      , prettyShow $ nameConcrete x
                      , "(id: " ++ prettyShow (nameId x) ++ ")"
                      ]
                      -- Andreas, 2026-01-20, issue #8325
                      -- This 'fail' is apparently not impossible;
                      -- it is apparently caught during a "refine".
                      -- TODO: It would be worthwhile investigating who wants to access
                      -- an out-of-scope variable.

-- | Change to a dummy context large enough for the given thing to be
--   well-scoped
--   (Very hacky, should only be used if there is no alternative)
inLargeEnoughContext :: (ReadTCState m, MonadAddContext m, Free a)
  => a -> m b -> m b
inLargeEnoughContext t c = do
  let len = 1 + foldl' max 0 (freeVarList t)
  let dummies = replicate len __DUMMY_DOM__
  -- We disable rewrite rules to avoid erroneously applying rewrite rules
  -- which refer to module parameters (see "RewriteRulePiSort.agda")
  -- This is conservative, but conservativity is reasonable here: worst-case
  -- scenario, we treat a pi type as level-dependent (and put it in Setω),
  -- when we technically could have pruned the dependency by applying a
  -- rewrite rule.
  locallyTCState stRewriteRules (const $ empty) $ inTopContext $
    addContext dummies c

-- | Run the continuation on the old codomain sort, in an appropriate context
codomainSortOldM :: (ReadTCState m, MonadAddContext m) =>
  Dom Type -> Sort -> BlockedDepCheck Sort -> (Sort -> m a) -> m a
codomainSortOldM dom s2 CodomainSortSame c = do
  addContext dom $ c s2
codomainSortOldM dom s2 (CodomainSortOld s2Old) c = do
  inLargeEnoughContext s2Old $ c s2Old

--  * Dropping rewrite annotations

-- | Should we drop only invalidated local rewrite rules or all of them?
data DropStrategy = DropInvalid | DropAll

class DropRewDoms a where
  -- | Drops rewrite annotations ('RewDom's) following the specified
  --   'DropStrategy'
  --   @addContext (dropRews DropInvalid x)@ should never fail
  dropRewDoms :: DropStrategy -> a -> a

instance DropRewDoms (Maybe RewDom) where
  dropRewDoms DropAll     = const Nothing
  dropRewDoms DropInvalid = (=<<) $ \case
    RewDom _ _ Nothing -> Nothing
    d                  -> Just d

instance DropRewDoms (Dom a) where
  dropRewDoms s = dRew %~ dropRewDoms s

instance DropRewDoms a => DropRewDoms (Abs a) where
  dropRewDoms s a = a { unAbs = dropRewDoms s (unAbs a) }

instance DropRewDoms (Tele (Dom a)) where
  dropRewDoms s EmptyTel         = EmptyTel
  dropRewDoms s (ExtendTel x xs) =
    ExtendTel (dropRewDoms s x) (dropRewDoms s xs)

-- | Safely adds to the context by first dropping any invalidated annotations
--   (e.g. local rewrite rules)
--
--   Note that dropping such annotations might break some other invariants
--   (i.e. the context might no longer typecheck). Therefore, this function
--   should be used carefully (e.g. for pretty-printing it should be fine)
addContextSafe :: (MonadAddContext m, AddContext b, DropRewDoms b)
  => b -> m a -> m a
addContextSafe = addContext . dropRewDoms DropInvalid
