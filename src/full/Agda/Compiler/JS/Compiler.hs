{-# OPTIONS_GHC -Wunused-binds #-}

-- | Main module for JS backend.

module Agda.Compiler.JS.Compiler where

import Prelude hiding ( null, writeFile )

import Control.DeepSeq
import Control.Monad.Trans

import Data.Char     ( isSpace )
import Data.Foldable ( forM_, foldrM )
import Data.Functor  ( (<&>) )
import Data.List     ( dropWhileEnd, elemIndex, intercalate, partition )
import Data.Maybe    ( listToMaybe )
import Data.Set      ( Set )

import qualified Data.Set as Set
import qualified Data.Map as Map
import qualified Data.Text as T

import GHC.Generics (Generic)

import System.Directory   ( createDirectoryIfMissing )
import System.Environment ( setEnv )
import System.FilePath    ( splitFileName, (</>) )
import System.Process     ( callCommand )

import Agda.Setup         ( getDataDir )

import Agda.Interaction.Options

import Agda.Syntax.Common
import Agda.Syntax.Concrete.Name ( isNoName )
import Agda.Syntax.Abstract.Name
  ( QName,
    mnameToList, qnameName, qnameModule, nameId )
import Agda.Syntax.Internal
  ( Name, Type
  , nameFixity, unDom, telToList )
import Agda.Syntax.Literal       ( Literal(..) )
import Agda.Syntax.TopLevelModuleName (TopLevelModuleName, TopLevelModuleName'(..))
import Agda.Syntax.Treeless      ( ArgUsage(..), filterUsed )
import qualified Agda.Syntax.Treeless as T

import Agda.TypeChecking.Monad
import Agda.TypeChecking.Reduce ( instantiateFull )
import Agda.TypeChecking.Pretty
import Agda.TypeChecking.Warnings  ( warning )

import Agda.Utils.FileName ( isNewerThan )
import Agda.Utils.Function ( iterate' )
import Agda.Utils.List ( downFrom, headWithDefault )
import Agda.Utils.List1 ( List1, pattern (:|) )
import qualified Agda.Utils.List1 as List1
import Agda.Utils.Maybe ( boolToMaybe, catMaybes, caseMaybeM, fromMaybe, whenNothing )
import Agda.Utils.Monad ( ifM, when, whenM )
import Agda.Utils.Null  ( null )
import Agda.Syntax.Common.Pretty (prettyShow, render)
import qualified Agda.Syntax.Common.Pretty as P
import Agda.Utils.IO.Directory
import Agda.Utils.IO.UTF8 ( writeFile )
import Agda.Utils.Singleton ( singleton )
import Agda.Utils.Size (size)

import Agda.Compiler.Common as CC
import Agda.Compiler.Backend (Backend,Backend_boot(..), Backend',Backend'_boot(..), Recompile(..))

import qualified Agda.Compiler.ToTreeless as T
import qualified Agda.Compiler.Treeless.EliminateDefaults as T
import qualified Agda.Compiler.Treeless.EliminateLiteralPatterns as T
import qualified Agda.Compiler.Treeless.GuardsToPrims as T
import qualified Agda.Compiler.Treeless.Erase as T
import qualified Agda.Compiler.Treeless.Subst as T

import Agda.Compiler.JS.Syntax
  ( Exp(Self,Local,Global,Undefined,Null,String,Char,Integer,Double,Lambda,Object,Array,Apply,Lookup,If,BinOp,PlainJS, MemberIdInString, Ternary),
    LocalId(LocalId), GlobalId(GlobalId), MemberId(MemberId, MemberIndex), Export(Export), Module(Module, modName, callMain),
    modName, expName, uses, JSQName
  )
import Agda.Compiler.JS.Substitution
  ( curriedLambda, curriedApply, emp, apply, substShift, subst', subst, shiftFrom)
import qualified Agda.Compiler.JS.Pretty as JSPretty
import Agda.Compiler.JS.Pretty (JSModuleStyle(..))

import Agda.Utils.Impossible (__IMPOSSIBLE__)

--------------------------------------------------
-- Entry point into the compiler
--------------------------------------------------

jsBackend :: Backend
jsBackend = Backend jsBackend'

jsBackend' :: Backend' JSOptions JSOptions JSModuleEnv Module (Maybe Export)
jsBackend' = Backend'
  { backendName           = jsBackendName
  , backendVersion        = Nothing
  , options               = defaultJSOptions
  , commandLineFlags      = jsCommandLineFlags
  , isEnabled             = optJSCompile
  , preCompile            = jsPreCompile
  , postCompile           = jsPostCompile
  , preModule             = jsPreModule
  , postModule            = jsPostModule
  , compileDef            = jsCompileDef
  , scopeCheckingSuffices = False
  , mayEraseType          = const $ return True
      -- Andreas, 2019-05-09, see issue #3732.
      -- If you want to use JS data structures generated from Agda
      -- @data@/@record@, you might want to tell the treeless compiler
      -- not to erase these types even if they have no content,
      -- to get a stable interface.
  , backendInteractTop    = Nothing
  , backendInteractHole   = Nothing
  }

--- Options ---

data JSOptions = JSOptions
  { optJSCompile  :: Bool
  , optJSOptimize :: Bool
  , optJSMinify   :: Bool
      -- ^ Remove spaces etc. See https://en.wikipedia.org/wiki/Minification_(programming).
  , optJSVerify   :: Bool
      -- ^ Run generated code through interpreter.
  , optJSModuleStyle :: JSModuleStyle
  }
  deriving Generic

instance NFData JSModuleStyle

instance NFData JSOptions

defaultJSOptions :: JSOptions
defaultJSOptions = JSOptions
  { optJSCompile  = False
  , optJSOptimize = False
  , optJSMinify   = False
  , optJSVerify   = False
  , optJSModuleStyle = JSCJS
  }

jsCommandLineFlags :: [OptDescr (Flag JSOptions)]
jsCommandLineFlags =
    [ Option [] ["js"] (NoArg enable) "compile program using the JS backend"
    , Option [] ["js-optimize"] (NoArg enableOpt) "turn on optimizations during JS code generation"
    -- Minification is described at https://en.wikipedia.org/wiki/Minification_(programming)
    , Option [] ["js-minify"] (NoArg enableMin) "minify generated JS code"
    , Option [] ["js-verify"] (NoArg enableVerify) "except for main module, run generated JS modules through `node` (needs to be in PATH)"
    , Option [] ["js-es6"] (NoArg setES6) "use ES6 module style for JS (recommended)"
    , Option [] ["js-cjs"] (NoArg setCJS) "use CommonJS module style (default) (deprecated)"
    , Option [] ["js-amd"] (NoArg setAMD) "use AMD module style for JS (deprecated)"
    ]
  where
    enable       o = pure o{ optJSCompile  = True }
    enableOpt    o = pure o{ optJSOptimize = True }
    enableMin    o = pure o{ optJSMinify   = True }
    enableVerify o = pure o{ optJSVerify   = True }
    setES6       o = pure o{ optJSModuleStyle = JSES6 }
    setCJS       o = pure o{ optJSModuleStyle = JSCJS }
    setAMD       o = pure o{ optJSModuleStyle = JSAMD }

--- Top-level compilation ---

jsPreCompile :: JSOptions -> TCM JSOptions
jsPreCompile opts = opts <$ do
  mapM_ (typeError . CubicalCompilationNotSupported) =<< cubicalOption
  case optJSModuleStyle opts of
    JSCJS -> warning $ DeprecationWarning "JavaScript CommonJS module style" (Just "ES6 module style (via --js-es6)") "Agda version 2.10.0"
    JSAMD -> warning $ DeprecationWarning "JavaScript AMD module style" (Just "ES6 module style (via --js-es6)") "Agda version 2.10.0"
    JSES6 -> return ()

-- | After all modules have been compiled, copy RTE modules and verify compiled modules.

jsPostCompile ::
  JSOptions -> IsMain -> Map.Map TopLevelModuleName Module -> TCM ()
jsPostCompile opts _ ms = do

  -- Copy RTE modules.

  compDir  <- compileDir
  liftIO $ do
    dataDir <- getDataDir
    let fname = case optJSModuleStyle opts of
          JSCJS -> "agda-rts.js"
          JSAMD -> "agda-rts.amd.js"
          JSES6 -> "agda-rts.mjs"
        srcPath = dataDir </> "JS" </> fname
        compPath = compDir </> fname
    copyIfChanged srcPath compPath

  -- Verify generated JS modules (except for main).

  reportSLn "compile.js.verify" 10 $ "Considering to verify generated JS modules"
  when (optJSVerify opts) $ do

    reportSLn "compile.js.verify" 10 $ "Verifying generated JS modules"
    liftIO $ setEnv "NODE_PATH" compDir

    forM_ ms $ \ Module{ modName, callMain } -> do
      jsFile <- outFile (optJSModuleStyle opts) modName
      reportSLn "compile.js.verify" 30 $ unwords [ "Considering JS module:" , jsFile ]

      -- Since we do not run a JS program for real, we skip all modules that could
      -- have a call to main.
      -- Atm, modules whose compilation was skipped are also skipped during verification
      -- (they appear here as main modules).
      whenNothing callMain $ do
        -- node needs to see whether the extension is .js or .mjs,
        -- so we pass input explicitly, not via stdin
        let cmd = unwords [ "node", jsFile ]
        reportSLn "compile.js.verify" 20 $ unwords [ "calling:", cmd ]
        liftIO $ callCommand cmd

--- Module compilation ---

data JSModuleEnv = JSModuleEnv
  { jsCoinductionKit :: Maybe CoinductionKit
  , jsCompile        :: Bool
    -- ^ Should this module be compiled?
  }

jsPreModule ::
  JSOptions -> IsMain -> TopLevelModuleName -> Maybe FilePath ->
  TCM (Recompile JSModuleEnv Module)
jsPreModule opts _ m mifile = do
  cubical <- cubicalOption
  let compile = case cubical of
        -- Code that uses --cubical is not compiled.
        Just CFull        -> False
        Just CErased      -> True
        Just CWithoutGlue -> True
        Nothing           -> True
  ifM uptodate noComp (yesComp compile)
  where
    outFile_ = do
      m <- curMName
      outFile (optJSModuleStyle opts) (jsMod m)

    uptodate = case mifile of
      Nothing -> pure False
      Just ifile -> liftIO =<< isNewerThan <$> outFile_ <*> pure ifile
    ifileDesc = fromMaybe "(memory)" mifile

    noComp = do
      reportSLn "compile.js" 2 . (++ " : no compilation is needed.") . prettyShow =<< curMName
      return $ Skip skippedModule

    -- A skipped module acts as a fake main module, to be skipped by --js-verify as well.
    skippedModule = Module (jsMod m) mempty mempty (Just __IMPOSSIBLE__)

    yesComp compile = do
      m   <- prettyShow <$> curMName
      out <- outFile_
      alwaysReportSLn "compile.js" 1 $ repl [m, ifileDesc, out] "Compiling <<0>> in <<1>> to <<2>>"
      kit <- coinductionKit
      return $ Recompile $ JSModuleEnv
        { jsCoinductionKit = kit
        , jsCompile        = compile
        }

jsPostModule ::
  JSOptions -> JSModuleEnv -> IsMain -> TopLevelModuleName ->
  [Maybe Export] -> TCM Module
jsPostModule opts _ isMain _ defs = do
  m  <- jsMod <$> curMName
  is <- map (jsMod . fst) . iImportedModules <$> curIF
  let mod = Module m is (reorder es) callMain
  writeModule (optJSMinify opts) (optJSModuleStyle opts) mod
  return mod
  where
  es       = catMaybes defs
  main     = MemberId "main"
  -- Andreas, 2020-10-27, only add invocation of "main" if such function is defined.
  -- This allows loading of generated .js files into an interpreter
  -- even if they do not define "main".
  hasMain  = isMain == IsMain && any ((singleton main ==) . expName) es
  callMain :: Maybe Exp
  callMain = boolToMaybe hasMain $ Apply (Lookup Self main) [Lambda 1 emp]


jsCompileDef :: JSOptions -> JSModuleEnv -> IsMain -> Definition -> TCM (Maybe Export)
jsCompileDef opts kit _isMain def = do
    definition (opts, kit) (defName def, def)

--------------------------------------------------
-- Naming
--------------------------------------------------

prefix :: [Char]
prefix = "jAgda"

jsMod :: TopLevelModuleName -> GlobalId
jsMod m =
  GlobalId (prefix : map T.unpack (List1.toList (moduleNameParts m)))

jsFileName :: JSModuleStyle -> GlobalId -> String
jsFileName JSES6 (GlobalId ms) = intercalate "." ms ++ ".mjs" -- Hint that file is ES6, not old js
jsFileName _     (GlobalId ms) = intercalate "." ms ++  ".js"

jsMember :: Name -> MemberId
jsMember n
  -- Anonymous fields are used for where clauses,
  -- and they're all given the concrete name "_",
  -- so we disambiguate them using their name id.
  | isNoName n = MemberId ("_" ++ show (nameId n))
  | otherwise  = MemberId $ prettyShow n

global' :: QName -> TCM (Exp, JSQName)
global' q = do
  i   <- iTopLevelModuleName <$> curIF
  top <- CC.topLevelModuleName (qnameModule q)
  let
    -- Global module prefix
    qms = mnameToList $ qnameModule q
    -- File-local module prefix
    localms = drop (size top) qms
    nm = fmap jsMember $ List1.snoc localms $ qnameName q
  if top == i
    then return (Self, nm)
    else return (Global (jsMod top), nm)

global :: QName -> TCM (Exp, JSQName)
global q = do
  d <- getConstInfo q
  case d of
    Defn { theDef = Constructor { conData = p } } -> do
      getConstInfo p >>= \case
        -- Lawrence 2026-08-14: TODO: switch to "constructor" now the encoding is changing anyway?
        -- Andreas, 2020-10-27, comment quotes outdated fact.
        -- anon. constructors are now M.R.constructor.
        -- We could simplify/remove the workaround by switching "record"
        -- to "constructor", but this changes the output of the JS compiler
        -- maybe in ways that break user's developments
        -- (if they link to Agda-generated JS).
        -- -- Rather annoyingly, the anonymous constructor of a record R in module M
        -- -- is given the name M.recCon, but a named constructor C
        -- -- is given the name M.R.C, sigh. This causes a lot of hoop-jumping
        -- -- in the map from Agda names to JS names, which we patch by renaming
        -- -- anonymous constructors to M.R.record.
        Defn { theDef = Record { recNamedCon = False } } -> do
          (m,ls) <- global' p
          return (m, ls <> singleton (MemberId "record"))
        _ -> global' (defName d)
    _ -> global' (defName d)

-- Reorder a list of exports to ensure def-before-use.
-- Note that this can diverge in the case when there is no such reordering.

-- Only top-level values are evaluated before definitions are added to the
-- module, so we put those last, ordered in dependency order. There can't be
-- any recursion between top-level values (unless termination checking has been
-- disabled and someone's written a non-sensical program), so reordering will
-- terminate.

reorder :: [Export] -> [Export]
reorder es = datas ++ funs ++ reorder' (Set.fromList $ map expName $ datas ++ funs) vals
  where
    (vs, funs)    = partition isTopLevelValue es
    (datas, vals) = partition isEmptyObject vs

reorder' :: Set JSQName -> [Export] -> [Export]
reorder' defs [] = []
reorder' defs (e : es) =
  let us = uses e `Set.difference` defs
  in  if null us
        then e : (reorder' (Set.insert (expName e) defs) es)
        else reorder' defs (insertAfter us e es)

isTopLevelValue :: Export -> Bool
isTopLevelValue (Export _ e) = case e of
  Object m | flatName `Map.member` m -> False
  Lambda{} -> False
  _        -> True

isEmptyObject :: Export -> Bool
isEmptyObject (Export _ e) = case e of
  Object m -> null m
  Lambda{} -> True
  _        -> False

insertAfter :: Set JSQName -> Export -> [Export] -> [Export]
insertAfter us e []                   = [e]
insertAfter us e (f : fs) | null us   = e : f : fs
insertAfter us e (f : fs) | otherwise =
  f : insertAfter (Set.delete (expName f) us) e fs

--------------------------------------------------
-- Main compiling clauses
--------------------------------------------------

type EnvWithOpts = (JSOptions, JSModuleEnv)

definition :: EnvWithOpts -> (QName,Definition) -> TCM (Maybe Export)
definition kit (q,d) = do
  reportSDoc "compile.js" 10 $ "compiling def:" <+> prettyTCM q
  (_,ls) <- global q
  d <- instantiateFull d

  definition' kit q d (defType d) ls

-- | Ensure that there is at most one pragma for a name.
checkCompilerPragmas :: QName -> TCM ()
checkCompilerPragmas q =
  caseMaybeM (getUniqueCompilerPragma jsBackendName q) (return ()) $ \ (CompilerPragma r s) -> do
  setCurrentRange r do
    -- Issue #3545: Warn user about ignored COMPILE pragma for defined functions.
    getConstInfo q <&> theDef >>= \case
      FunctionDefn{} -> whenM (T.isErasable q) $ warning $ PragmaCompileErased jsBackendName q
      _ -> return()
    -- If the pragma is not of the form "q = bla", complain.
    when (listToMaybe (words s) /= Just "=") do
      typeError $ JSBackendError BadCompilePragma

defJSDef :: Definition -> Maybe String
defJSDef def =
  case defCompilerPragmas jsBackendName def of
    [CompilerPragma _ s] -> Just (dropEquals s)
    []                   -> Nothing
    _:_:_                -> __IMPOSSIBLE__
  where
    dropEquals = dropWhile $ \ c -> isSpace c || c == '='

definition' :: EnvWithOpts -> QName -> Definition -> Type -> JSQName -> TCM (Maybe Export)
definition' kit q d t ls =
  if not (jsCompile (snd kit)) || not (usableModality d)
  then return Nothing
  else do
  checkCompilerPragmas q
  case theDef d of
    -- coinduction
    Constructor{}
      | Just q == (nameOfSharp <$> jsCoinductionKit (snd kit)) -> do
      return Nothing
    Function{}
      | Just q == (nameOfFlat <$> jsCoinductionKit (snd kit)) -> do
      ret $ Lambda 1 $ Apply (Lookup (local 0) flatName) []

    DataOrRecSig{} -> __IMPOSSIBLE__

    Axiom{} | Just e <- defJSDef d -> plainJS e
    Axiom{} | otherwise -> ret Undefined

    GeneralizableVar{} -> return Nothing

    Function{} | Just e <- defJSDef d -> plainJS e
    Function{} | otherwise -> do

      reportSDoc "compile.js" 5 $ "compiling fun:" <+> prettyTCM q
      let mTreeless = T.toTreeless T.EagerEvaluation q
      caseMaybeM mTreeless (pure Nothing) $ \ funBody -> do
        used <- fromMaybe [] <$> getCompiledArgUse q
        reportSDoc "compile.js" 30 $ " compiled treeless fun:" <+> pretty funBody
        reportSDoc "compile.js" 40 $ " argument usage:" <+> (text . show) used

        funBody' <- compileTerm kit funBody

        reportSDoc "compile.js" 30 $ " compiled JS fun:" <+> (text . show) funBody'
        return $
          if funBody' == Null then Nothing
          else Just $ Export ls funBody'

    Primitive{primName = p}
      | p == builtin_glueU ->
        -- The string prim^glueU is not a valid JS name.
        plainJS "agdaRTS.prim_glueU"
      | p == builtin_unglueU ->
        -- The string prim^unglueU is not a valid JS name.
        plainJS "agdaRTS.prim_unglueU"
      | p `Set.member` primitives ->
        plainJS $ "agdaRTS." ++ getBuiltinId p
      | Just e <- defJSDef d ->
        plainJS e
      | p `Set.member` undefinedPrimitives ->
        ret Undefined
      | otherwise -> do
        warning $ UnknownJSPrimitive $ getBuiltinId p
        ret Undefined
    PrimitiveSort{} -> return Nothing

    Datatype{} -> do
        T.computeErasedConstructorArgs q
        ret emp
    Record{} -> do
        T.computeErasedConstructorArgs q
        return Nothing

    Constructor{} | Just e <- defJSDef d -> plainJS e
    -- Encode constructor definitions to JS functions that construct Tagged Arrays
    -- (see the note "Implementing data types")
    Constructor
      { conArity = conArity     -- Number of fields stored in the constructor
      } -> do
      let l = List1.last ls
      ret
        $ curriedLambda conArity
        $ Array $ MemberIdInString l : [Local (LocalId i) | i <- reverse [0..conArity-1]]

    AbstractDefn{} -> __IMPOSSIBLE__
  where
    ret = return . Just . Export ls
    plainJS = ret . PlainJS

-- Implementing data types
--------------------------

-- Data constructors are compiled to arrays where the 0th element is a string tag.
-- Such arrays are called 'Tagged Arrays'
--
-- For example, given the data type
--
--      data Foo (A : Set) : Set where
--        c1 : Foo A
--        c2 : X -> Y -> Foo A
--        c3 : Foo A -> Foo A
--
-- here is how "Foo" is compiled:
--
--  * A constructor definition, e.g.
--
--        c2 : X -> Y -> Foo A
--
--    compiles to
--
--        exports["Foo"]["c2"] = x => y => ["c2", x, y]
--
--    notice how the data-type parameter A does not become a parameter of the constructor c2.
--    Nor do any module parameters.
--
--  * A constructor application, e.g.
--
--        c2 E1 E2
--
--    compiles to
--
--        exports["Foo"]["c2"](E1)(E2)
--
--  * A case split, e.g.
--
--        case p of
--          (c1    ) -> E1
--          (c2 x y) -> E2          (where E2 = ...x ... y ...)
--          (c3 f  ) -> E3          (where E3 = ... f ...     )
--
--    compiles to
--
--          (p[0] == "c1") ? E1
--        : (p[0] == "c2") ? E2     (where E2 = ... p[1] ... p[2] ...)
--        : (p[0] == "c3") ? E3     (where E3 = ... p[1] ...         )
--        : undefined
--
--    unless a there is a {-# COMPILE JS Foo = <split> #-} pragma,
--    in which case this case split compiles to
--
--        <split>
--            { "c1": () => E1
--            , "c2": (x,y) => E2           (where E2 = ... x ... y ... )
--            , "c3": (f) => E3             (where E3 = ... f ...)
--            }
--
--  Record types are compiled like single-argument data types

compileTerm :: EnvWithOpts -> T.TTerm -> TCM Exp
compileTerm kit = go
  where
    go :: T.TTerm -> TCM Exp
    go = \case
      T.TVar x -> return $ Local $ LocalId x
      T.TDef q -> do
        d <- getConstInfo q
        case theDef d of
          -- Datatypes and records are erased
          Datatype {} -> return (String "*")
          Record {} -> return (String "*")
          _ -> qname q
      T.TApp (T.TCon q) [x]
        | Just q == (nameOfSharp <$> jsCoinductionKit (snd kit)) -> do
        x <- go x
        let evalThunk = unlines
              [ "function() {"
              , "  delete this.flat;"
              , "  var result = this.__flat_helper();"
              , "  delete this.__flat_helper;"
              , "  this.flat = function() { return result; };"
              , "  return result;"
              , "}"
              ]
        return $ Object $ Map.fromListWith __IMPOSSIBLE__
          [(flatName, PlainJS evalThunk)
          ,(MemberId "__flat_helper", Lambda 0 x)]
      T.TApp t xs -> do
            -- Lawrence 2026-08: evaluating version hangs on Issue7595:
            -- curriedApply' <$> go t <*> mapM go xs
            curriedApply <$> go t <*> mapM go xs
      T.TLam t -> Lambda 1 <$> go t
      T.TLet T.Strict t e -> do
        t' <- go t
        e' <- go e
        return $ Apply (Lambda 1 e') [t']
      -- `let x = t in e` is compiled to `(x => e[x()/x])(() => t)` so that `t`
      -- is only evaluated inside the body
      T.TLet T.NonStrict t e -> do
        t' <- Lambda 0 <$> go t
        e' <- substShift 1 1 [Apply (Local (LocalId 0)) []] <$> go e
        return $ Apply (Lambda 1 e') [t']
      T.TLit l -> return $ literal l
      -- Encode constructor applications to Tagged Arrays
      -- (see the note "Implementing data types")
      T.TCon q -> qname q
      t@(T.TCase sc ci@(T.CaseInfo{caseType = T.CTData dt}) def alts) -> do
        pragma <- defJSDef <$> getConstInfo dt
        let isReachable = not (T.isUnreachable def)
        case (pragma, isReachable) of
          -- Recursive case (COMPILE JS pragma present, inexhaustive match): make exhautive & try again
          (Just _, True) -> go =<< T.eliminateCaseDefaultAtTopLevelIfPresent t
          -- Base case (COMPILE JS pragma present, all cases handled): emit call to pragma
          (Just e, False) -> compileCaseWithPragma e kit sc alts
          -- Base case (no COMPILE JS pragma): compile as usual
          (Nothing, _) -> compileCaseNoPragma kit sc def alts
      T.TCase sc ci def alts -> compileCaseNoPragma kit sc def alts
      T.TPrim p -> return $ compilePrim p
      T.TUnit -> unit
      T.TSort -> unit
      T.TErased -> unit
      T.TError T.TUnreachable -> return Undefined
      T.TError T.TMeta{}      -> return Undefined
      T.TCoerce t -> go t

    unit = return Null

-- Compiles a case split, without consulting any COMPILE JS pragmas
-- Returns a chain of ternary expressions
-- (see the note "Implementing data types")
compileCaseNoPragma :: EnvWithOpts -> Int -> T.TTerm -> [T.TAlt] -> TCM Exp
compileCaseNoPragma kit sc def alts = do
  def' <- compileTerm kit def
  foldrM (compileAlt kit sc) def' alts

-- Compile a case split, using a COMPILE JS pragma on the data type.
-- Precondition: cases present for all constructors of data type
-- Returns a call to the pragma
-- (see the note "Implementing data types")
compileCaseWithPragma :: String -> EnvWithOpts -> Int -> [T.TAlt] -> TCM Exp
compileCaseWithPragma pragmaContents kit sc alts = do
  let scrutinee = Local (LocalId sc)
  alts' <- alts & traverse \case
    T.TACon con nargs body -> do
      mid <- visitorName con
      body <- Lambda nargs <$> compileTerm kit body
      return (mid, body)
    _ -> __IMPOSSIBLE__
  return $ apply (PlainJS pragmaContents) [scrutinee, Object $ Map.fromListWith __IMPOSSIBLE__ alts']

-- Compiles a single treeless alternative (+ default case),
-- to a Ternary expression (see the note "Implementing data types")
compileAlt :: EnvWithOpts -> Int -> T.TAlt -> Exp -> TCM Exp
compileAlt kit sc (T.TACon {aCon = aCon, aArity = aArity, aBody = aBody}) def = do
  let scrutinee = Local (LocalId sc)
  body <- compileTerm kit aBody
  -- Lawrence 2026-08: evaluating versions hang on Issue7595:
  --    let body' = shiftFrom aArity 0 $ subst' aArity [Lookup scrutinee (MemberIndex i) | i <- [1 .. aArity]] body
  --    let body' = curriedApply' (curriedLambda aArity body) [Lookup scrutinee (MemberIndex i) | i <- [1 .. aArity]]
  --  but non-evalauting versions OK:
  -- let body' = curriedApply (curriedLambda aArity body) [Lookup scrutinee (MemberIndex i) | i <- [1 .. aArity]]
  let body' = shiftFrom aArity 0 $ subst aArity [Lookup scrutinee (MemberIndex i) | i <- [1 .. aArity]] body
  mid <- visitorName aCon
  pure $ Ternary (BinOp (Lookup scrutinee (MemberIndex 0)) "==" (MemberIdInString mid)) body' def
compileAlt kit _ (T.TAGuard {aGuard = aGuard, aBody = aBody}) def = do
  guard <- compileTerm kit aGuard
  body <- compileTerm kit aBody
  pure $ Ternary guard body def
compileAlt kit sc (T.TALit {aLit = LitQName q, aBody = aBody}) def = do
  let scrutinee = Local (LocalId sc)
  body <- compileTerm kit aBody
  pure $ Ternary (BinOp (Lookup scrutinee (MemberId "name")) "==" (String $ T.pack $ prettyShow q)) body def
-- Lawrence 2026-08: I suspect the lack of special case for LitMeta is buggy,
-- but it does not break the existing tests
compileAlt kit sc (T.TALit {aLit = aLit, aBody = aBody}) def = do
  let scrutinee = Local (LocalId sc)
  body <- compileTerm kit aBody
  pure $ Ternary (BinOp scrutinee "==" (literal aLit)) body def

compilePrim :: T.TPrim -> Exp
compilePrim p =
  case p of
    T.PIf -> curriedLambda 3 $ If (local 2) (local 1) (local 0)
    T.PEqI -> binOp "agdaRTS.uprimIntegerEqual"
    T.PEqF -> binOp "agdaRTS.uprimFloatEquality"
    T.PEqQ -> binOp "agdaRTS.uprimQNameEquality"
    T.PEqS -> primEq
    T.PEqC -> primEq
    T.PGeq -> binOp "agdaRTS.uprimIntegerGreaterOrEqualThan"
    T.PLt -> binOp "agdaRTS.uprimIntegerLessThan"
    T.PAdd -> binOp "agdaRTS.uprimIntegerPlus"
    T.PSub -> binOp "agdaRTS.uprimIntegerMinus"
    T.PMul -> binOp "agdaRTS.uprimIntegerMultiply"
    T.PRem -> binOp "agdaRTS.uprimIntegerRem"
    T.PQuot -> binOp "agdaRTS.uprimIntegerQuot"
    T.PAdd64 -> binOp "agdaRTS.uprimWord64Plus"
    T.PSub64 -> binOp "agdaRTS.uprimWord64Minus"
    T.PMul64 -> binOp "agdaRTS.uprimWord64Multiply"
    T.PRem64 -> binOp "agdaRTS.uprimIntegerRem"     -- -|
    T.PQuot64 -> binOp "agdaRTS.uprimIntegerQuot"   --  > These can use the integer functions
    T.PEq64 -> binOp "agdaRTS.uprimIntegerEqual"    --  |
    T.PLt64 -> binOp "agdaRTS.uprimIntegerLessThan" -- -|
    T.PITo64 -> unOp "agdaRTS.primWord64FromNat"
    T.P64ToI -> unOp "agdaRTS.primWord64ToNat"
    T.PSeq -> binOp "agdaRTS.primSeq"
  where binOp js = curriedLambda 2 $ apply (PlainJS js) [local 1, local 0]
        unOp js  = curriedLambda 1 $ apply (PlainJS js) [local 0]
        primEq   = curriedLambda 2 $ BinOp (local 1) "===" (local 0)

visitorName :: QName -> TCM MemberId
visitorName q = List1.last . snd <$> global q

flatName :: MemberId
flatName = MemberId "flat"

local :: Nat -> Exp
local = Local . LocalId

qname :: QName -> TCM Exp
qname q = do
  (e,ls) <- global q
  return (foldl Lookup e ls)

{-# INLINABLE literal #-}
literal :: Literal -> Exp
literal = \case
  (LitNat    x) -> Integer x
  (LitWord64 x) -> Integer (fromIntegral x)
  (LitFloat  x) -> Double  x
  (LitString x) -> String  x
  (LitChar   x) -> Char    x
  (LitQName  x) -> litqname x
  (LitMeta _ m) -> litmeta m

litqname :: QName -> Exp
litqname q =
  Object $ Map.fromListWith __IMPOSSIBLE__
    [ (mem "id", Integer $ fromIntegral n)
    , (mem "moduleId", Integer $ fromIntegral m)
    , (mem "name", String $ T.pack $ prettyShow q)
    , (mem "fixity", litfixity fx)]
  where
    mem = MemberId
    NameId n (ModuleNameHash m) = nameId q
    fx = theFixity $ nameFixity $ qnameName q

    litfixity :: Fixity -> Exp
    litfixity fx = Object $ Map.fromListWith __IMPOSSIBLE__
      [ (mem "assoc", litAssoc $ fixityAssoc fx)
      , (mem "prec", litPrec $ fixityLevel fx)]

    -- TODO this will probably not work well together with the necessary FFI bindings
    litAssoc NonAssoc   = String "non-assoc"
    litAssoc LeftAssoc  = String "left-assoc"
    litAssoc RightAssoc = String "right-assoc"

    litPrec Unrelated   = String "unrelated"
    litPrec (Related l) = Double l

litmeta :: MetaId -> Exp
litmeta (MetaId m h) =
  Object $ Map.fromListWith __IMPOSSIBLE__
    [ (MemberId "id", Integer $ fromIntegral m)
    , (MemberId "module", Integer $ fromIntegral $ moduleNameHash h) ]


--------------------------------------------------
-- Writing out an ECMAScript module
--------------------------------------------------

writeModule :: Bool -> JSModuleStyle -> Module -> TCM ()
writeModule minify ms m = do
  out <- outFile ms (modName m)
  liftIO (writeFile out (JSPretty.prettyShow minify ms m))

outFile :: JSModuleStyle -> GlobalId -> TCM FilePath
outFile ms m = do
  mdir <- compileDir
  let (fdir, fn) = splitFileName (jsFileName ms m)
  let dir = mdir </> fdir
      fp  = dir </> fn
  liftIO $ createDirectoryIfMissing True dir
  return fp

-- | Primitives implemented in the JS Agda RTS.
primitives :: Set PrimitiveId
primitives = Set.fromList
  [ PrimShowInteger

  -- Natural number functions
  -- , PrimNatPlus                 -- missing
  , PrimNatMinus
  -- , PrimNatTimes                -- missing
  -- , PrimNatDivSucAux            -- missing
  -- , PrimNatModSucAux            -- missing
  -- , PrimNatEquality             -- missing
  -- , PrimNatLess                 -- missing
  -- , PrimShowNat                 -- missing

  -- Machine words
  , PrimWord64ToNat
  , PrimWord64FromNat
  -- , PrimWord64ToNatInjective    -- missing

  -- Level functions
  -- , PrimLevelZero               -- missing
  -- , PrimLevelSuc                -- missing
  -- , PrimLevelMax                -- missing

  -- Floating point functions
  , PrimFloatEquality
  , PrimFloatInequality
  , PrimFloatLess
  , PrimFloatIsInfinite
  , PrimFloatIsNaN
  , PrimFloatIsNegativeZero
  , PrimFloatIsSafeInteger
  , PrimFloatToWord64
  -- , PrimFloatToWord64Injective  -- missing
  , PrimNatToFloat
  , PrimIntToFloat
  -- , PrimFloatRound              -- in Agda.Builtin.Float
  -- , PrimFloatFloor              -- in Agda.Builtin.Float
  -- , PrimFloatCeiling            -- in Agda.Builtin.Float
  -- , PrimFloatToRatio            -- in Agda.Builtin.Float
  , PrimRatioToFloat
  -- , PrimFloatDecode             -- in Agda.Builtin.Float
  -- , PrimFloatEncode             -- in Agda.Builtin.Float
  , PrimShowFloat
  , PrimFloatPlus
  , PrimFloatMinus
  , PrimFloatTimes
  , PrimFloatNegate
  , PrimFloatDiv
  , PrimFloatSqrt
  , PrimFloatExp
  , PrimFloatLog
  , PrimFloatSin
  , PrimFloatCos
  , PrimFloatTan
  , PrimFloatASin
  , PrimFloatACos
  , PrimFloatATan
  , PrimFloatATan2
  , PrimFloatSinh
  , PrimFloatCosh
  , PrimFloatTanh
  , PrimFloatASinh
  , PrimFloatACosh
  , PrimFloatATanh
  , PrimFloatPow

  -- Character functions
  -- , PrimCharEquality            -- in Agda.Builtin.Char
  -- , PrimIsLower                 -- in Agda.Builtin.Char
  -- , PrimIsDigit                 -- in Agda.Builtin.Char
  -- , PrimIsAlpha                 -- in Agda.Builtin.Char
  -- , PrimIsSpace                 -- in Agda.Builtin.Char
  -- , PrimIsAscii                 -- in Agda.Builtin.Char
  -- , PrimIsLatin1                -- in Agda.Builtin.Char
  -- , PrimIsPrint                 -- in Agda.Builtin.Char
  -- , PrimIsHexDigit              -- in Agda.Builtin.Char
  -- , PrimToUpper                 -- in Agda.Builtin.Char
  -- , PrimToLower                 -- in Agda.Builtin.Char
  -- , PrimCharToNat               -- in Agda.Builtin.Char
  -- , PrimCharToNatInjective      -- missing
  -- , PrimNatToChar               -- in Agda.Builtin.Char
  -- , PrimShowChar                -- in Agda.Builtin.String

  -- String functions
  -- , PrimStringToList            -- in Agda.Builtin.String
  -- , PrimStringToListInjective   -- missing
  -- , PrimStringFromList          -- in Agda.Builtin.String
  -- , PrimStringFromListInjective -- missing
  -- , PrimStringAppend            -- in Agda.Builtin.String
  -- , PrimStringEquality          -- in Agda.Builtin.String
  -- , PrimShowString              -- in Agda.Builtin.String
  -- , PrimStringUncons            -- in Agda.Builtin.String

  -- Other stuff
  -- , PrimEraseEquality           -- missing
  -- , PrimForce                   -- missing
  -- , PrimForceLemma              -- missing
  , PrimQNameEquality
  , PrimQNameLess
  , PrimShowQName
  , PrimQNameFixity
  -- , PrimQNameToWord64s          -- missing
  -- , PrimQNameToWord64sInjective -- missing
  , PrimMetaEquality
  , PrimMetaLess
  , PrimShowMeta
  , PrimMetaToNat
  -- , PrimMetaToNatInjective      -- missing
  , PrimQrec
  , builtinIMin
  , builtinIMax
  , builtinINeg
  , PrimPartial
  , PrimPartialP
  , builtinPOr
  , builtinComp
  , builtinTrans
  , builtinHComp
  , builtinSubOut
  , builtin_glueU
  , builtin_unglueU
  , builtinFaceForall
  -- , builtinGlue                   -- missing
  -- , builtin_glue                  -- missing
  -- , builtin_unglue                -- missing
  ]

-- | Primitives that are intentionally compiled to @Undefined@ by the
-- JS backend (e.g. because they are erased, they are type-level only,
-- or they are implemented in Agda). Any primitive not in 'primitives',
-- 'undefinedPrimitives', or handled via 'defJSDef' will trigger an
-- 'UnknownJSPrimitive' warning.
undefinedPrimitives :: Set PrimitiveId
undefinedPrimitives = Set.fromList
  [ -- Natural number functions
    PrimNatPlus
  , PrimNatTimes
  , PrimNatDivSucAux
  , PrimNatModSucAux
  , PrimNatEquality
  , PrimNatLess
  , PrimShowNat

  -- Machine words
  , PrimWord64ToNatInjective

  -- Level functions
  , PrimLevelZero
  , PrimLevelSuc
  , PrimLevelMax

  -- Floating point functions (implemented in Agda.Builtin.Float)
  , PrimFloatRound
  , PrimFloatFloor
  , PrimFloatCeiling
  , PrimFloatToRatio
  , PrimFloatDecode
  , PrimFloatEncode
  , PrimFloatToWord64Injective

  -- Character functions (implemented in Agda.Builtin.Char)
  , PrimCharEquality
  , PrimIsLower
  , PrimIsDigit
  , PrimIsAlpha
  , PrimIsSpace
  , PrimIsAscii
  , PrimIsLatin1
  , PrimIsPrint
  , PrimIsHexDigit
  , PrimToUpper
  , PrimToLower
  , PrimCharToNat
  , PrimCharToNatInjective
  , PrimNatToChar
  , PrimShowChar

  -- String functions (implemented in Agda.Builtin.String)
  , PrimStringToList
  , PrimStringToListInjective
  , PrimStringFromList
  , PrimStringFromListInjective
  , PrimStringAppend
  , PrimStringEquality
  , PrimShowString
  , PrimStringUncons

  -- Other
  , PrimEraseEquality
  , PrimForce
  , PrimForceLemma
  , PrimQNameToWord64s
  , PrimQNameToWord64sInjective
  , PrimMetaToNatInjective

  -- Cubical (missing)
  , builtinGlue
  , builtin_glue
  , builtin_unglue
  ]
