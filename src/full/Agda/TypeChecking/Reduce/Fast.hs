{-# LANGUAGE CPP #-}
{-# LANGUAGE MagicHash #-}
-- {-# OPTIONS_GHC -ddump-simpl -dsuppress-all -dno-suppress-type-signatures -ddump-to-file -dno-typeable-binds #-}
{-# OPTIONS_GHC -fmax-worker-args=15 #-}
#if  __GLASGOW_HASKELL__ > 902
{-# OPTIONS_GHC -fworker-wrapper-cbv #-}
#endif


{-|

This module implements the Agda Abstract Machine used for compile-time reduction. It's a
call-by-need environment machine with an implicit heap maintained using 'STRef's. See the 'AM' type
below for a description of the machine.

Some other tricks that improves performance:

- Memoise getConstInfo.

  A big chunk of the time during reduction is spent looking up definitions in the signature. Any
  long-running reduction will use only a handful definitions though, so memoising getConstInfo is a
  big win.

- Optimised case trees.

  Since we memoise getConstInfo we can do some preprocessing of the definitions, returning a
  'CompactDef' instead of a 'Definition'. In particular we streamline the case trees used for
  matching in a few ways:

    - Drop constructor arity information.
    - Use NameId instead of QName as map keys.
    - Special branch for natural number successor.

  None of these changes would make sense to incorporate into the actual case trees. The first two
  loses information that we need in other places and the third would complicate a lot of code
  working with case trees.

  'CompactDef' also has a special representation for built-in/primitive
  functions that can be implemented as pure functions from 'Literal's.

-}
module Agda.TypeChecking.Reduce.Fast
  ( fastReduce, fastNormalise ) where

import Prelude hiding ((!!), null)

import Data.Foldable hiding (null)
import Control.Applicative hiding (empty)
import Control.Monad.ST
import Control.Monad.ST.Unsafe (unsafeSTToIO, unsafeInterleaveST)

import qualified Data.HashMap.Strict as HMap
import Data.Map (Map)
import qualified Data.Map as Map
import qualified Data.Map.Strict as MapS
import qualified Data.IntMap as IntMap
import qualified Data.IntSet as IntSet
import qualified Data.List as List
import Data.Text (Text)
import qualified Data.Text as T

import System.IO.Unsafe (unsafeDupablePerformIO)
import Data.IORef
import Data.STRef
import Data.Char

import Agda.Syntax.Common
import Agda.Syntax.Internal
import Agda.Syntax.Literal

import Agda.TypeChecking.CompiledClause
import Agda.TypeChecking.Monad hiding (Closure(..))
import Agda.TypeChecking.Reduce as R
import Agda.TypeChecking.Rewriting (rewrite)
import Agda.TypeChecking.Substitute

import Agda.Interaction.Options

import Agda.Utils.CallStack ( withCurrentCallStack )
import Agda.Utils.Char
import Agda.Utils.Float
import Agda.Utils.Lens
import Agda.Utils.List
import Agda.Utils.Maybe
import Agda.Utils.Maybe.Unboxable
import Agda.Utils.Memo (memoUnsafeInt)
import Agda.Utils.Monad
import Agda.Utils.Null (empty, null)
import Agda.Utils.Functor
import Agda.Syntax.Common.Pretty
import Agda.Utils.Size
import Agda.Utils.Zipper
import Agda.Utils.SmallSet qualified as SmallSet
import Agda.Utils.VarSet qualified as VarSet

import Agda.Utils.Impossible

import Debug.Trace

-- * Compact definitions

-- This is what the memoised getConstInfo returns. We essentially pick out only the
-- information needed for fast reduction from the definition.

data CompactDef =
  CompactDef { cdefUnconfirmed    :: Bool
             , cdefDef            :: CompactDefn
             , cdefRewriteRules   :: RewriteRules
             }

data CompactDefn
  = CFun  { cfunCompiled  :: FastCompiledClauses, cfunProjection :: Maybe QName }
  | CCon  { cconSrcCon :: ConHead, cconArity :: !Int }
  | CForce   -- ^ primForce
  | CErase   -- ^ primErase
  | CTyCon   -- ^ Datatype or record type. Need to know this for primForce.
  | CAxiom   -- ^ Axiom or abstract defn
  | CPrimOp !Int ([Literal] -> Term) (Maybe FastCompiledClauses)
            -- ^ Literals in reverse argument order
  | COther  -- ^ In this case we fall back to slow reduction

data BuiltinEnv = BuiltinEnv
  { bZero, bSuc, bTrue, bFalse, bRefl :: Maybe ConHead
  , bPrimForce, bPrimErase  :: Maybe QName }

-- | Compute a 'CompactDef' from a regular definition.
compactDef ::
     BuiltinEnv -> Definition -> Bool -> RewriteRules
  -> ReduceM CompactDef
compactDef bEnv def copatterns rewr = do

  shouldReduce <- shouldReduceDef (defName def)
  allowed      <- viewTC eAllowedReductions

  let isConOrProj = case theDef def of
        Constructor{} -> True
        Function { funProjection = Right{} } -> True
        _ -> False

  let allowReduce =
             shouldReduce
          && (
                   (RecursiveReductions `SmallSet.member` allowed)
                || (isConOrProj && ProjectionReductions `SmallSet.member` allowed)
                || (isInlineFun (theDef def) && InlineReductions `SmallSet.member` allowed)
                || (definitelyNonRecursive_ (theDef def) && (
                       (copatterns && CopatternReductions `SmallSet.member` allowed)
                    || (FunctionReductions `SmallSet.member` allowed))
                   )
             )
          && (not (defNonterminating def) || SmallSet.member NonTerminatingReductions allowed)
             -- WARNING: don't use isPropM here because it relies on reduction,
             -- which causes an infinite loop.
          && (not $ isProp $ getSort $ defType def)
          && (not (isIrrelevant def))

  cdefn <-
    case theDef def of
      _ | not allowReduce -> pure CAxiom
      _ | Just (defName def) == bPrimForce bEnv   -> pure CForce
      _ | Just (defName def) == bPrimErase bEnv ->
          case telView' (defType def) of
            TelV tel _ | natSize tel == 5 -> pure CErase
                       | otherwise        -> pure COther
                          -- Non-standard equality. Fall back to slow reduce.
      _ | defBlocked def /= notBlocked_ -> pure COther -- Blocked definition
      Constructor{conSrcCon = c, conArity = n} -> pure CCon{cconSrcCon = c, cconArity = n}
      Function{funCompiled = Just cc, funClauses = _:_, funProjection = proj} ->
        pure CFun{ cfunCompiled   = fastCompiledClauses bEnv cc
                 , cfunProjection = projOrig <$> either (const Nothing) Just proj }
      Function{funClauses = []}      -> pure CAxiom
      Function{}                     -> pure COther -- Incomplete definition
      Datatype{dataClause = Nothing} -> pure CTyCon
      Record{recClause = Nothing}    -> pure CTyCon
      Datatype{}                     -> pure COther -- TODO
      Record{}                       -> pure COther -- TODO
      Axiom{}                        -> pure CAxiom
      DataOrRecSig{}                 -> pure CAxiom
      AbstractDefn{}                 -> pure CAxiom
      GeneralizableVar{}             -> __IMPOSSIBLE__
      PrimitiveSort{}                -> pure COther -- TODO
      Primitive{}
        | not (FunctionReductions `SmallSet.member` allowed)
        -> pure CAxiom
      Primitive{ primName = name, primCompiled = cc } ->
        case name of
          -- "primShowInteger"            -- integers are not literals

          -- Natural numbers
          PrimNatPlus                  -> mkPrim 2 $ natOp (+)
          PrimNatMinus                 -> mkPrim 2 $ natOp (\ x y -> max 0 (x - y))
          PrimNatTimes                 -> mkPrim 2 $ natOp (*)
          PrimNatDivSucAux             -> mkPrim 4 $ natOp4 divAux
          PrimNatModSucAux             -> mkPrim 4 $ natOp4 modAux
          PrimNatLess                  -> mkPrim 2 $ natRel (<)
          PrimNatEquality              -> mkPrim 2 $ natRel (==)

          -- Word64
          PrimWord64ToNat              -> mkPrim 1 $ \ [LitWord64 a] -> nat (fromIntegral a)
          PrimWord64FromNat            -> mkPrim 1 $ \ [LitNat a]    -> word (fromIntegral a)

          -- Levels
          -- "primLevelZero"              -- levels are not literals
          -- "primLevelSuc"               -- levels are not literals
          -- "primLevelMax"               -- levels are not literals

          -- Floats
          PrimFloatInequality          -> mkPrim 2 $ floatRel (<=)
          PrimFloatEquality            -> mkPrim 2 $ floatRel (==)
          PrimFloatLess                -> mkPrim 2 $ floatRel (<)
          PrimFloatIsInfinite          -> mkPrim 1 $ floatPred isInfinite
          PrimFloatIsNaN               -> mkPrim 1 $ floatPred isNaN
          PrimFloatIsNegativeZero      -> mkPrim 1 $ floatPred isNegativeZero
          PrimFloatIsSafeInteger       -> mkPrim 1 $ floatPred isSafeInteger
          -- "primFloatToWord64"          -- returns a maybe
          -- "primFloatToWord64Injective" -- identities are not literals
          PrimNatToFloat               -> mkPrim 1 $ \ [LitNat a] -> float (fromIntegral a)
          -- "primIntToFloat"             -- integers are not literals
          -- "primFloatRound"             -- integers and maybe are not literals
          -- "primFloatFloor"             -- integers and maybe are not literals
          -- "primFloatCeiling"           -- integers and maybe are not literals
          -- "primFloatToRatio"           -- integers and sigma are not literals
          -- "primRatioToFloat"           -- integers are not literals
          -- "primFloatDecode"            -- integers and sigma are not literals
          -- "primFloatEncode"            -- integers are not literals
          PrimFloatPlus                -> mkPrim 2 $ floatOp (+)
          PrimFloatMinus               -> mkPrim 2 $ floatOp (-)
          PrimFloatTimes               -> mkPrim 2 $ floatOp (*)
          PrimFloatNegate              -> mkPrim 1 $ floatFun negate
          PrimFloatDiv                 -> mkPrim 2 $ floatOp (/)
          PrimFloatSqrt                -> mkPrim 1 $ floatFun sqrt
          PrimFloatExp                 -> mkPrim 1 $ floatFun exp
          PrimFloatLog                 -> mkPrim 1 $ floatFun log
          PrimFloatSin                 -> mkPrim 1 $ floatFun sin
          PrimFloatCos                 -> mkPrim 1 $ floatFun cos
          PrimFloatTan                 -> mkPrim 1 $ floatFun tan
          PrimFloatASin                -> mkPrim 1 $ floatFun asin
          PrimFloatACos                -> mkPrim 1 $ floatFun acos
          PrimFloatATan                -> mkPrim 1 $ floatFun atan
          PrimFloatATan2               -> mkPrim 2 $ floatOp atan2
          PrimFloatSinh                -> mkPrim 1 $ floatFun sinh
          PrimFloatCosh                -> mkPrim 1 $ floatFun cosh
          PrimFloatTanh                -> mkPrim 1 $ floatFun tanh
          PrimFloatASinh               -> mkPrim 1 $ floatFun asinh
          PrimFloatACosh               -> mkPrim 1 $ floatFun acosh
          PrimFloatATanh               -> mkPrim 1 $ floatFun atanh
          PrimFloatPow                 -> mkPrim 2 $ floatOp (**)
          PrimShowFloat                -> mkPrim 1 $ \ [LitFloat a] -> string (show a)

          -- Characters
          PrimCharEquality             -> mkPrim 2 $ charRel (==)
          PrimIsLower                  -> mkPrim 1 $ charPred isLower
          PrimIsDigit                  -> mkPrim 1 $ charPred isDigit
          PrimIsAlpha                  -> mkPrim 1 $ charPred isAlpha
          PrimIsSpace                  -> mkPrim 1 $ charPred isSpace
          PrimIsAscii                  -> mkPrim 1 $ charPred isAscii
          PrimIsLatin1                 -> mkPrim 1 $ charPred isLatin1
          PrimIsPrint                  -> mkPrim 1 $ charPred isPrint
          PrimIsHexDigit               -> mkPrim 1 $ charPred isHexDigit
          PrimToUpper                  -> mkPrim 1 $ charFun toUpper
          PrimToLower                  -> mkPrim 1 $ charFun toLower
          PrimCharToNat                -> mkPrim 1 $ \ [LitChar a] -> nat (fromIntegral (fromEnum a))
          PrimNatToChar                -> mkPrim 1 $ \ [LitNat a] -> char (integerToChar a)
          PrimShowChar                 -> mkPrim 1 $ \ [a] -> string (prettyShow a)

          -- Strings
          -- "primStringToList"           -- lists are not literals (TODO)
          -- "primStringFromList"         -- lists are not literals (TODO)
          PrimStringAppend             -> mkPrim 2 $ \ [LitString a, LitString b] -> text (b <> a)
          PrimStringEquality           -> mkPrim 2 $ \ [LitString a, LitString b] -> bool (b == a)
          PrimShowString               -> mkPrim 1 $ \ [a] -> string (prettyShow a)

          -- "primErase"
          -- "primForce"
          -- "primForceLemma"
          PrimQNameEquality            -> mkPrim 2 $ \ [LitQName a, LitQName b] -> bool (b == a)
          PrimQNameLess                -> mkPrim 2 $ \ [LitQName a, LitQName b] -> bool (b < a)
          PrimShowQName                -> mkPrim 1 $ \ [LitQName a] -> string (prettyShow a)
          -- "primQNameFixity"            -- fixities are not literals (TODO)
          PrimMetaEquality             -> mkPrim 2 $ \ [LitMeta _ a, LitMeta _ b] -> bool (b == a)
          PrimMetaLess                 -> mkPrim 2 $ \ [LitMeta _ a, LitMeta _ b] -> bool (b < a)
          PrimShowMeta                 -> mkPrim 1 $ \ [LitMeta _ a] -> string (prettyShow a)

          _                            -> pure COther
        where
          fcc = fastCompiledClauses bEnv <$> cc
          mkPrim n op = pure $ CPrimOp n op fcc

          divAux k m n j = k + div (max 0 $ n + m - j) (m + 1)
          modAux k m n j | n > j     = mod (n - j - 1) (m + 1)
                         | otherwise = k + n

          ~(Just true)  = bTrue  bEnv <&> \ c -> Con c ConOSystem []
          ~(Just false) = bFalse bEnv <&> \ c -> Con c ConOSystem []

          bool   a = if a then true else false
          nat    a = Lit . LitNat    $! a
          word   a = Lit . LitWord64 $! a
          float  a = Lit . LitFloat  $! a
          text   a = Lit . LitString $! a
          string a = text (T.pack a)
          char   a = Lit . LitChar   $! a

          -- Remember reverse order!
          natOp f [LitNat a, LitNat b] = nat (f b a)
          natOp _ _ = __IMPOSSIBLE__

          natOp4 f [LitNat a, LitNat b, LitNat c, LitNat d] = nat (f d c b a)
          natOp4 _ _ = __IMPOSSIBLE__

          natRel f [LitNat a, LitNat b] = bool (f b a)
          natRel _ _ = __IMPOSSIBLE__

          floatFun f [LitFloat a] = float (f a)
          floatFun _ _ = __IMPOSSIBLE__

          floatOp f [LitFloat a, LitFloat b] = float (f b a)
          floatOp _ _ = __IMPOSSIBLE__

          floatPred f [LitFloat a] = bool (f a)
          floatPred _ _ = __IMPOSSIBLE__

          floatRel f [LitFloat a, LitFloat b] = bool (f b a)
          floatRel _ _ = __IMPOSSIBLE__

          charFun f [LitChar a] = char (f a)
          charFun _ _ = __IMPOSSIBLE__

          charPred f [LitChar a] = bool (f a)
          charPred _ _ = __IMPOSSIBLE__

          charRel f [LitChar a, LitChar b] = bool (f b a)
          charRel _ _ = __IMPOSSIBLE__

  return $
    CompactDef { cdefUnconfirmed    = defTerminationUnconfirmed def
               , cdefDef            = cdefn
               , cdefRewriteRules   = if allowReduce then rewr else []
               }

-- Faster case trees ------------------------------------------------------

data FastCase c = FBranches
  { fprojPatterns   :: Bool
    -- ^ We are constructing a record here (copatterns).
    --   'conBranches' lists projections.
  , fconBranches    :: Map NameId c
    -- ^ Map from constructor (or projection) names to their arity
    --   and the case subtree.  (Projections have arity 0.)
  , fsucBranch      :: Maybe c
  , flitBranches    :: Map Literal c
    -- ^ Map from literal to case subtree.
  , fcatchallBranch :: Maybe c
    -- ^ (Possibly additional) catch-all clause.
  , ffallThrough    :: Bool
    -- ^ (if True) In case of non-canonical argument use catchallBranch.
  }

--UNUSED Liang-Ting Chen 2019-07-16
--noBranches :: FastCase a
--noBranches = FBranches{ fprojPatterns   = False
--                      , fconBranches    = Map.empty
--                      , fsucBranch      = Nothing
--                      , flitBranches    = Map.empty
--                      , fcatchallBranch = Nothing
--                      , ffallThrough    = False }

-- | Case tree with bodies.

data FastCompiledClauses
  = FCase !Int (FastCase FastCompiledClauses)
    -- ^ @Case n bs@ stands for a match on the @n@-th argument
    -- (counting from zero) with @bs@ as the case branches.
    -- If the @n@-th argument is a projection, we have only 'conBranches'
    -- with arity 0.
  | FEta !Int [Arg QName] FastCompiledClauses (Maybe FastCompiledClauses)
    -- ^ Match on record constructor. Can still have a catch-all though. Just
    --   contains the fields, not the actual constructor.
  | FDone (CCDone Term)
    -- ^ See 'Done'.
    --   @FDone (CCDone _ mr xs b)@ stands for the body @b@ where the @xs@ contains hiding
    --   and name suggestions for the free variables. This is needed to build
    --   lambdas on the right hand side for partial applications which can
    --   still reduce.
    --   @mr@ indicates whether this leaf containts recursive mutually recursive calls.
  | FFail
    -- ^ Absurd case.

fastCompiledClauses :: BuiltinEnv -> CompiledClauses -> FastCompiledClauses
fastCompiledClauses bEnv cc =
  case cc of
    Fail{}            -> FFail
    Done_ done        -> FDone done
    Case (Arg _ n) Branches{ etaBranch = Just (c, cc), catchallBranch = ca } ->
      FEta n (conFields c) (fastCompiledClauses bEnv $ content cc) (fastCompiledClauses bEnv <$> ca)
    Case (Arg _ n) bs -> FCase n (fastCase bEnv bs)

fastCase :: BuiltinEnv -> Case CompiledClauses -> FastCase FastCompiledClauses
fastCase env (Branches proj con _ lit wild fT _) =
  FBranches
    { fprojPatterns   = proj
    , fconBranches    = Map.mapKeysMonotonic nameId $ fmap (fastCompiledClauses env . content) (stripSuc con)
    , fsucBranch      = fmap (fastCompiledClauses env . content) $ flip Map.lookup con . conName =<< bSuc env
    , flitBranches    = fmap (fastCompiledClauses env) lit
    , ffallThrough    = Just True == fT
    , fcatchallBranch = fmap (fastCompiledClauses env) wild }
  where
    stripSuc | Just c <- bSuc env = Map.delete (conName c)
             | otherwise          = id


{-# INLINE lookupCon #-}
lookupCon :: QName -> FastCase c -> Maybe c
lookupCon c (FBranches _ cons _ _ _ _) = Map.lookup (nameId c) cons

-- QName memo -------------------------------------------------------------

{-# NOINLINE memoQName #-}
memoQName :: (QName -> a) -> (QName -> a)
memoQName f = unsafeDupablePerformIO $ do
  tbl <- newIORef Map.empty
  return (unsafeDupablePerformIO . f' tbl)
  where
    f' tbl x = do
      let i = nameId x
      m <- readIORef tbl
      case Map.lookup i m of
        Just y  -> return y
        Nothing -> do
          let y = f x
          writeIORef tbl $! Map.insert i y m
          return y

-- * Fast reduction

data Normalisation = WHNF | NF
  deriving (Eq)

-- | The entry point to the reduction machine.
fastReduce :: Term -> ReduceM (Blocked Term)
fastReduce = fastReduce' WHNF

fastNormalise :: Term -> ReduceM Term
fastNormalise v = ignoreBlocking <$> fastReduce' NF v

fastReduce' :: Normalisation -> Term -> ReduceM (Blocked Term)
fastReduce' norm v = do
  tcState <- getTCState
  let name (Con c _ _) = c
      name _         = __IMPOSSIBLE__

      -- Gather builtins using 'BuiltinAccess' rather than with the default
      -- 'HasBuiltins ReduceM' instance. This increases laziness, allowing us to
      -- avoid costly builtin lookups unless needed.
      builtinName   = fmap name . runBuiltinAccess tcState . getBuiltin'
      primitiveName = fmap primFunName . runBuiltinAccess tcState . getPrimitive'

      zero  = builtinName builtinZero
      suc   = builtinName builtinSuc
      true  = builtinName builtinTrue
      false = builtinName builtinFalse
      refl  = builtinName builtinRefl

      force = primitiveName PrimForce
      erase = primitiveName PrimErase

      bEnv = BuiltinEnv { bZero = zero, bSuc = suc, bTrue = true, bFalse = false, bRefl = refl,
                          bPrimForce = force, bPrimErase = erase }
  rwr    <- rewritingOption
  rwrLoc <- localRewritingOption

  constInfo <- case rwr || rwrLoc of -- András 2026-04-06: TODO more fine-grained choice
    True -> memoQName <$!> unKleisli \f -> do
      info <- getConstInfo f
      copatterns <- defCopatternLHS f info
      rewr <- getAllRewriteRulesForDefHead f
      compactDef bEnv info copatterns rewr
    False -> memoQName <$!> unKleisli \f -> do
      info <- getConstInfo f
      let copatterns = defCopatternLHS' info
      compactDef bEnv info copatterns []

  localRewr <- case rwrLoc of
    True  -> memoUnsafeInt <$!> unKleisli getAllRewriteRulesForVarHead
    False -> pure (\_ -> [])

  ReduceM \redEnv ->
    reduceTm redEnv bEnv constInfo localRewr norm v


-- * Closures

-- | The abstract machine represents terms as closures containing a 'Term', an environment, and a
--   spine of eliminations. Note that the environment doesn't necessarily bind all variables in the
--   term. The variables in the context in which the abstract machine is started are free in
--   closures. The 'IsValue' argument tracks whether the closure is in weak-head normal form.
data Closure s
  = Closure IsValue Term (Env s) (Spine s)
  -- ^ The environment applies to the 'Term' argument. The spine contains closures
  --   with their own environments.
  | BlackHole

-- | A thunk can be a 'BlackHole' while a plain 'Closure' can't. This is not enforced in types. We
--   could distinguish these by making 'Closure' an indexed GADT, but I don't think it's worth it.
type Thunk s = Closure s

-- | Used to track if a closure is @Unevaluated@ or a @Value@ (in weak-head normal form), and if so
--   why it cannot reduce further.
data IsValue = Value Blocked_ | Unevaled

#if __GLASGOW_HASKELL__ < 906
data SElim s
  = SApply !ArgInfo !(Pointer s)
  | SProj !ProjOrigin !QName
  | SIApply !(Pointer s)
            !(Pointer s)
            !(Pointer s)
#else
data SElim s
  = SApply !ArgInfo {-# UNPACK #-} !(Pointer s)
  | SProj !ProjOrigin !QName
  | SIApply {-# UNPACK #-} !(Pointer s)
            {-# UNPACK #-} !(Pointer s)
            {-# UNPACK #-} !(Pointer s)
#endif

sElimToElim :: SElim s -> Elim' (Pointer s)
sElimToElim = \case
  SApply i t -> Apply (Arg i t)
  SProj o x -> Proj o x
  SIApply l r t -> IApply l r t

-- | The spine is a list of eliminations. Application eliminations contain pointers.
type Spine s = [SElim s]

isValue :: Closure s -> IsValue
isValue (Closure isV _ _ _) = isV
isValue _ = __IMPOSSIBLE__

sAllApplyElims :: Spine s -> Maybe# [Pointer s]
sAllApplyElims = \case
  []              -> Just# []
  SApply _ p : es -> case sAllApplyElims es of
    Nothing# -> Nothing#
    Just# ps -> Just# (p:ps)
  SIApply _ _ p : es -> case sAllApplyElims es of
    Nothing# -> Nothing#
    Just# ps -> Just# (p:ps)
  _ -> Nothing#

setIsValue :: IsValue -> Closure s -> Closure s
setIsValue isV (Closure _ t env spine) = Closure isV t env spine
setIsValue isV _ = __IMPOSSIBLE__

-- | Apply a closure to a spine of eliminations. Note that this does not preserve the 'IsValue'
--   field.
clApply :: Closure s -> Spine s -> Closure s
clApply c [] = c
clApply (Closure _ t env es) es' = Closure Unevaled t env (es ++! es')
clApply _ _ = __IMPOSSIBLE__

-- | Apply a closure to a spine, preserving the 'IsValue' field. Use with care, since usually
--   eliminations do not preserve the value status.
clApply_ :: Closure s -> Spine s -> Closure s
clApply_ c [] = c
clApply_ (Closure b t env es) es' = Closure b t env (es ++! es')
clApply_ _ _ = __IMPOSSIBLE__

-- * Pointers and thunks

-- | Spines and environments contain pointers to closures to enable call-by-need evaluation.
data Pointer s = Pure (Closure s)
                 -- ^ Not a pointer. Used for closures that do not need to be shared to avoid
                 --   unnecessary updates.
               | Pointer {-# UNPACK #-} !(STPointer s)
                 -- ^ An actual pointer is an 'STRef' to a 'Thunk'. The thunk is set to 'BlackHole'
                 --   during the evaluation of its contents to make debugging loops easier.

type STPointer s = STRef s (Thunk s)

thunk :: Closure s -> Thunk s
thunk = id

derefPointer :: Pointer s -> ST s (Thunk s)
derefPointer (Pure cl)     = return $ thunk cl
derefPointer (Pointer ptr) = readSTRef ptr

-- | In most cases pointers that we dereference do not contain black holes.
derefPointer_ :: Pointer s -> ST s (Closure s)
derefPointer_ ptr =
  derefPointer ptr <&> \case
    BlackHole -> __IMPOSSIBLE__
    cl        -> cl

-- | Only use for debug printing!
unsafeDerefPointer :: Pointer s -> Thunk s
unsafeDerefPointer (Pure x)    = thunk x
unsafeDerefPointer (Pointer p) = unsafeDupablePerformIO (unsafeSTToIO (readSTRef p))

readPointer :: STPointer s -> ST s (Thunk s)
readPointer = readSTRef

storePointer :: STPointer s -> Closure s -> ST s ()
storePointer ptr !cl = writeSTRef ptr (thunk cl)
    -- Note the strict match. To prevent leaking memory in case of unnecessary updates.

blackHole :: STPointer s -> ST s ()
blackHole ptr = writeSTRef ptr BlackHole

-- | Create a thunk. If the closure is a naked variable we can reuse the pointer from the
--   environment to avoid creating long pointer chains.
createThunk :: Closure s -> ST s (Pointer s)
createThunk cl@(Closure _ (Var x []) env []) =
  lookupEnv x env (\p -> return p)
                  (\_ -> Pointer <$!> newSTRef (thunk cl))
createThunk cl = Pointer <$!> newSTRef (thunk cl)

-- | Create a thunk that is not shared or updated.
pureThunk :: Closure s -> Pointer s
pureThunk = Pure

-- * Environments

-- | The environment of a closure binds pointers to deBruijn indicies.
newtype Env s = Env [Pointer s]

emptyEnv :: Env s
emptyEnv = Env []
--UNUSED Liang-Ting Chen 2019-07-16
--isEmptyEnv :: Env s -> Bool
--isEmptyEnv (Env xs) = null xs

envSize :: Env s -> Int
envSize (Env xs) = length xs

envToList :: Env s -> [Pointer s]
envToList (Env xs) = xs

extendEnv :: Pointer s -> Env s -> Env s
extendEnv p (Env xs) = Env (p : xs)

{-# INLINE lookupEnv #-}
lookupEnv :: Int -> Env s -> (Pointer s -> a) -> (() -> a) -> a
lookupEnv i (Env e) found notfound = go i e where
  go 0 (p:ps) = found p
  go i (p:ps) = go (i - 1) ps
  go _ _      = notfound ()

-- * The Agda Abstract Machine

-- The abstract machine state has two states 'Eval' and 'Match' that determine what the machine is
-- currently working on: evaluating a closure in the Eval state and matching a spine against a
-- case tree in the Match state. Both states contain a 'ControlStack' of continuations for what to
-- do next. The heap is maintained implicitly using 'STRef's, hence the @s@ parameter.

-- | Evaluate the given closure (the focus) to weak-head normal form. If the 'IsValue'
--   field of the closure is 'Value' we look at the control stack for what to do. Being
--   strict in the control stack is important! We can spend a lot of steps with
--   unevaluated closures (where we update, but don't look at the control stack). For
--   instance, long chains of 'suc' constructors.
data Eval s = Eval !(Closure s) !(ControlStack s)

-- | @Match f cc spine stack ctrl@ Match the arguments @spine@ against the case tree
--   @cc@. The match stack contains a (possibly empty) list of 'Catchall' frames and a
--   closure to return in case of a stuck match.
data Match s = Match QName FastCompiledClauses (Spine s) {-# UNPACK #-} !(MatchStack s) !(ControlStack s)

data CatchallFrames s
  = CAFNil
  | CAFCons {-# UNPACK #-} !(CatchallFrame s) !(CatchallFrames s)

-- | The control stack for matching. Contains a list of CatchallFrame's and the closure to return in
--   case of a stuck match.
data MatchStack s = !(CatchallFrames s) :> (Closure s)
infixr 2 :>, >:

(>:) :: CatchallFrame s -> MatchStack s -> MatchStack s
(>:) c (cs :> cl) = CAFCons c cs :> cl
-- Previously written as:
--   c >: cs :> cl = c : cs :> cl
--
-- However, some versions/tools fail to parse infix data constructors properly.
-- For example, stylish-haskell@0.9.2.1 fails with the following error:
--   Language.Haskell.Stylish.Parse.parseModule: could not parse
--   src/full/Agda/TypeChecking/Reduce/Fast.hs: ParseFailed (SrcLoc
--   "<unknown>.hs" 625 1) "Parse error in pattern: "
--
-- See https://ghc.haskell.org/trac/ghc/ticket/10018 which may be related.

data CatchallFrame s = Catchall FastCompiledClauses (Spine s)
                        -- ^ @Catchall cc spine@. Case trees are not fully expanded, that is,
                        --   inner matches can be partial and covered by a catch-all at a higher
                        --   level. This catch-all is represented on the match stack as a
                        --   @Catchall@. @cc@ is the case tree in the catch-all case and @spine@ is
                        --   the value of the pattern variables at the point of the catch-all.

-- An Elim' with a hole.
data ElimZipper a = ApplyCxt ArgInfo
                  | IApplyType a a | IApplyFst a a | IApplySnd a a
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

instance Zipper (ElimZipper (Pointer s)) where
  type Carrier (ElimZipper (Pointer s)) = SElim s
  type Element (ElimZipper (Pointer s)) = Pointer s

  firstHole (SApply i arg)  = Just (arg, ApplyCxt i)
  firstHole (SIApply a x y) = Just (a, IApplyType x y)
  firstHole SProj{}         = Nothing

  plugHole x (ApplyCxt i)     = SApply i x
  plugHole a (IApplyType x y) = SIApply a x y
  plugHole x (IApplyFst a y)  = SIApply a x y
  plugHole y (IApplySnd a x)  = SIApply a x y

  nextHole a (IApplyType x y) = Right (x, IApplyFst a y)
  nextHole x (IApplyFst a y)  = Right (y, IApplySnd a x)
  nextHole y (IApplySnd a x)  = Left (SIApply a x y)
  nextHole x c@ApplyCxt{}     = Left $! plugHole x c

-- | A spine with a single hole for a pointer.
type SpineContext s = ComposeZipper (ListZipper (SElim s))
                                    (ElimZipper (Pointer s))

-- | Control frames are continuations that act on value closures.
data ControlStack s
  = CaseK QName ArgInfo (FastCase FastCompiledClauses) (Spine s) (Spine s) {-# UNPACK #-} !(MatchStack s) !(ControlStack s)
      -- ^ @CaseK f i bs spine0 spine1 stack@. Pattern match on the focus (with
      --   arg info @i@) using the @bs@ case tree. @f@ is the name of the function
      --   doing the matching, and @spine0@ and @spine1@ are the values bound to
      --   the pattern variables to the left and right (respectively) of the
      --   focus. The match stack contains catch-all cases we need to consider if
      --   this match fails.
  | ArgK (Closure s) (SpineContext s) !(ControlStack s)
      -- ^ @ArgK cl cxt@. Used when computing full normal forms. The closure is
      --   the head and the context is the spine with the current focus removed.
  | NormaliseK !(ControlStack s)
      -- ^ Indicates that the focus should be evaluated to full normal form.
  | ForceK QName (Spine s) (Spine s) !(ControlStack s)
      -- ^ @ForceK f spine0 spine1@. Evaluating @primForce@ of the focus. @f@ is
      --   the name of @primForce@ and is used to build the result if evaluation
      --   gets stuck. @spine0@ are the level and type arguments and @spine1@
      --   contains (if not empty) the continuation and any additional
      --   eliminations.
  | EraseK QName (Spine s) (Spine s) (Spine s) (Spine s) !(ControlStack s)
      -- ^ @EraseK f spine0 spine1 spine2 spine3@. Evaluating @primErase@. The
      --   first contains the level and type arguments. @spine1@ and @spine2@
      --   contain at most one argument between them. If in @spine1@ it's the
      --   value closure of the first argument to be compared and if in @spine2@
      --   it's the unevaluated closure of the second argument.
      --   @spine3@ contains the proof of equality we are erasing. It is passed
      --   around but never actually inspected.
  | NatSucK Integer !(ControlStack s)
      -- ^ @NatSucK n@. Add @n@ to the focus. If the focus computes to a natural
      --   number literal this returns a new literal, otherwise it constructs @n@
      --   calls to @suc@.
  | PrimOpK QName ([Literal] -> Term) [Literal] [Pointer s] (Maybe FastCompiledClauses) !(ControlStack s)
      -- ^ @PrimOpK f op lits es cc@. Evaluate the primitive function @f@ using
      --   the Haskell function @op@. @op@ gets a list of literal values in
      --   reverse order for the arguments of @f@ and computes the result as a
      --   term. The already computed arguments (in reverse order) are @lits@ and
      --   @es@ are the arguments that should be computed after the current focus.
      --   In case of built-in functions with corresponding Agda implementations,
      --   @cc@ contains the case tree.
  | UpdateThunk [STPointer s] !(ControlStack s)
      -- ^ Update the pointers with the value of the current focus.
  | UpdateCaseThunk (STPointer s) (Closure s) !(ControlStack s)
      -- ^ Update a case scrutinee, retaining its original closure in case
      --   matching gets stuck.
  | ApplyK (Spine s) !(ControlStack s)
      -- ^ @ApplyK spine@. Apply the current focus to the eliminations in @spine@.
      --   This is used when a thunk needs to be updated with a partial
      --   application of a function.
  | EmptyK
      -- ^ Finished execution.

-- * Compilation and decoding

-- | The initial abstract machine state. Wrap the term to be evaluated in an empty closure. Note
--   that free variables of the term are treated as constants by the abstract machine. If computing
--   full normal form we start off the control stack with a 'NormaliseK' continuation.
compile :: Normalisation -> Term -> Eval s
compile nf t =
  let !k = if nf == NF then NormaliseK EmptyK else EmptyK in
  Eval (Closure Unevaled t emptyEnv []) k

decodePointer :: Pointer s -> ST s Term
decodePointer p = decodeClosure_ =<< derefPointer_ p

-- | Note: it's important to be lazy in the spine and environment when decoding. Hence the
--   'unsafeInterleaveST' here and in 'decodeEnv', and the special version of 'parallelS' in
--   'decodeClosure'.
decodeSpine :: Spine s -> ST s Elims
decodeSpine spine = unsafeInterleaveST $ go spine where
  go [] = pure []
  go (e:es) = case e of
    SApply i t -> do
      t <- decodePointer t
      (Apply (Arg i t):) <$!> go es
    SProj o x -> (Proj o x:) <$!> go es
    SIApply l r t -> do
      l <- decodePointer l
      r <- decodePointer r
      t <- decodePointer t
      (IApply l r t:) <$!> go es

decodeEnv :: Env s -> ST s [Term]
decodeEnv env = unsafeInterleaveST $ traverse decodePointer (envToList env)

decodeClosure_ :: Closure s -> ST s Term
decodeClosure_ = ignoreBlocking <.> decodeClosure

-- | Turning an abstract machine closure back into a term. This happens in three cases:
--    * when reduction is finished and we return the weak-head normal term to the outside world.
--    * when the abstract machine encounters something it cannot handle and falls back to the slow
--      reduction engine
--    * when there are rewrite rules to apply
decodeClosure :: Closure s -> ST s (Blocked Term)
decodeClosure (Closure isV t env spine) = do
    vs <- decodeEnv env
    es <- decodeSpine spine
    return $ applyE (applySubst (parS vs) t) es <$ b
  where
    parS = foldr' (:#) IdS  -- parallelS is too strict
    b    = case isV of
             Value b  -> b
             Unevaled -> notBlocked ()  -- only when falling back to slow reduce in which case the
                                        -- blocking tag is immediately discarded
decodeClosure _ = __IMPOSSIBLE__

-- | Turn a list of internal syntax eliminations into a spine. This builds closures and allocates
--   thunks for all the 'Apply' elims. We append the result onto the @Spine s@ argument.
elimsToSpine :: Env s -> Elims -> Spine s -> ST s (Spine s)
elimsToSpine env es sp0 = goETS es env sp0 where
  -- We don't preserve free variables of closures (in the sense of their
  -- decoding), since we freely add things to the spines.
  unknownFVs i
    | getFreeVariables i == unknownFreeVariables = i
    | otherwise = setFreeVariables unknownFreeVariables i

  -- Going straight for a value for literals is mostly to make debug traces
  -- less verbose and doesn't really buy anything performance-wise.
  closure _ _ t@Lit{} = let !v = Value $! notBlocked () in Closure v t emptyEnv []
  closure env fv t    = let !env' = trimEnvironment fv env in Closure Unevaled t env' []

  goETS (e:es) env sp0 = case e of
    (Apply (Arg i t)) -> do
      !t <- createThunk (closure env (getFreeVariables i) t)
      let !i' = unknownFVs i
      (SApply i' t:) <$!> goETS es env sp0
    (Proj o f)     -> (SProj o f:) <$!> goETS es env sp0
    (IApply a x y) -> do
      let mkThunk = createThunk . closure env UnknownFVs
      !e <- SIApply <$!> mkThunk a <*!> mkThunk x <*!> mkThunk y
      (e:) <$!> goETS es env sp0
  goETS [] _ sp0 = pure sp0


-- | Trim unused entries from an environment. Currently only trims closed terms for performance
--   reasons.
trimEnvironment :: FreeVariables -> Env s -> Env s
trimEnvironment UnknownFVs env = env
trimEnvironment (KnownFVs fvs) env
  | null fvs = emptyEnv
    -- Environment trimming is too expensive (costs 50% on some benchmarks), and while it does make
    -- some cases run in constant instead of linear space you need quite contrived examples to
    -- notice the effect.
  | otherwise       = env -- Env $ trim 0 $ envToList env
  -- where
  --   -- Important: strict enough that the trimming actually happens
  --   trim _ [] = []
  --   trim i (p : ps)
  --     | VarSet.member i fvs = (p :)             $! trim (i + 1) ps
  --     | otherwise           = (unusedPointer :) $! trim (i + 1) ps

-- | Build an environment for a body with some given free variables from a spine of arguments.
--   Returns a triple containing
--    * the left-over variable names (in case of partial application)
--    * the environment
--    * the remaining spine (in case of over-application)
buildEnv :: [Arg String] -> Spine s -> ([Arg String], Env s, Spine s)
buildEnv xs spine = go xs spine emptyEnv
  where
    go [] !sp !env = ([], env, sp)
    go xs0@(x : xs) sp env = case sp of
      []                  -> (xs0, env, sp)
      SApply _ c     : sp -> go xs sp (c `extendEnv` env)
      SIApply x y r  : sp -> go xs sp (r `extendEnv` env)
      _                   -> __IMPOSSIBLE__

unusedPointerString :: Text
unusedPointerString = T.pack (show (withCurrentCallStack Impossible))

unusedPointer :: Pointer s
unusedPointer = Pure (Closure (Value $ notBlocked ())
                     (Lit (LitString unusedPointerString)) emptyEnv [])

-- * Running the abstract machine

-- | Evaluating a term in the abstract machine. It gets the type checking state and environment in
--   the 'ReduceEnv' argument, some precomputed built-in mappings in 'BuiltinEnv', the memoised
--   'getConstInfo' function, a memoised function to lookup local rewrite rules, and a term to
--   reduce. The result is the weak-head normal form of the term with an attached blocking tag.
reduceTm ::
     ReduceEnv -> BuiltinEnv -> (QName -> CompactDef) -> (Nat -> RewriteRules)
  -> Normalisation -> Term -> Blocked Term
reduceTm rEnv bEnv !constInfo !localRewr normalisation = compileAndRun . traceDoc "-- fast reduce --"
  where
    -- Helpers to get information from the ReduceEnv.
    localMetas     = redSt rEnv ^. stSolvedMetaStore
    remoteMetas    = redSt rEnv ^. stImportedMetaStore
    -- Are we currently instance searching. In that case we don't fail hard on missing clauses. This
    -- is a (very unsatisfactory) work-around for #3870.
    speculative    = redSt rEnv ^. stConsideringInstance
    getMetaInst m  = case MapS.lookup m localMetas of
                       Just mv -> Just (mvInstantiation mv)
                       Nothing -> InstV . rmvInstantiation <$>
                                    HMap.lookup m remoteMetas
    partialDefs    = runReduce getPartialDefs
    rewriteRules f = cdefRewriteRules (constInfo f)
    callByNeed     = (redEnv rEnv ^. eCallByNeed) && not (optCallByName $ redSt rEnv ^. stPragmaOptions)
    iview          = runReduce intervalView'

    runReduce :: ReduceM a -> a
    runReduce m = unReduceM m rEnv

#ifdef DEBUG
    -- Debug output. Taking care that we only look at the verbosity level once.
    hasVerb tag lvl = unReduceM (hasVerbosity tag lvl) rEnv
    doDebug = hasVerb "tc.reduce.fast" 110
    traceDoc :: Doc -> a -> a
    traceDoc
      | doDebug   = trace . show
      | otherwise = const id

    -- Run the machine in a given state. Prints the state if the right verbosity level is active.
    runEval :: Eval s -> ST s (Blocked Term)
    runEval = if doDebug then \s -> trace (prettyShow s) (runEval' s)
                         else runEval'

    -- Run the machine in a given state. Prints the state if the right verbosity level is active.
    runMatch :: Match s -> ST s (Blocked Term)
    runMatch = if doDebug then \s -> trace (prettyShow s) (runMatch' s)
                          else runMatch'
#else
    {-# INLINE traceDoc #-}
    traceDoc :: Doc -> a -> a
    traceDoc _ a = a

    {-# INLINE runEval #-}
    -- Run the machine in a given state. Prints the state if the right verbosity level is active.
    runEval :: Eval s -> ST s (Blocked Term)
    runEval = runEval'

    {-# INLINE runMatch #-}
    -- Run the machine in a given state. Prints the state if the right verbosity level is active.
    runMatch :: Match s -> ST s (Blocked Term)
    runMatch = runMatch'
#endif


    -- Checking for built-in zero and suc
    BuiltinEnv{ bZero = zero, bSuc = suc, bRefl = refl0 } = bEnv
    conNameId = nameId . conName
    isZero = case zero of
               Nothing -> const False
               Just z  -> (conNameId z ==) . conNameId
    isSuc  = case suc of
               Nothing -> const False
               Just s  -> (conNameId s ==) . conNameId

    -- If there's a non-standard equality (for instance doubly-indexed) we fall back to slow reduce
    -- for primErase and "unbind" refl.
    refl = refl0 >>= \ c -> if cconArity (cdefDef $ constInfo $ conName c) == 0
                            then Just c else Nothing

    -- The entry point of the machine.
    compileAndRun :: Term -> Blocked Term
    compileAndRun t = runST (runEval (compile normalisation t))


    -- The main function. This is where the stuff happens!
    runEval' :: Eval s -> ST s (Blocked Term)
    runEval' (Eval BlackHole _) = __IMPOSSIBLE__

    -- Base case: The focus is a value closure and the control stack is empty. Decode and return.
    runEval' (Eval cl@(Closure Value{} _ _ _) EmptyK) = decodeClosure cl

    -- Unevaluated closure: inspect the term and take the appropriate action. For instance,
    --  - Change to the 'Match' state if a definition
    --  - Look up in the environment if variable
    --  - Perform a beta step if lambda and application elimination in the spine
    --  - Perform a record beta step if record constructor and projection elimination in the spine
    runEval' s@(Eval cl@(Closure Unevaled t env spine) ctrl) = {-# SCC "runEval" #-}

      case t of

        -- Case: definition. Enter 'Match' state if defined function or shift to evaluating an
        -- argument and pushing the appropriate control frame for primitive functions. Fall back to
        -- slow reduce for unsupported definitions.
        Def f [] ->
          evalIApplyAM spine ctrl $
          case cdefDef (constInfo f) of
            CFun{ cfunCompiled = cc } -> runMatch (Match f cc spine (CAFNil :> cl) ctrl)
            CAxiom         -> rewriteEval done
            CTyCon         -> rewriteEval done
            CCon{}         -> runEval done   -- Only happens for builtinSharp (which is a Def when you bind it)
            CForce | (spine0, SApply _ v : spine1) <- splitAt' 4 spine ->
              evalPointerAM v [] (ForceK f spine0 spine1 ctrl)
            CForce -> runEval done -- partially applied
            CErase | (spine0, SApply _ v : spine1 : spine2) <- splitAt' 2 spine ->
              evalPointerAM v [] (EraseK f spine0 [] [spine1] spine2 ctrl)
            CErase -> runEval done -- partially applied
            CPrimOp n op cc | length spine == n,                      -- PrimOps can't be over-applied. They don't
                              Just# (v : vs) <- sAllApplyElims spine -> -- return functions or records.
              evalPointerAM v [] (PrimOpK f op [] vs cc ctrl)
            CPrimOp{} -> runEval done  -- partially applied
            COther    -> fallbackEval s

        -- Case: zero. Return value closure with literal 0.
        Con c i [] | isZero c ->
          runEval (evalTrueValue (Lit (LitNat 0)) emptyEnv spine ctrl)

        -- Case: suc. Suc is strict in its argument to make sure we return a literal whenever
        -- possible. Push a 'NatSucK' frame on the control stack and evaluate the argument.
        Con c i [] | isSuc c, SApply _ v : _ <- spine ->
          evalPointerAM v [] (sucCtrl ctrl)

        -- Case: constructor. Perform beta reduction if projected from, otherwise return a value.
        Con c i []
          -- Constructors of types in Prop are not represented as
          -- CCon, so this match might fail!
          | CCon{cconSrcCon = c', cconArity = ar} <- cdefDef (constInfo (conName c)) ->
            evalIApplyAM spine ctrl $ do
              let dontProject = rewriteEval (evalTrueValue (Con c' i []) env spine ctrl)

              let doProj p (f:fs) (a:sp) restOfElims
                    | unArg f == p = case a of
                                     -- Andreas #2170: fit argToDontCare here?!
                        SApply _ arg -> evalPointerAM arg restOfElims ctrl
                        _            -> __IMPOSSIBLE__
                    | otherwise = doProj p fs sp restOfElims
                  doProj _ _ _ _ = __IMPOSSIBLE__

              let shouldProj sp 0 = case sp of
                    SProj _ p : rest -> doProj p (conFields c) spine rest
                    _                -> dontProject
                  shouldProj (_ : sp) ar = shouldProj sp (ar - 1)
                  shouldProj []       ar = dontProject

              shouldProj spine ar

          | otherwise -> runEval done

        -- Case: variable. Look up the variable in the environment and evaluate the resulting
        -- pointer. If the variable is not in the environment it's a free variable and we adjust the
        -- deBruijn index appropriately.
        Var x []   ->
          evalIApplyAM spine ctrl $
          lookupEnv x env
            (\p -> evalPointerAM p spine ctrl)
            (\_ -> rewriteEval $ evalValue (notBlocked ()) (Var (x - envSize env) []) emptyEnv spine ctrl)

        -- Case: lambda. Perform the beta reduction if applied. Otherwise it's a value.
        Lam h b ->
          case spine of
            []            -> runEval done
            elim : spine' ->
               let getArg (SApply _ v)    = v
                   getArg (SIApply _ _ v) = v
                   getArg SProj{}         = __IMPOSSIBLE__ in
               case b of
                 Abs   _ b -> runEval (evalClosure b (getArg elim `extendEnv` env) spine' ctrl)
                 NoAbs _ b -> runEval (evalClosure b env spine' ctrl)

        -- Case: values. Literals and function types are already in weak-head normal form.
        -- We throw away the environment for literals mostly to make debug printing less verbose.
        -- And we know the spine is empty since literals cannot be applied or projected.
        Lit{} -> runEval (evalTrueValue t emptyEnv [] ctrl)
        Pi{}  -> runEval done
        DontCare{} -> runEval done

        -- Case: non-empty spine. If the focused term has a non-empty spine, we shift the
        -- eliminations onto the spine.
        Def f   es -> shiftElims (Def f   []) emptyEnv env es
        Con c i es -> shiftElims (Con c i []) emptyEnv env es
        Var x   es -> shiftElims (Var x   []) env      env es

        -- Case: metavariable. If it's instantiated evaluate the value. Meta instantiations are open
        -- terms with a specified list of free variables. buildEnv constructs the appropriate
        -- environment for the closure. Avoiding shifting spines for open metas
        -- save a bit of performance.
        MetaV m es -> evalIApplyAM spine ctrl $
          case getMetaInst m of
            Nothing ->
              runEval (Eval (mkValue (blocked m ()) cl) ctrl)
            Just (InstV i) -> do
              spine' <- elimsToSpine env es spine
              let (zs, env, !spine'') = buildEnv (instTel i) spine'
              runEval (evalClosure (lams zs (instBody i)) env spine'' ctrl)
            Just OpenMeta{}                     -> __IMPOSSIBLE__
            Just BlockedConst{}                 -> __IMPOSSIBLE__
            Just PostponedTypeCheckingProblem{} -> __IMPOSSIBLE__

        -- Case: unsupported. These terms are not handled by the abstract machine, so we fall back
        -- to slowReduceTerm for these.
        Level{}    -> fallbackEval s
        Sort{}     -> fallbackEval s
        Dummy{}    -> fallbackEval s

      where done = Eval (mkValue (notBlocked ()) cl) ctrl
            shiftElims t env0 env es = do
              spine' <- elimsToSpine env es spine
              runEval (evalClosure t env0 spine' ctrl)

    -- If the current focus is a value closure, we look at the control stack.

    -- Case NormaliseK: The focus is a weak-head value that should be fully normalised.
    runEval' s@(Eval cl@(Closure b t env spine) (NormaliseK ctrl)) =
      case t of
        Def _   [] -> normaliseArgsAM (Closure b t emptyEnv []) spine ctrl
        Con _ _ [] -> normaliseArgsAM (Closure b t emptyEnv []) spine ctrl
        Var _   [] -> normaliseArgsAM (Closure b t emptyEnv []) spine ctrl
        MetaV _ [] -> normaliseArgsAM (Closure b t emptyEnv []) spine ctrl

        Lit{} -> runEval done

        -- We might get these from fallbackEval
        Def f   es -> shiftElims (Def f   []) emptyEnv env es
        Con c i es -> shiftElims (Con c i []) emptyEnv env es
        Var x   es -> shiftElims (Var x   []) env      env es
        MetaV m es -> shiftElims (MetaV m []) emptyEnv env es

        _ -> fallbackEval s -- fallbackEval knows about NormaliseK

      where done = Eval (mkValue (notBlocked ()) cl) ctrl
            shiftElims t env0 env es = do
              spine' <- elimsToSpine env es spine
              runEval (Eval (Closure b t env0 spine') (NormaliseK ctrl))

    -- Case: ArgK: We successfully normalised an argument. Start on the next argument, or if there
    -- isn't one we're done.
    runEval' (Eval cl (ArgK cl0 cxt ctrl)) =
      case nextHole (pureThunk cl) cxt of
        Left spine      -> runEval (Eval (clApply_ cl0 spine) ctrl)
        Right (p, cxt') -> evalPointerAM p [] (NormaliseK (ArgK cl0 cxt' ctrl))

    -- Case: NatSucK m

    -- If literal add m to the literal,
    runEval' (Eval cl@(Closure Value{} (Lit (LitNat n)) _ _) (NatSucK m ctrl)) =
      runEval (evalTrueValue (Lit $! LitNat $! m + n) emptyEnv [] ctrl)

    -- otherwise apply 'suc' m times.
    runEval' (Eval cl (NatSucK m ctrl)) =
        runEval (Eval (mkValue (notBlocked ()) $ plus m cl) ctrl)
      where
        plus 0 cl = cl
        plus n cl =
          let !(Arg i arg) = defaultArg (pureThunk (plus (n - 1) cl)) in
          trueValue (Con (fromMaybe __IMPOSSIBLE__ suc) ConOSystem []) emptyEnv
                    $ SApply i arg : []

    -- Case: PrimOpK

    -- If literal apply the primitive function if no more arguments, otherwise
    -- store the literal in the continuation and evaluate the next argument.
    runEval' (Eval (Closure _ (Lit a) _ _) (PrimOpK f op vs es cc ctrl)) =
      case es of
        []      -> runEval (evalTrueValue (op (a : vs)) emptyEnv [] ctrl)
        e : es' -> evalPointerAM e [] (PrimOpK f op (a : vs) es' cc ctrl)

    -- If not a literal we use the case tree if there is one, otherwise we are stuck.
    runEval' (Eval cl@(Closure (Value blk) _ _ _) (PrimOpK f _ vs es mcc ctrl)) =
      case mcc of
        Nothing -> rewriteEval (Eval stuck ctrl)
        Just cc -> runMatch (Match f cc spine (CAFNil :> notstuck) ctrl)
      where
        p         = pureThunk cl
        lits      = map' (pureThunk . litClos) (reverse vs)
        spine     = map' (SApply defaultArgInfo) $! lits ++! (p : es)
        stuck     = Closure (Value blk) (Def f []) emptyEnv spine
        notstuck  = Closure Unevaled    (Def f []) emptyEnv spine
        litClos l = trueValue (Lit l) emptyEnv []

    -- Case: ForceK. Here we need to check if the argument is a canonical form (i.e. not a variable
    -- or stuck function call) and if so apply the function argument to the value. If it's not
    -- canonical we are stuck.
    runEval' (Eval arg@(Closure (Value blk) t _ _) (ForceK pf spine0 spine1 ctrl))
      | isCanonical t =
        case spine1 of
          SApply _ k : spine' ->
            evalPointerAM k (elim : spine') ctrl
          [] -> -- Partial application of primForce to canonical argument, return λ k → k arg.
            runEval (evalTrueValue (lam (defaultArg "k") $ Var 0 [Apply (Arg defaultArgInfo (Var 1 []))])
                                   (argPtr `extendEnv` emptyEnv) [] ctrl)
          _ -> __IMPOSSIBLE__
      | otherwise = rewriteEval (Eval stuck ctrl)
      where
        argPtr = pureThunk arg
        elim   = SApply defaultArgInfo argPtr
        spine' = spine0 ++! (elim : spine1)
        stuck  = Closure (Value blk) (Def pf []) emptyEnv spine'

        isCanonical = \case
          Lit{}      -> True
          Con{}      -> True
          Lam{}      -> True
          Pi{}       -> True
          Sort{}     -> True
          Level{}    -> True
          DontCare{} -> True
          Dummy{}    -> False
          MetaV{}    -> False
          Var{}      -> False
          Def q _  -- Type constructors (data/record) are considered canonical for 'primForce'.
            | CTyCon <- cdefDef (constInfo q) -> True
            | otherwise                       -> False

    -- Case: EraseK. We evaluate both arguments to values, then do a simple check for the easy
    -- cases and otherwise fall back to slow reduce.
    runEval' (Eval cl2@(Closure Value{} arg2 _ _) (EraseK f spine0 [SApply _ p1] _ spine3 ctrl)) =
      derefPointer_ p1 >>= \case
        BlackHole -> __IMPOSSIBLE__
        cl1@(Closure _ arg1 _ sp1) -> case (arg1, arg2) of
          (Lit l1, Lit l2) | l1 == l2, isJust refl ->
            runEval (evalTrueValue (Con (fromJust refl) ConOSystem []) emptyEnv [] ctrl)
          _ ->
            let !i = hide defaultArgInfo
                !spine = spine0 ++! map' (SApply i . pureThunk) [cl1, cl2] ++! spine3 in
            fallbackEval (evalClosure (Def f []) emptyEnv spine ctrl)
    runEval' (Eval cl1@(Closure Value{} _ _ _) (EraseK f spine0 [] [SApply _ p2] spine3 ctrl)) =
      let !i = hide defaultArgInfo
          !thcl1 = pureThunk cl1 in
      evalPointerAM p2 [] (EraseK f spine0 [SApply i thcl1] [] spine3 ctrl)
    runEval' (Eval _ (EraseK{})) =
      __IMPOSSIBLE__

    -- Case: UpdateThunk. Write the value to the pointers in the UpdateThunk frame.
    runEval' (Eval cl@(Closure Value{} _ _ _) (UpdateThunk ps ctrl)) =
      mapM_ (`storePointer` cl) ps >> runEval (Eval cl ctrl)

    -- A stuck match may have partially reduced shared arguments. Restore the
    -- original scrutinee instead of retaining those reductions. The current
    -- evaluation still receives the value and blocking information it found.
    runEval' (Eval cl@(Closure Value{} _ _ _) (UpdateCaseThunk p original ctrl)) = do
      let stored = case isValue cl of
            Value (NotBlocked StuckOn{} _) -> original
            _ -> cl
      storePointer p stored
      runEval (Eval cl ctrl)

    -- Case: ApplyK. Application after thunk update. Add the spine from the control frame to the
    -- closure.
    runEval' (Eval cl@(Closure Value{} _ _ _) (ApplyK spine ctrl)) =
      runEval (Eval (clApply cl spine) ctrl)

    -- Case: CaseK. Pattern matching against a value. If it's a stuck value the pattern match is
    -- stuck and we return the closure from the match stack (see stuckMatch). Otherwise we need to
    -- find a matching branch switch to the Match state. If there is no matching branch we look for
    -- a Catchall in the match stack, or fail if there isn't one (see failedMatch). If the current
    -- branches contain a catch-all case we need to push a Catchall on the match stack if picking
    -- one of the other branches.
    runEval' (Eval cl@(Closure (Value blk) t env spine) ctrl0@(CaseK f i bs spine0 spine1 stack ctrl)) =
      {-# SCC "runEval.CaseK" #-}
      case blk of
        Blocked{} | null [()|Con{} <- [t]] -> stuck -- we might as well check the blocking tag first
        _ -> case t of
          -- Case: suc constructor
          Con c ci [] | isSuc c -> matchSuc $ matchCatchall $ failedMatch f stack ctrl

          -- Case: constructor
          Con c ci [] -> matchCon c ci (length spine) $ matchCatchall $ failedMatch f stack ctrl

          -- Case: non-empty elims. We can get here from a fallback (which builds a value without
          -- shifting arguments onto spine)
          Con c ci es -> do
            spine' <- elimsToSpine env es spine
            runEval (evalValue blk (Con c ci []) emptyEnv spine' ctrl0)
          -- Case: natural number literals. Literal natural number patterns are translated to
          -- suc-matches, so there is no need to try matchLit.
          Lit (LitNat 0) -> matchLitZero  $ matchCatchall $ failedMatch f stack ctrl
          Lit (LitNat n) -> matchLitSuc n $ matchCatchall $ failedMatch f stack ctrl

          -- Case: literal
          Lit l -> matchLit l $ matchCatchall $ failedMatch f stack ctrl

          -- Case: hcomp
          Def q [] | isJust $ lookupCon q bs -> matchCon' q (length spine) $ matchCatchall $ failedMatch f stack ctrl
          Def q es | isJust $ lookupCon q bs -> do
            spine' <- elimsToSpine env es spine
            runEval (evalValue blk (Def q []) emptyEnv spine' ctrl0)

          -- Case: not constructor or literal. In this case we are stuck.
          _ -> stuck
      where
        -- If ffallThrough is set we take the catch-all (if any) rather than being stuck. I think
        -- this happens for partial functions with --cubical (@saizan: is this true?).
        stuck | ffallThrough bs = matchCatchall reallyStuck
              | otherwise       = reallyStuck

        reallyStuck = do
            -- Compute new reason for being stuck. See Agda.Syntax.Internal.stuckOn for the logic.
            blk' <- case blk of
                      Blocked{}      -> return blk
                      NotBlocked r _ -> decodeClosure_ cl <&> \ v -> NotBlocked (stuckOn (Apply $ Arg i v) r) ()
            stuckMatch blk' stack ctrl

        -- This the spine at this point in the matching. A catch-all match doesn't change the spine.
        catchallSpine = spine0 ++! (SApply i p : spine1)
          where p = pureThunk cl -- cl is already a value so no need to thunk it.

        -- Push catch-all frame on the match stack if there is a catch-all (and we're not taking it
        -- right now).
        catchallStack = case fcatchallBranch bs of
          Nothing -> stack
          Just cc -> Catchall cc catchallSpine >: stack

        -- The matchX functions below all take an extra argument which is what to do if there is no
        -- appropriate branch in the case tree. ifJust is maybe with a different argument order
        -- letting you chain a bunch if maybe matches in if-then-elseif fashion.
        (m `ifJust` f) z = maybe z f m

        -- Matching constructor: Switch to the Match state, inserting the constructor arguments in
        -- the spine between spine0 and spine1.
        matchCon c ci ar = matchCon' (conName c) ar
        matchCon' q ar = lookupCon q bs `ifJust` \ cc ->
          runMatch (Match f cc (spine0 ++! spine ++! spine1) catchallStack ctrl)

        -- Catch-all: Don't add a Catchall to the match stack since this _is_ the catch-all.
        matchCatchall = fcatchallBranch bs `ifJust` \ cc ->
          runMatch (Match f cc catchallSpine stack ctrl)

        -- Matching literal: Switch to the Match state. There are no arguments to add to the spine.
        matchLit l = Map.lookup l (flitBranches bs) `ifJust` \ cc ->
          runMatch (Match f cc (spine0 ++! spine1) catchallStack ctrl)

        -- Matching a 'suc' constructor: Insert the argument in the spine.
        matchSuc = fsucBranch bs `ifJust` \ cc ->
            runMatch (Match f cc (spine0 ++! spine ++! spine1) catchallStack ctrl)

        -- Matching a non-zero natural number literal: Subtract one from the literal and
        -- insert it in the spine for the Match state.
        matchLitSuc n = fsucBranch bs `ifJust` \ cc ->
            let !arg' = SApply defaultArgInfo arg in
            runMatch (Match f cc (spine0 ++! (arg' : spine1)) catchallStack ctrl)
          where n'  = n - 1
                arg = pureThunk $ trueValue (Lit $ LitNat n') emptyEnv []

        -- Matching a literal 0. Simply calls matchCon with the zero constructor.
        matchLitZero = matchCon (fromMaybe __IMPOSSIBLE__ zero) ConOSystem 0
                            -- If we have a nat literal we have builtin zero.


    -- Case: Match state. Here we look at the case tree and take the appropriate action:
    --   - FFail: stuck
    --   - FDone: evaluate body
    --   - FEta: eta expand argument
    --   - FCase on projection: pick corresponding branch and keep matching
    --   - FCase on argument: push CaseK frame on control stack and evaluate argument
    runMatch' :: Match s -> ST s (Blocked Term)
    runMatch' (Match f cc spine stack ctrl) = {-# SCC "runMatch" #-}
      case cc of
        -- Absurd match. You can get here for open terms.
        FFail -> stuckMatch (NotBlocked AbsurdMatch ()) stack ctrl

        -- Matching complete. Compute the environment for the body and switch to the Eval state.
        FDone (CCDone _ mr xs body) -> do
          let allowedReductions = redEnv rEnv ^. eAllowedReductions
          let undo = stuckMatch (NotBlocked ReallyNotBlocked ()) stack ctrl
          let abort =
                  couldBeRecursive mr
               && cdefUnconfirmed (constInfo f)
               && (UnconfirmedReductions `SmallSet.notMember` allowedReductions)
          if abort then undo else do
            let (!zs, !env, !spine') = buildEnv xs spine
            runEval (Eval (Closure Unevaled (lams zs body) env spine') ctrl)

        -- A record pattern match. This does not block evaluation (since that would violate eta
        -- equality), so in this case we replace the argument with its projections in the spine and
        -- keep matching.
        FEta n fs cc ca -> do

              -- Recurse down to the application, replace it by projections
              -- in the spine, rebuild the spine. If we don't have enough
              -- arguments, return Nothing#
          let go 0 (SApply _ e : spine1) = do Just# <$!> goFs fs e spine1
              go n (e : spine1) = go (n - 1) spine1 >>= \case
                Nothing# -> pure Nothing#
                Just# sp -> pure $! Just# $! e:sp
              go _ [] = pure Nothing#

              -- Replace e by its projections in the spine.
              goFs []     e spine1 = pure spine1
              goFs (f:fs) e spine1 = do
                let projClosure (Arg ai f) =
                       Closure Unevaled (Var 0 []) (extendEnv e emptyEnv) [SProj ProjSystem f]
                !t <- SApply defaultArgInfo <$!> createThunk (projClosure f)
                (t:) <$!> goFs fs e spine1

          go n spine >>= \case
            Nothing# ->
              -- Question: add lambda here? doesn't matter for equality, but might for
              -- rewriting or 'with'
              done Underapplied
            Just# spine' -> do
              let !stack' = caseMaybe ca stack \cc -> Catchall cc spine >: stack
              runMatch (Match f cc spine' stack' ctrl)

        -- Split on nth elimination in the spine. Can be either a regular split or a copattern
        -- split.
        FCase n bs ->
          case splitAt' n spine of
            -- If the nth elimination is not given, we're stuck.
            (_, []) -> done Underapplied
            -- Apply elim: push the current match on the control stack and evaluate the argument
            (spine0, SApply i e : spine1) ->
              evalPointerAM e [] $ CaseK f i bs spine0 spine1 stack ctrl
            -- Projection elim: in this case we must be in a copattern split and find the projection
            -- in the case tree and keep going. If it's not there it might be because it's not the
            -- original projection (issue #2265). If so look up the original projection instead.
            -- That _really_ should be there since copattern splits cannot be partial. Except of
            -- course, the user might still have written a partial function so we should check
            -- partialDefs before throwing an impossible (#3012).
            (spine0, SProj o p : spine1) ->
              case lookupCon p bs <|> ((`lookupCon` bs) =<< op) of
                Nothing
                  | f `elem` partialDefs -> stuckMatch (NotBlocked (MissingClauses f) ()) stack ctrl
                  | otherwise          -> __IMPOSSIBLE__
                Just cc -> runMatch (Match f cc (spine0 ++! spine1) stack ctrl)
              where CFun{ cfunProjection = op } = cdefDef (constInfo p)
            (_, SIApply{} : _) -> __IMPOSSIBLE__ -- Paths cannot be defined by pattern matching


      where done why = stuckMatch (NotBlocked why ()) stack ctrl

    -- 'evalPointerAM p spine ctrl'. Evaluate the closure pointed to by 'p' applied to 'spine' with
    -- the control stack 'ctrl'. If 'p' points to an unevaluated thunk, a 'BlackHole' is written to
    -- the pointer and an update frame is pushed to the control stack. In this case the
    -- application to the spine has to be deferred until after the update through an 'ApplyK' frame.
    evalPointerAM :: Pointer s -> Spine s -> ControlStack s -> ST s (Blocked Term)
    evalPointerAM (Pure cl)   spine ctrl = runEval (Eval (clApply cl spine) ctrl)
    evalPointerAM (Pointer p) spine ctrl = readPointer p >>= \ case
      BlackHole -> __IMPOSSIBLE__
      cl@(Closure Unevaled _ _ _) | callByNeed -> do
        blackHole p
        let !ctrl' = if not (null spine) then ApplyK spine ctrl else ctrl
        runEval (Eval cl (updateThunkCtrl p cl ctrl'))
      cl@(Closure _ _ _ _) -> runEval (Eval (clApply cl spine) ctrl)

    {-# INLINE evalIApplyAM #-}
    -- 'evalIApplyAM spine ctrl fallback' checks if any 'IApply x y r' has a canonical 'r' (i.e. 0 or 1),
    -- in that case continues evaluating 'x' or 'y' with the rest of 'spine' and same 'ctrl'.
    -- If no such 'IApply' is found we continue with 'fallback'.
    evalIApplyAM :: Spine s -> ControlStack s -> ST s (Blocked Term) -> ST s (Blocked Term)
    evalIApplyAM es ctrl fallback = go es
      where
        -- written as a worker/wrapper to possibly trigger some
        -- specialization wrt fallback
        go []                   = fallback
        go (SIApply x y r : es) = do
          br <- evalPointerAM r [] EmptyK
          case iview $ ignoreBlocking br of
            IZero -> evalPointerAM x es ctrl
            IOne  -> evalPointerAM y es ctrl
            _     -> (<* br) <$> go es
        go (e : es) = go es

    -- Normalise the spine and apply the closure to the result. The closure must be a value closure.
    normaliseArgsAM :: Closure s -> Spine s -> ControlStack s -> ST s (Blocked Term)
    normaliseArgsAM cl []    ctrl = runEval (Eval cl ctrl)  -- nothing to do
    normaliseArgsAM cl spine ctrl =
      case firstHole spine of -- v Only projections, nothing to do. Note clApply_ and not clApply (or we'd loop)
        Nothing       -> runEval (Eval (clApply_ cl spine) ctrl)
        Just (p, cxt) -> evalPointerAM p [] (NormaliseK (ArgK cl cxt ctrl))

    -- Fall back to slow reduction. This happens if we encounter a definition that's not supported
    -- by the machine (like a primitive function that does not work on literals), or a term that is
    -- not supported (Level and Sort at the moment). In this case we decode the current
    -- focus to a 'Term', call slow reduction and pack up the result in a value closure. If the top
    -- of the control stack is a 'NormaliseK' and the focus is a value closure (i.e. already in
    -- weak-head normal form) we call 'slowNormaliseArgs' and pop the 'NormaliseK' frame. Otherwise
    -- we use 'slowReduceTerm' to compute a weak-head normal form.
    fallbackEval :: Eval s -> ST s (Blocked Term)
    fallbackEval (Eval c ctrl) = do
        v <- decodeClosure_ c
        runEval (mkValue $ runReduce $ slow v)
      where mkValue b = evalValue (() <$ b) (ignoreBlocking b) emptyEnv [] ctrl'
            (slow, ctrl') = case ctrl of
              NormaliseK ctrl'
                | Value{} <- isValue c -> (notBlocked <.> slowNormaliseArgs, ctrl')
              _                        -> (slowReduceTerm, ctrl)

    -- Applying rewrite rules to the current focus. This needs to decode the current focus, call
    -- rewriting and pack the result back up in a closure. In case some rewrite rules actually fired
    -- the next state is an unevaluated closure, otherwise it's a value closure.
    rewriteEval :: Eval s -> ST s (Blocked Term)
    rewriteEval s@(Eval (Closure (Value blk) t env spine) ctrl)
      | null rewr = runEval s
      | otherwise = traceDoc ("R" <+> pretty s) $ do
        v0 <- decodeClosure_ (Closure Unevaled t env [])
        es <- decodeSpine spine
        case runReduce (rewrite blk (applyE v0) rewr es) of
          NoReduction b    -> runEval (evalValue (() <$ b) (ignoreBlocking b) emptyEnv [] ctrl)
          YesReduction _ v -> runEval (evalClosure v emptyEnv [] ctrl)
      where rewr = case t of
                     Def f []   -> rewriteRules f
                     Con c _ [] -> rewriteRules (conName c)
                     Var x _    -> localRewr x
                     _          -> __IMPOSSIBLE__
    rewriteEval _ = __IMPOSSIBLE__

    -- Add a NatSucK frame to the control stack. Pack consecutive suc's into a single frame.
    sucCtrl :: ControlStack s -> ControlStack s
    sucCtrl (NatSucK !n ctrl) = NatSucK (n + 1) ctrl
    sucCtrl             ctrl  = NatSucK 1 ctrl

    -- Add a UpdateThunk frame to the control stack. Pack consecutive updates into a single frame.
    -- Keep the original closure only for a case-tree scrutinee.
    updateThunkCtrl :: STPointer s -> Closure s -> ControlStack s -> ControlStack s
    updateThunkCtrl p cl ctrl@CaseK{} = UpdateCaseThunk p cl ctrl
    updateThunkCtrl p _ (UpdateThunk ps ctrl) = UpdateThunk (p : ps) ctrl
    updateThunkCtrl p _ ctrl = UpdateThunk [p] ctrl

    -- When matching is stuck we return the closure from the 'MatchStack' with the appropriate
    -- 'IsValue' set.
    stuckMatch :: Blocked_ -> MatchStack s -> ControlStack s -> ST s (Blocked Term)
    stuckMatch blk (_ :> cl) ctrl = rewriteEval (Eval (mkValue blk cl) ctrl)

    -- On a mismatch we find the next 'Catchall' on the control stack and
    -- continue matching from there. If there isn't one we get an incomplete
    -- matching error (or get stuck if the function is marked partial).
    failedMatch :: QName -> MatchStack s -> ControlStack s -> ST s (Blocked Term)
    failedMatch f (CAFCons (Catchall cc spine) stack :> cl) ctrl = runMatch (Match f cc spine (stack :> cl) ctrl)
    failedMatch f (CAFNil :> cl) ctrl
        -- Bad work-around for #3870: don't fail hard during instance search.
      | speculative          = rewriteEval (Eval (mkValue (NotBlocked (MissingClauses f) ()) cl) ctrl)
      | f `elem` partialDefs = rewriteEval (Eval (mkValue (NotBlocked (MissingClauses f) ()) cl) ctrl)
      | otherwise            = rewriteEval (Eval (mkValue (NotBlocked ReallyNotBlocked ()) cl) ctrl)  -- See #5396

    -- Some helper functions to build machine states and closures.
    evalClosure t env spine = Eval (Closure Unevaled t env spine)
    evalValue b t env spine = Eval (Closure (Value b) t env spine)
    evalTrueValue           = evalValue $ notBlocked ()
    trueValue t env spine   = Closure (Value $ notBlocked ()) t env spine
    mkValue b               = setIsValue (Value b)

    -- Building lambdas
    lams :: [Arg String] -> Term -> Term
    lams xs t = foldr' lam t xs

    lam :: Arg String -> Term -> Term
    lam x t = Lam (argInfo x) (Abs (unArg x) t)

-- Pretty printing --------------------------------------------------------

instance Pretty a => Pretty (FastCase a) where
  prettyPrec p (FBranches _cop cs suc ls m _) =
    mparens (p > 0) $ vcat (prettyMap_ cs ++! prettyMap_ ls ++! prSuc suc ++! prC m)
    where
      prC Nothing = []
      prC (Just x) = ["_ ->" <?> pretty x]

      prSuc Nothing  = []
      prSuc (Just x) = ["suc ->" <?> pretty x]

instance Pretty FastCompiledClauses where
  pretty (FDone done) = pretty done
  pretty FFail        = "fail"
  pretty (FEta n _ cc ca) =
    text ("eta " ++! show n ++! " of") <?>
      vcat ("{} ->" <?> pretty cc :
            [ "_ ->" <?> pretty cc | Just cc <- [ca] ])
  pretty (FCase n bs) | fprojPatterns bs =
    sep [ text $ "project " ++! show n
        , nest 2 $ pretty bs
        ]
  pretty (FCase n bs) =
    text ("case " ++! show n ++! " of") <?> pretty bs

instance Pretty (Pointer s) where
  prettyPrec p = prettyPrec p . unsafeDerefPointer

instance Pretty (Closure s) where
  prettyPrec _ (Closure Value{} (Lit (LitString unused)) _ _)
    | unused == unusedPointerString = "_"
  prettyPrec p (Closure isV t env spine) =
    mparens (p > 9) $ fsep [ text tag
                           , nest 2 $ prettyPrec 10 t
                           , nest 2 $ prettyList $ zipWith' envEntry [0..] (envToList env)
                           , nest 2 $ prettyList (map' sElimToElim spine) ]
      where envEntry i c = text ("@" ++! show i ++! " =") <+> pretty c
            tag = case isV of Value{} -> "V"; Unevaled -> "E"
  prettyPrec _ BlackHole         = "<BLACKHOLE>"

instance Pretty (Eval s) where
  prettyPrec p (Eval cl ctrl)  = prettyPrec p cl <?> pretty ctrl

instance Pretty (Match s) where
  prettyPrec p (Match f cc sp stack ctrl) =
    mparens (p > 9) $ sep [ "M" <+> pretty f
                          , nest 2 $ prettyList (map' sElimToElim sp)
                          , nest 2 $ prettyPrec 10 cc
                          , nest 2 $ pretty stack
                          , nest 2 $ pretty ctrl ]

instance Pretty (CatchallFrame s) where
  pretty Catchall{} = "Catchall"

instance Pretty (MatchStack s) where
  pretty (CAFNil :> _) = empty
  pretty (ca     :> _) = prettyList $ asList ca where
    asList CAFNil         = []
    asList (CAFCons c cs) = (c :) $! asList cs

instance Pretty (ControlStack s) where
  prettyPrec p (CaseK f _ _ _ _ mc ct)       = mparens (p > 9) (("CaseK" <+> pretty (qnameName f)) <?> pretty mc)
                                               <+> prettyPrec p ct

  prettyPrec p (ForceK _ spine0 spine1 ct)   = mparens (p > 9) (
                                               "ForceK" <?> prettyList (map' sElimToElim (spine0 ++! spine1)))
                                               <+> prettyPrec p ct
  prettyPrec p (EraseK _ sp0 sp1 sp2 sp3 ct) = mparens (p > 9) (sep
                                               [ "EraseK"
                                                , nest 2 $ prettyList $ map' sElimToElim sp0
                                                , nest 2 $ prettyList $ map' sElimToElim sp1
                                                , nest 2 $ prettyList $ map' sElimToElim sp2
                                                , nest 2 $ prettyList $ map' sElimToElim sp3 ])
                                               <+> prettyPrec p ct

  prettyPrec p (NatSucK n ct)            = text ("+" ++! show n)
                                           <+> prettyPrec p ct
  prettyPrec p (PrimOpK f _ vs cls _ ct) = mparens (p > 9) (sep [ "PrimOpK" <+> pretty f
                                                                , nest 2 $ prettyList vs
                                                                , nest 2 $ prettyList cls ])
                                          <+> prettyPrec p ct
  prettyPrec p (UpdateCaseThunk _ _ ct) = "UpdateCaseThunk" <+> prettyPrec p ct
  prettyPrec p (UpdateThunk ps ct)      = mparens (p > 9) ("UpdateThunk" <+> text (show (length ps)))
                                          <+> prettyPrec p ct
  prettyPrec p (ApplyK spine ct)        = mparens (p > 9) ("ApplyK" <?> prettyList (map' sElimToElim spine))
                                          <+> prettyPrec p ct
  prettyPrec p (NormaliseK ct)          = "NormaliseK"
                                          <+> prettyPrec p ct
  prettyPrec p (ArgK cl _ ct)           = mparens (p > 9) (sep [ "ArgK" <+> prettyPrec 10 cl ])
                                          <+> prettyPrec p ct
  prettyPrec p EmptyK                   = "EmptyK"
