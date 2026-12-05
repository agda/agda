{-# LANGUAGE CPP #-}
{-# LANGUAGE UnboxedTuples #-}
{-# LANGUAGE UnboxedSums #-}
{-# LANGUAGE MagicHash #-}
{-# OPTIONS_GHC -Wunused-imports #-}
-- {-# OPTIONS_GHC -Wunused-matches #-}

module Agda.Syntax.Internal
    ( module Agda.Syntax.Internal
    , module Agda.Syntax.Internal.Blockers
    , module Agda.Syntax.Internal.Elim
    , module Agda.Syntax.Internal.Univ
    , module Agda.Syntax.Abstract.Name
    , MetaId(..), ProblemId(..)
    ) where

import Prelude hiding (null)

import Control.Monad.Identity
import Control.DeepSeq
import GHC.Exts

import qualified Data.List as List
import Data.Maybe
import Data.Semigroup ( Sum(..) )
import System.IO.Unsafe (unsafePerformIO)

import GHC.Generics (Generic)

import Agda.Syntax.Position
import Agda.Syntax.Common
import Agda.Syntax.Literal
import Agda.Syntax.Abstract.Name
import Agda.Syntax.Internal.Blockers
import Agda.Syntax.Internal.Elim
import Agda.Syntax.Internal.Univ
import Agda.Syntax.Common.Pretty

import Agda.Utils.CallStack
    ( CallStack
    , HasCallStack
    , prettyCallSite
    , headCallSite
    , withCallerCallStack
    )

import Agda.Utils.Function
import Agda.Utils.Functor
import Agda.Utils.Lens
import Agda.Utils.List
import Agda.Utils.List1 (List1)
import Agda.Utils.Null
import Agda.Utils.Size
import Agda.Utils.ExpandCase
import qualified Agda.Utils.CompactRegion as Compact
import qualified Agda.Utils.MinimalArray.Lifted as AL

import Agda.Utils.Impossible

---------------------------------------------------------------------------
-- * Function type domain
---------------------------------------------------------------------------

-- | Whether we are checking a --smart-with rewrite rule for the first term
--   or rechecking it after a pattern match (this is currently only relevant
--   for error printing)
data SmartWithRewritePhase = RewIntroCheck | RewRecheck
  deriving (Show, Generic, Enum, Bounded)

-- | Local rewrite rules are either user-written or introduced by
--   'with'/'rewrite' under '--smart-with'
data LocalRewriteOrigin = LRewUserWritten | LRewSmartWith
  deriving (Show, Generic, Enum, Bounded)

lrewUserWritten :: LocalRewriteOrigin -> Bool
lrewUserWritten LRewUserWritten = True
lrewUserWritten LRewSmartWith{} = False

lrewSmartWith :: LocalRewriteOrigin -> Bool
lrewSmartWith LRewSmartWith{} = True
lrewSmartWith LRewUserWritten = False

data RewDom' t = RewDom
  { rewDomOrigin :: LocalRewriteOrigin
    -- ^ Whether the rewrite rule is user-written or comes from a
    --   'with'/'rewrite' under '--smart-with'
  , rewDomEq     :: LocalEquation' t
    -- ^ Elaborated "@rewrite" equation
  , rewDomRew    :: Maybe RewriteRule
    -- ^ "@rewrite" equation transformed into a directed rewrite rule.
    --
    -- @Nothing@ iff invalidated by a substitution. If we are checking
    -- against an "@rewrite" domain, this is fine, but if we are inside an
    -- "@rewrite" context, this is probably an internal error.
  } deriving (Show, Generic)

type RewDom = RewDom' Term

data DomInfo t = DomInfo {
    domInfoArgInfo  :: ArgInfo
  , domInfoName     :: (Maybe NamedName)
  -- ^ e.g. @x@ in @{x = y : A} -> B@.
  , domInfoIsFinite :: Bool
  -- ^ Is this a Π-type (False), or a partial type (True)?
  , domInfoTactic   :: (Maybe t)
  -- ^ "@tactic e".
  , domInfoRew      :: (Maybe (RewDom' t))
  -- ^ Elaborated "@rewrite" equation
  --
  -- Will only be present if domain annotated with "@rewrite" (@annRewrite@
  -- is @IsRewrite@) AND the type successfully elaborated into a rewrite rule.
  }

instance Show t => Show (DomInfo t) where
  show (DomInfo a b c d e) = show (a,b,c,d,e)

{-# INLINE domInfo #-}
domInfo :: Dom' t e -> ArgInfo
domInfo d = domInfoArgInfo (domDomInfo d)

{-# INLINE dInfo #-}
dInfo :: Lens' (Dom' t e) ArgInfo
dInfo = \f d ->
  f (domInfo d) <&> \x -> d {domDomInfo = (domDomInfo d){domInfoArgInfo = x}}

{-# INLINE domName #-}
domName :: Dom' t e -> Maybe NamedName
domName d = domInfoName (domDomInfo d)

{-# INLINE dName #-}
dName :: Lens' (Dom' t e) (Maybe NamedName)
dName = \f d ->
  f (domName d) <&> \x -> d {domDomInfo = (domDomInfo d){domInfoName = x}}

{-# INLINE domIsFinite #-}
domIsFinite :: Dom' t e -> Bool
domIsFinite d =
  domInfoIsFinite (domDomInfo d)

{-# INLINE dIsFinite #-}
dIsFinite :: Lens' (Dom' t e) Bool
dIsFinite = \f d ->
  f (domIsFinite d) <&> \x -> d {domDomInfo = (domDomInfo d){domInfoIsFinite = x}}

{-# INLINE domTactic #-}
domTactic :: Dom' t e -> Maybe t
domTactic d =
  domInfoTactic (domDomInfo d)

{-# INLINE dTactic #-}
dTactic :: Lens' (Dom' t e) (Maybe t)
dTactic = \f d ->
  f (domTactic d) <&> \x -> d {domDomInfo = (domDomInfo d){domInfoTactic = x}}

{-# INLINE rewDom #-}
rewDom :: Dom' t e -> Maybe (RewDom' t)
rewDom d =
  domInfoRew (domDomInfo d)

{-# INLINE dRew #-}
dRew :: Lens' (Dom' t e) (Maybe (RewDom' t))
dRew = \f d ->
  f (rewDom d) <&> \x -> d {domDomInfo = (domDomInfo d){domInfoRew = x}}

-- | Similar to 'Arg', but we need to distinguish
--   an irrelevance annotation in a function domain
--   (the domain itself is not irrelevant!)
--   from an irrelevant argument.
--
--   @Dom@ is used in 'Pi' of internal syntax, in 'Context' and 'Telescope'.
--   'Arg' is used for actual arguments ('Var', 'Con', 'Def' etc.)
--   and in 'Abstract' syntax and other situations.
--
--   [ cubical ] When @annFinite (argInfoAnnotation domInfo) = True@ for
--   the domain of a 'Pi' type, the elements should be compared by
--   tabulating the domain type.  Only supported in case the domain type
--   is primIsOne, to obtain the correct equality for partial elements.
--
data Dom' t e = Dom'
  { domDomInfo :: !(DomInfo t)
  , unDom      :: e
  } deriving (Show, Foldable, Traversable)

pattern Dom :: ArgInfo -> Maybe NamedName -> Bool -> Maybe t -> Maybe (RewDom' t) -> e -> Dom' t e
pattern Dom a b c d e f = Dom' (DomInfo a b c d e) f
{-# INLINE Dom #-}
{-# COMPLETE Dom #-}

instance Functor (Dom' t) where
  {-# INLINE fmap #-}
  fmap fn = \(Dom a b c d e f) -> Dom a b c d e $! fn f

type Dom = Dom' Term

{-# INLINE domEq #-}
domEq :: Dom' t e -> Maybe (LocalEquation' t)
domEq = fmap rewDomEq . rewDom

-- | Is this Dom annotated as a local rewrite rule and if so, has the rewrite
--   been invalidated due to a substitution?
invalidRew :: Dom' t e -> Bool
invalidRew d = case rewDom d of
  Just (RewDom {rewDomRew = Nothing}) -> True
  _                                   -> False


instance Decoration (Dom' t) where
  traverseF f (Dom ai x t b r a) = Dom ai x t b r <$> f a

instance HasRange a => HasRange (Dom' t a) where
  getRange = getRange . unDom

instance KillRange t => KillRange (RewDom' t) where
  killRange (RewDom o eq rew) = killRangeN (RewDom o) eq rew

instance (KillRange t, KillRange a) => KillRange (Dom' t a) where
  killRange (Dom info x t b r a) = killRangeN Dom info x t b r a

-- | Ignores 'Origin' and 'FreeVariables' and tactic.
instance Eq a => Eq (Dom' t a) where
  Dom (ArgInfo h1 m1 _ _ a1) s1 f1 _ _ x1 == Dom (ArgInfo h2 m2 _ _ a2) s2 f2 _ _ x2 =
    (h1, m1, a1, s1, f1, x1) == (h2, m2, a2, s2, f2, x2)

instance LensNamed (Dom' t e) where
  type NameOf (Dom' t e) = NamedName
  {-# INLINE lensNamed #-}
  lensNamed = \f dom ->
    f (domName dom) <&> \ nm -> dom { domDomInfo = (domDomInfo dom){domInfoName = nm }}

instance LensArgInfo (Dom' t e) where
  getArgInfo        = domInfo
  setArgInfo ai dom = dom { domDomInfo = (domDomInfo dom) {domInfoArgInfo = ai} }

instance LensLock (Dom' t e) where
  getLock = getLock . getArgInfo
  setLock = mapArgInfo . setLock

instance LensRewriteAnn (Dom' t e) where
  getRewriteAnn = getRewriteAnn . getArgInfo
  setRewriteAnn = mapArgInfo . setRewriteAnn

instance LensLocalEquation (Dom e) where
  getLocalEq = domEq

-- The other lenses are defined through LensArgInfo

instance LensHiding        (Dom' t e) where
instance LensModality      (Dom' t e) where
instance LensOrigin        (Dom' t e) where
instance LensFreeVariables (Dom' t e) where
instance LensAnnotation    (Dom' t e) where

-- Since we have LensModality, we get relevance and quantity by default

instance LensRelevance (Dom' t e) where
instance LensQuantity  (Dom' t e) where
instance LensCohesion  (Dom' t e) where
instance LensModalPolarity (Dom' t e) where

argFromDom :: Dom' t a -> Arg a
argFromDom d = let !i = domInfo d in Arg i (unDom d)

namedArgFromDom :: Dom' t a -> NamedArg a
namedArgFromDom d =
  let !i = domInfo d
      !s = domName d
  in Arg i $ Named s (unDom d)

-- The following functions are less general than they could be:
-- @Dom@ could be replaced by @Dom' t@.
-- However, this causes problems with instance resolution in several places.
-- often for class AddContext.

domFromArgRew :: Maybe RewDom -> Arg a -> Dom a
domFromArgRew rew (Arg i a) = Dom i Nothing False Nothing rew a

domFromArg :: Arg a -> Dom a
domFromArg = domFromArgRew Nothing

domFromNamedArg :: NamedArg a -> Dom a
domFromNamedArg (Arg i a) = Dom i (nameOf a) False Nothing Nothing (namedThing a)

defaultDom :: a -> Dom a
defaultDom = defaultArgDom defaultArgInfo

defaultArgDomRew :: ArgInfo -> Maybe RewDom -> a -> Dom a
defaultArgDomRew info rew x = domFromArgRew rew (Arg info x)

defaultArgDom :: ArgInfo -> a -> Dom a
defaultArgDom info = defaultArgDomRew info Nothing

defaultNamedArgDom :: ArgInfo -> String -> a -> Dom a
defaultNamedArgDom info (unranged -> !s) x =
  set lensNamed (Just $ WithOrigin Inserted s) (defaultArgDom info x)

-- | Type of argument lists.
--
type Args       = [Arg Term]
type NamedArgs  = [NamedArg Term]
type Args1      = List1 (Arg Term)
type NamedArgs1 = List1 (NamedArg Term)

-- | Store the names of the record fields in the constructor.
--   This allows reduction of projection redexes outside of TCM.
--   For instance, during substitution and application.
data ConHead = ConHead
  { conName       :: QName         -- ^ The name of the constructor.
  , conDataRecord :: DataOrRecord  -- ^ Data or record constructor?
  , conInductive  :: Induction     -- ^ Record constructors can be coinductive.
  , conIsHIT      :: IsHIT         -- ^ Is the datatype of this constructor a HIT?
  , conFields     :: [Arg QName]   -- ^ The name of the record fields.
      --   'Arg' is stored since the info in the constructor args
      --   might not be accurate because of subtyping (issue #2170).
  } deriving (Show, Generic)

instance Eq ConHead where
  (==) = (==) `on` conName

instance Ord ConHead where
  (<=) = (<=) `on` conName

instance Pretty ConHead where
  pretty = pretty . conName

instance HasRange ConHead where
  getRange = getRange . conName

instance SetRange ConHead where
  setRange r = mapConName (setRange r)

instance CopatternMatchingAllowed ConHead where
  copatternMatchingAllowed = copatternMatchingAllowed . conDataRecord

class LensConName a where
  getConName :: a -> QName
  setConName :: QName -> a -> a
  setConName = mapConName . const
  mapConName :: (QName -> QName) -> a -> a
  mapConName f a = setConName (f (getConName a)) a

instance LensConName ConHead where
  getConName = conName
  setConName c con = con { conName = c }


-- | Terms used for internal purposes
data DummyTermKind
  = DummyNamed      String
  -- ^ Generic dummy term, the 'String' generally describes where the
  -- term was generated (as well as giving a disambiguator).
  --
  -- Should not be used to convey actual information.

  | DummyBrave Term
  -- ^ Collects applications to a 'BraveTerm'.
  deriving Show

instance IsString DummyTermKind where
  fromString = DummyNamed

-- | The 'ArgInfo' for a lambda. Path binders have default argument info.
data LamInfo = PiLam ArgInfo | PathLam
  deriving (Eq, Ord, Show, Generic)

instance NFData LamInfo

instance KillRange LamInfo where
  killRange (PiLam ai) = PiLam (killRange ai)
  killRange PathLam    = PathLam

lamArgInfo :: LamInfo -> ArgInfo
lamArgInfo (PiLam ai) = ai
lamArgInfo PathLam    = defaultArgInfo

-- | Check the argument info before discarding it for a path binder.
pathLamInfo :: HasCallStack => ArgInfo -> LamInfo
pathLamInfo ai
  | isDefaultArgInfo ai = PathLam
  | otherwise           = __IMPOSSIBLE__

data LamBinder = LamBinder !LamInfo ArgName
  deriving (Show, Generic)

instance NFData LamBinder

instance KillRange LamBinder where
  killRange (LamBinder info name) = LamBinder (killRange info) name

instance Pretty LamBinder where
  pretty (LamBinder info name) = pretty (Arg (lamArgInfo info) name)

piLamBinder :: Arg ArgName -> LamBinder
piLamBinder (Arg ai name) = LamBinder (PiLam ai) name

-- * Terms

-- | Raw values.
--
--   @Def@ is used for both defined and undefined constants.
--   Assume there is a type declaration and a definition for
--     every constant, even if the definition is an empty
--     list of clauses.
--
data Term = Var' {-# UNPACK #-} !Int Elims -- ^ @x es@ neutral
          | Lam LamInfo (Abs Term)        -- ^ Terms are beta normal. Relevance is ignored
          | Lit Literal
          | Def QName Elims               -- ^ @f es@, possibly a delta/iota-redex
          | Con ConHead ConInfo Elims
          -- ^ @c es@ or @record { fs = es }@
          --   @es@ allows only Apply and IApply eliminations,
          --   and IApply only for data constructors.
          | Pi (Dom Type) (Abs Type)      -- ^ dependent or non-dependent function space
          | Sort Sort
          | Level Level
          | MetaV {-# UNPACK #-} !MetaId Elims
          | DontCare Term
            -- ^ Irrelevant stuff in relevant position, but created
            --   in an irrelevant context.  Basically, an internal
            --   version of the irrelevance axiom @.irrAx : .A -> A@.
          | Dummy DummyTermKind Elims
            -- ^ A (part of a) term or type which is only used for internal purposes.
            --
            -- The 'DummyTermKind' describes why this dummy was created;
            -- typically, it is a string describing the source location
            -- that created it, but dummy terms are also used when
            -- *leaving* the type checker (through reification) to
            -- convey out-of-band information.
            --
            -- The second field accumulates eliminations in case we
            -- apply a dummy term to more of them. Dummy terms should
            -- never be used in places where they can affect type
            -- checking, so syntactic checks are free to ignore the
            -- eliminators, which are only there to ease debugging when
            -- a dummy term incorrectly leaks into a relevant position.
  deriving Show

pattern FLam :: ArgInfo -> Abs Term -> Term
pattern FLam ai b = Lam (PiLam ai) b

pattern ILam :: Abs Term -> Term
pattern ILam b = Lam PathLam b

mkPathLam :: HasCallStack => ArgInfo -> Abs Term -> Term
mkPathLam ai b = pathLamInfo ai `seq` ILam b

-- Caching small variables
--------------------------------------------------------------------------------

{-# NOINLINE varTable #-}
varTable :: AL.Array Term
varTable = unsafePerformIO $ do
  !c <- Compact.new 4096
  let !tbl = AL.fromList [Var' i [] | i <- [0..(varTableSize - 1)]]
  Compact.add c tbl

pattern Var :: Int -> Elims -> Term
pattern Var i es <- Var' i es where
  Var i es = case es of
    [] -> case i < varTableSize of
      True -> AL.unsafeIndex varTable i
      _    -> Var' i es
    _  -> Var' i es
{-# INLINE Var #-}
{-# COMPLETE Var, Lam, Lit, Def, Con, Pi, Sort, Level, MetaV, DontCare, Dummy #-}
{-# COMPLETE Var, FLam, ILam, Lit, Def, Con, Pi, Sort, Level, MetaV, DontCare, Dummy #-}

{-# INLINE varTableSize #-}
varTableSize :: Int
varTableSize = 128

-- | An unapplied variable.
var :: Nat -> Term
var i | i >= 0 = case i < varTableSize of
          True -> AL.unsafeIndex varTable i
          _    -> Var' i []
      | otherwise = __IMPOSSIBLE__

--------------------------------------------------------------------------------

type ConInfo = ConOrigin

type Elim = Elim' Term
type Elims = [Elim]  -- ^ eliminations ordered left-to-right.

-- | Binder.
--
--   'Abs': The bound variable might appear in the body.
--   'NoAbs' is pseudo-binder, it does not introduce a fresh variable,
--      similar to the @const@ of Haskell.
--
data Abs a = Abs   { absName :: ArgName, unAbs :: a }
               -- ^ The body has (at least) one free variable.
               --   Danger: 'unAbs' doesn't shift variables properly
           | NoAbs { absName :: ArgName, unAbs :: a }
  deriving (Foldable, Traversable, Generic)

instance Functor Abs where
  fmap f = \case
    Abs x y   -> Abs x $! f y
    NoAbs x y -> NoAbs x $! f y

instance Decoration Abs where
  traverseF f (Abs   x a) = Abs   x <$> f a
  traverseF f (NoAbs x a) = NoAbs x <$> f a

-- | Types are terms with a sort annotation.
--
data Type'' t a = El { _getSort :: Sort' t, unEl :: a }
  deriving (Show, Functor, Foldable, Traversable)

type Type' a = Type'' Term a

type Type = Type' Term

instance Decoration (Type'' t) where
  traverseF f (El s a) = El s <$> f a

class LensSort a where
  lensSort ::  Lens' a Sort
  getSort  :: a -> Sort
  getSort a = a ^. lensSort

instance LensSort Sort where
  lensSort f s = f s <&> \ s' -> s'

instance LensSort (Type' a) where
  lensSort f (El s a) = f s <&> \ s' -> El s' a

-- General instance leads to overlapping instances.
-- instance (Decoration f, LensSort a) => LensSort (f a) where
instance LensSort a => LensSort (Dom a) where
  lensSort = traverseF . lensSort

instance LensSort a => LensSort (Arg a) where
  lensSort = traverseF . lensSort


-- | Sequence of types. An argument of the first type is bound in later types
--   and so on.
data Tele a = EmptyTel
            | ExtendTel a !(Abs (Tele a))  -- ^ 'Abs' is never 'NoAbs'.
  deriving (Show, Functor, Foldable, Traversable, Generic)

instance ExpandCase (Tele a) where type Result (Tele a) = Tele a

type Telescope = Tele (Dom Type)

data UnivSize
  = USmall  -- ^ @Prop/Set/SSet ℓ@.
  | ULarge  -- ^ @(Prop/Set/SSet)ωᵢ@.
  deriving stock (Eq, Show)

-- | Blocked dependency (i.e. free zero variable) check, used in 'PiSort'.
--
--   For efficiency, we track whether the codomain sort has actually changed.
--   If it hasn't, we can avoid duplicating work.
data BlockedDepCheck t
  = CodomainSortSame
  -- ^ The codomain sort has not changed, so we can just do the dependency
  --   check on the current codomain sort.
  | CodomainSortOld t
  -- ^ The codomain sort has changed, so we really need to do the dependency
  --   check on the original codomain sort.
  --
  --   E.g. see #5810: @∀ t → Set (ℓ t)@ has codomain sort @Set (lsuc (ℓ t))@
  --   but then after the substitution @ℓ ↦ λ _ → lzero@, the codomain sort
  --   becomes @Set (lsuc lzero)@, which is no longer dependent on @t@.
  --   To avoid a subject reduction problem, we have to remember that the
  --   codomain sort before the substitution was @Set (lsuc (ℓ t))@.
  --
  --   The old codomain sort lives in its original context. In an ideal world,
  --   we would store this context, but this does not appear very feasible
  --   (without a significant refactor).
  deriving (Show, Functor, Foldable, Traversable, Generic)

codomainSortOld :: t -> BlockedDepCheck t -> t
codomainSortOld s (CodomainSortOld s') = s'
codomainSortOld s CodomainSortSame     = s

-- | Sorts.
--
data Sort' t
  = Univ Univ (Level' t)
      -- ^ @Prop ℓ@, @Set ℓ@, @SSet ℓ@.
  | Inf Univ !Integer
      -- ^ @Propωᵢ@, @(S)Setωᵢ@.
  | SizeUniv
      -- ^ @SizeUniv@, a sort inhabited by type @Size@.
  | LockUniv
      -- ^ @LockUniv@, a sort for locks.
  | LevelUniv
      -- ^ @LevelUniv@, a sort inhabited by type @Level@.
      --   When --level-universe isn't on, this universe reduces to @Set 0@
  | IntervalUniv
      -- ^ @IntervalUniv@, a sort inhabited by the cubical interval.
  | PiSort' (BlockedDepCheck (Sort' t)) (Dom' t t) (Sort' t) (Abs (Sort' t))
      -- ^ Sort of the pi type @(x : A) → B@.
      --   The components are the blocked dependency problem @c@, the domain @A@
      --   (as a bare term), the sort @s1@ of @A@, and the sort @s2@ of @B@ in
      --   the context extended by @x : A@.
      --
      --   @s2@ is always @Abs@
      --
      --   @c@ stores the original codomain sort to ensure we make coherent
      --   choices w.r.t. whether pi types are level-dependent or not
      --   (see #5810)
      --
      --   The sort denoted by @'PiSort' c A s1 s2@ only depends on @c@, @s1@
      --   and @s2@. The domain @A@ is kept around so that we can rebuild the
      --   type @'El' s1 A@ needed to extend the context when we have to work
      --   under the binder of @s2@; see e.g. 'reduceB'' for sorts or
      --   'piSortEquals'.
  | FunSort (Sort' t) (Sort' t)
      -- ^ Sort of a (non-dependent) function type.
  | UnivSort (Sort' t)
      -- ^ Sort of another sort ("successor sort").
  | MetaS {-# UNPACK #-} !MetaId [Elim' t]
      -- ^ Sort metavariable.
  | DefS QName [Elim' t]
      -- ^ A postulated sort.
  | DummyS String
      -- ^ A (part of a) term or type which is only used for internal purposes.
      --   Replaces the abuse of @Prop@ for a dummy sort.
      --   The @String@ typically describes the location where we create this dummy,
      --   but can contain other information as well.
  deriving Show

mustBeAbs :: Impossible -> Abs t -> Abs t
mustBeAbs err (Abs x t) = Abs x t
mustBeAbs err NoAbs{}   = throwImpossible err

-- | The codomain sort of a 'PiSort' should always be 'Abs'. This pattern
--   synonym defensively checks this.
pattern PiSort ::
     BlockedDepCheck (Sort' t) -> Dom' t t -> Sort' t -> Abs (Sort' t)
  -> Sort' t
pattern PiSort c a s1 s2Abs <- PiSort' c a s1 s2Abs where
  PiSort c a s1 s2Abs = PiSort' c a s1 (mustBeAbs __IMPOSSIBLE__ s2Abs)

{-# COMPLETE
  Univ, Inf,
  SizeUniv, LockUniv, LevelUniv, IntervalUniv,
  PiSort, FunSort, UnivSort, MetaS, DefS, DummyS #-}

pattern Prop, Type, SSet :: Level' t -> Sort' t
pattern Prop l = Univ UProp l
pattern Type l = Univ UType l
pattern SSet l = Univ USSet l

{-# COMPLETE
  Prop, Type, SSet, Inf,
  SizeUniv, LockUniv, LevelUniv, IntervalUniv,
  PiSort, FunSort, UnivSort, MetaS, DefS, DummyS #-}

type Sort = Sort' Term

-- | A level is a maximum expression of a closed level and 0..n
--   'PlusLevel' expressions each of which is an atom plus a number.
data Level' t = Max !Integer [PlusLevel' t]
  deriving (Show, Functor, Foldable, Traversable)

type Level = Level' Term

data PlusLevel' t = Plus !Integer t
  deriving (Show, Functor, Foldable, Traversable)

type PlusLevel = PlusLevel' Term
type LevelAtom = Term

---------------------------------------------------------------------------
-- * Brave Terms
---------------------------------------------------------------------------

-- | Newtypes for terms that produce a dummy, rather than crash, when
--   applied to incompatible eliminations.
newtype BraveTerm = BraveTerm { unBrave :: Term } deriving Show

---------------------------------------------------------------------------
-- * Blocked Terms
---------------------------------------------------------------------------

type Blocked    = Blocked' Term
type NotBlocked = NotBlocked' Term
--
-- | @'Blocked a@ without the @a@.
type Blocked_ = Blocked ()

---------------------------------------------------------------------------
-- * Definitions
---------------------------------------------------------------------------

-- | Named pattern arguments.
type NAPs = [NamedArg DeBruijnPattern]

-- | Does the clause body contain calls to any of the mutually recursive functions?
data ClauseRecursive
  = YesRecursive
      -- ^ Definitely a call to a mutually recursive function.
  | NotRecursive
      -- ^ Definitely no call to a mutually recursive function.
  | MaybeRecursive
      -- ^ Don't know because the analysis has not run yet.
  deriving (Bounded, Enum, Eq, Generic, Show)

couldBeRecursive :: ClauseRecursive -> Bool
couldBeRecursive = \case
  YesRecursive   -> True
  NotRecursive   -> False
  MaybeRecursive -> True

decideRecursive :: Bool -> ClauseRecursive
decideRecursive = \case
  True  -> YesRecursive
  False -> NotRecursive

-- | A clause is a list of patterns and the clause body.
--
--  The telescope contains the types of the pattern variables and the
--  de Bruijn indices say how to get from the order the variables occur in
--  the patterns to the order they occur in the telescope. The body
--  binds the variables in the order they appear in the telescope.
--
--  @clauseTel ~ permute clausePerm (patternVars namedClausePats)@
--
--  Terms in dot patterns are valid in the clause telescope.
--
--  For the purpose of the permutation and the body dot patterns count
--  as variables. TODO: Change this!
data Clause = Clause
    { clauseLHSRange    :: Range
    , clauseFullRange   :: Range
    , clauseTel         :: Telescope
      -- ^ @Δ@: The types of the pattern variables in dependency order.
    , namedClausePats   :: NAPs
      -- ^ @Δ ⊢ ps@.  The de Bruijn indices refer to @Δ@.
    , clauseBody        :: Maybe Term
      -- ^ @Just v@ with @Δ ⊢ v@ for a regular clause, or @Nothing@ for an
      --   absurd one.
    , clauseType        :: Maybe (Arg Type)
      -- ^ @Δ ⊢ t@.  The type of the rhs under @clauseTel@.
      --   Used, e.g., by @TermCheck@.
      --   Can be 'Irrelevant' if we encountered an irrelevant projection
      --   pattern on the lhs.
    , clauseCatchall    :: Catchall
      -- ^ Clause has been labelled as CATCHALL.
    , clauseRecursive   :: ClauseRecursive
      -- ^ @clauseBody@ contains recursive calls? Computed by termination checker.
    , clauseUnreachable :: Maybe Bool
      -- ^ Clause has been labelled as unreachable by the coverage checker.
      --   @Nothing@ means coverage checker has not run yet (clause may be unreachable).
      --   @Just False@ means clause is not unreachable.
      --   @Just True@ means clause is unreachable.
    , clauseEllipsis    :: ExpandedEllipsis
      -- ^ Was this clause created by expansion of an ellipsis?
    , clauseWhereModule :: Maybe ModuleName
      -- ^ Keeps track of the module name associate with the clause's where clause.
    }
  deriving (Show, Generic)

clausePats :: Clause -> [Arg DeBruijnPattern]
clausePats = map' (fmap namedThing) . namedClausePats

instance HasRange Clause where
  getRange = clauseLHSRange

-- | Pattern variables.
type PatVarName = ArgName

patVarNameToString :: PatVarName -> String
patVarNameToString = argNameToString

nameToPatVarName :: Name -> PatVarName
nameToPatVarName = nameToArgName

data PatternInfo = PatternInfo
  { patOrigin :: PatOrigin
  , patAsNames :: [Name]
  } deriving (Show, Eq, Generic)

instance Null PatternInfo where
  empty = defaultPatternInfo

defaultPatternInfo :: PatternInfo
defaultPatternInfo = PatternInfo PatOSystem []

-- | Origin of the pattern: what did the user write in this position?
data PatOrigin
  = PatOSystem         -- ^ Pattern inserted by the system
  | PatOSplit          -- ^ Pattern generated by case split
  | PatOSplitArg ArgName -- ^ Argument to pattern generated by case split
  | PatOVar Name       -- ^ User wrote a variable pattern
  | PatODot            -- ^ User wrote a dot pattern
  | PatOWild           -- ^ User wrote a wildcard pattern
  | PatOCon            -- ^ User wrote a constructor pattern
  | PatORec            -- ^ User wrote a record pattern
  | PatOLit            -- ^ User wrote a literal pattern
  | PatOAbsurd         -- ^ User wrote an absurd pattern
  deriving (Show, Eq, Generic)

-- | Patterns are variables, constructors, or wildcards.
--   @QName@ is used in @ConP@ rather than @Name@ since
--     a constructor might come from a particular namespace.
--     This also meshes well with the fact that values (i.e.
--     the arguments we are matching with) use @QName@.
--
data Pattern' x
  = VarP PatternInfo x
    -- ^ @x@
  | DotP PatternInfo Term
    -- ^ @.t@
  | ConP ConHead ConPatternInfo [NamedArg (Pattern' x)]
    -- ^ @c ps@
    --   The subpatterns do not contain any projection copatterns.
  | LitP LitPatternInfo Literal
    -- ^ E.g. @5@, @"hello"@.
  | ProjP ProjOrigin QName
    -- ^ Projection copattern.  Can only appear by itself.
  | IApplyP PatternInfo Term Term x
    -- ^ Path elimination pattern, like @VarP@ but keeps track of endpoints.
  | DefP PatternInfo QName [NamedArg (Pattern' x)]
    -- ^ Used for HITs, the QName should be the one from primHComp.
  deriving (Show, Functor, Foldable, Traversable, Generic)

type Pattern = Pattern' PatVarName
    -- ^ The @PatVarName@ is a name suggestion.

varP :: a -> Pattern' a
varP = VarP defaultPatternInfo

dotP :: Term -> Pattern' a
dotP = DotP defaultPatternInfo

litP :: Literal -> Pattern' a
litP = LitP empty

-- | Type used when numbering pattern variables.
data DBPatVar = DBPatVar
  { dbPatVarName  :: PatVarName
  , dbPatVarIndex :: !Int
  } deriving (Show, Eq, Generic)

type DeBruijnPattern = Pattern' DBPatVar

namedVarP :: PatVarName -> Named_ Pattern
namedVarP x = Named named $ varP x
  where named = if isUnderscore x then Nothing else Just $ WithOrigin Inserted $ unranged x

namedDBVarP :: Int -> PatVarName -> Named_ DeBruijnPattern
namedDBVarP m = (fmap . fmap) (\x -> DBPatVar x m) . namedVarP

-- | Make an absurd pattern with the given de Bruijn index.
absurdP :: Int -> DeBruijnPattern
absurdP = VarP (PatternInfo PatOAbsurd []) . DBPatVar absurdPatternName

-- | For the sake of reducing clauses before they have compiled,
-- we keep a match priority in the constructors (and literals)
-- of patterns that is computed during lhs checking and
-- decides whether a mismatch should be treated as a hard 'No'.
-- Matches that get available earlier have a lower priority.
-- Lower priority wins, meaning that if we combine a
-- 'DontKnow' with a 'No' we take the one with the lower priority.
newtype MatchPrio = MatchPrio { theMatchPrio :: Int }
  deriving (Eq, Ord, Show, Enum, KillRange, NFData)

instance Null MatchPrio where
  empty = MatchPrio 0

instance Semigroup MatchPrio where
  MatchPrio p <> MatchPrio p' = MatchPrio $ min p p'

instance Monoid MatchPrio where
  mempty = empty

-- | Extra information attached to a 'LitP'.
data LitPatternInfo = LitPatternInfo
  { litPInfo :: PatternInfo
      -- ^ Information on the origin of the pattern.
  , litPPrio :: MatchPrio
      -- ^ Time when this pattern was constructed during LHS checking.
      --   This field is used during pattern matching with the non-compiled clauses.
  }
  deriving (Eq, Show, Generic)

instance Null LitPatternInfo where
  empty = LitPatternInfo empty empty

instance KillRange LitPatternInfo where
  killRange (LitPatternInfo a b) = killRangeN LitPatternInfo a b

-- | The @ConPatternInfo@ states whether the constructor belongs to
--   a record type (@True@) or data type (@False@).
--   In the former case, the @PatOrigin@ of the @conPInfo@ says
--   whether the record pattern orginates from the expansion of an
--   implicit pattern.
--   The @Type@ is the type of the whole record pattern.
--   The scope used for the type is given by any outer scope
--   plus the clause's telescope ('clauseTel').
data ConPatternInfo = ConPatternInfo
  { conPInfo   :: PatternInfo
    -- ^ Information on the origin of the pattern.
  , conPRecord :: Bool
    -- ^ @False@ if data constructor.
    --   @True@ if record constructor.
  , conPFallThrough :: Bool
    -- ^ Should the match block on non-canonical terms or can it
    --   proceed to the catch-all clause?
  , conPType   :: Maybe (Arg Type)
    -- ^ The type of the whole constructor pattern.
    --   Should be present (@Just@) if constructor pattern is
    --   is generated ordinarily by type-checking.
    --   Could be absent (@Nothing@) if pattern comes from some
    --   plugin (like Agsy).
    --   Needed e.g. for with-clause stripping.
  , conPLazy :: Bool
    -- ^ Lazy patterns are generated by the forcing translation in the unifier
    --   ('Agda.TypeChecking.Rules.LHS.Unify.unifyStep') and are dropped by
    --   the clause compiler (TODO: not yet)
    --   ('Agda.TypeChecking.CompiledClause.Compile.compileClauses') when the
    --   variables they bind are unused. The GHC backend compiles lazy matches
    --   to lazy patterns in Haskell (TODO: not yet).
  , conPPrio :: !MatchPrio
    -- ^ Time when this pattern was constructed during LHS checking.
    --   This field is used during pattern matching with the non-compiled clauses.
  }
  deriving (Show, Generic)

noConPatternInfo :: ConPatternInfo
noConPatternInfo = ConPatternInfo defaultPatternInfo False False Nothing False empty

-- | Build partial 'ConPatternInfo' from 'ConInfo'
toConPatternInfo :: ConInfo -> ConPatternInfo
toConPatternInfo ConORec = noConPatternInfo{ conPInfo = PatternInfo PatORec [] , conPRecord = True }
toConPatternInfo _ = noConPatternInfo

-- | Build 'ConInfo' from 'ConPatternInfo'.
fromConPatternInfo :: ConPatternInfo -> ConInfo
fromConPatternInfo i = patToConO $ patOrigin $ conPInfo i
  where
    patToConO :: PatOrigin -> ConOrigin
    patToConO = \case
      PatOSystem -> ConOSystem
      PatOSplit  -> ConOSplit
      PatOSplitArg{} -> ConOSystem
      PatOVar{}  -> ConOSystem
      PatODot    -> ConOSystem
      PatOWild   -> ConOSystem
      PatOCon    -> ConOCon
      PatORec    -> ConORec
      PatOLit    -> ConOCon
      PatOAbsurd -> ConOSystem

-- | Extract pattern variables in left-to-right order.
--   A 'DotP' is also treated as variable (see docu for 'Clause').
class PatternVars a where
  type PatternVarOut a
  patternVars :: a -> [Arg (Either (PatternVarOut a) Term)]

instance PatternVars (Arg (Pattern' a)) where
  type PatternVarOut (Arg (Pattern' a)) = a

  -- patternVars :: Arg (Pattern' a) -> [Arg (Either a Term)]
  patternVars (Arg i (VarP _ x)   ) = [Arg i $ Left x]
  patternVars (Arg i (DotP _ t)   ) = [Arg i $ Right t]
  patternVars (Arg _ (ConP _ _ ps)) = patternVars ps
  patternVars (Arg _ (DefP _ _ ps)) = patternVars ps
  patternVars (Arg _ (LitP _ _)   ) = []
  patternVars (Arg _ ProjP{}      ) = []
  patternVars (Arg i (IApplyP _ _ _ x)) = [Arg i $ Left x]


instance PatternVars (NamedArg (Pattern' a)) where
  type PatternVarOut (NamedArg (Pattern' a)) = a

  patternVars = patternVars . fmap namedThing

instance PatternVars a => PatternVars [a] where
  type PatternVarOut [a] = PatternVarOut a

  patternVars = concatMap patternVars

-- | Retrieve the PatternInfo from a pattern
patternInfo :: Pattern' x -> Maybe PatternInfo
patternInfo (VarP i _)        = Just i
patternInfo (DotP i _)        = Just i
patternInfo (LitP i _)        = Just $ litPInfo i
patternInfo (ConP _ ci _)     = Just $ conPInfo ci
patternInfo ProjP{}           = Nothing
patternInfo (IApplyP i _ _ _) = Just i
patternInfo (DefP i _ _)      = Just i

-- | Retrieve the origin of a pattern
patternOrigin :: Pattern' x -> Maybe PatOrigin
patternOrigin = fmap patOrigin . patternInfo

instance IsProjP (Pattern' a) where
  isProjP = \case
    ProjP o d -> Just (o, unambiguous d)
    _ -> Nothing

-----------------------------------------------------------------------------
-- * Explicit substitutions
-----------------------------------------------------------------------------

-- | Substitutions.

data Substitution' a

  = IdS
    -- ^ Identity substitution.
    --   @Γ ⊢ IdS : Γ@

  | EmptyS Impossible
    -- ^ Empty substitution, lifts from the empty context. First argument is @__IMPOSSIBLE__@.
    --   Apply this to closed terms you want to use in a non-empty context.
    --   @Γ ⊢ EmptyS : ()@

  | a :# !(Substitution' a)
    -- ^ Substitution extension, ``cons''.
    --   @
    --     Γ ⊢ u : Aρ   Γ ⊢ ρ : Δ
    --     ----------------------
    --     Γ ⊢ u :# ρ : Δ, A
    --   @

  | Strengthen Impossible !Int !(Substitution' a)
    -- ^ Strengthening substitution.  First argument is @__IMPOSSIBLE__@.
    --   In @'Strengthen err n ρ@ the number @n@ must be non-negative.
    --   This substitution should only be applied to values @t@ for
    --   which none of the variables @0@ up to @n - 1@ are free in
    --   @t[ρ]@, and in that case @n@ is subtracted from all free de
    --   Bruijn indices in @t[ρ]@.
    --        Γ ⊢ ρ : Δ    |Θ| = n
    --     ---------------------------
    --     Γ ⊢ Strengthen n ρ : Δ, Θ
    --   @

  | Wk !Int !(Substitution' a)
    -- ^ Weakening substitution, lifts to an extended context.
    --   @
    --         Γ ⊢ ρ : Δ
    --     -------------------
    --     Γ, Ψ ⊢ Wk |Ψ| ρ : Δ
    --   @


  | Lift !Int !(Substitution' a)
    -- ^ Lifting substitution.  Use this to go under a binder.
    --   @Lift 1 ρ == var 0 :# Wk 1 ρ@.
    --   @
    --            Γ ⊢ ρ : Δ
    --     -------------------------
    --     Γ, Ψρ ⊢ Lift |Ψ| ρ : Δ, Ψ
    --   @

  deriving ( Show
           , Functor
           , Foldable
           , Traversable
           , Generic
           )

type Substitution = Substitution' Term
type PatternSubstitution = Substitution' DeBruijnPattern
type Renaming = Substitution' Nat

infixr 4 :#

instance Null (Substitution' a) where
  empty = IdS
  null IdS = True
  null _   = False

-- | Wrapper for types that do not contain variables (so applying a substitution is the identity).
--   Useful if you have a structure of types that support substitution mixed with types that don't
--   and need to apply a substitution to the full structure.
newtype NoSubst t a = NoSubst { unNoSubst :: a }
  deriving (Generic, NFData, Functor)

---------------------------------------------------------------------------
-- * Views
---------------------------------------------------------------------------

-- | View type as equality type.

data EqualityView
  = EqualityViewType EqualityTypeData
      -- ^ A type of the form @u ≡ v@ decomposed into its parts.
      --   Used as type for the @rewrite@ expression.
  | OtherType Type
      -- ^ A reduced type used as type for a @with@ expression.
  | IdiomType Type
      -- ^ A reduced type used as type for the @with@ inspect idiom.

data EqualityTypeData = EqualityTypeData
    { _eqtRange  :: Range       -- ^ Range of the @rewrite@ expression, if any.
    , _eqtSort   :: Sort        -- ^ Sort of this type.
    , _eqtName   :: QName       -- ^ Builtin EQUALITY.
    , _eqtParams :: Args        -- ^ Hidden.  Empty or @Level@.
    , _eqtType   :: Arg Term    -- ^ Hidden.
    , _eqtLhs    :: Arg Term    -- ^ NotHidden.
    , _eqtRhs    :: Arg Term    -- ^ NotHidden.
    }

pattern EqualityType ::
     Range
  -> Sort
  -> QName
  -> Args
  -> Arg Term
  -> Arg Term
  -> Arg Term
  -> EqualityView
pattern EqualityType{ eqtRange, eqtSort, eqtName, eqtParams, eqtType, eqtLhs, eqtRhs } =
  EqualityViewType (EqualityTypeData eqtRange eqtSort eqtName eqtParams eqtType eqtLhs eqtRhs)

{-# COMPLETE EqualityType, OtherType, IdiomType #-}

isEqualityType :: EqualityView -> Bool
isEqualityType EqualityType{} = True
isEqualityType OtherType{}    = False
isEqualityType IdiomType{}    = False

-- | View type as path type.

data PathView
  = PathType
    { pathSort  :: Sort     -- ^ Sort of this type.
    , pathName  :: QName    -- ^ Builtin PATH.
    , pathLevel :: Arg Term -- ^ Hidden
    , pathType  :: Arg Term -- ^ Hidden
    , pathLhs   :: Arg Term -- ^ NotHidden
    , pathRhs   :: Arg Term -- ^ NotHidden
    }
  | OType Type -- ^ reduced

isPathType :: PathView -> Bool
isPathType PathType{} = True
isPathType OType{}    = False

data IntervalView
      = IZero
      | IOne
      | IMin (Arg Term) (Arg Term)
      | IMax (Arg Term) (Arg Term)
      | INeg (Arg Term)
      | OTerm Term
      deriving Show

isIOne :: IntervalView -> Bool
isIOne IOne = True
isIOne _ = False

---------------------------------------------------------------------------
-- * Absurd Lambda
---------------------------------------------------------------------------

-- | Absurd lambdas are internally represented as identity
--   with variable name "()".
absurdBody :: Abs Term
absurdBody = Abs absurdPatternName $ Var 0 []

isAbsurdBody :: Abs Term -> Bool
isAbsurdBody (Abs x (Var 0 [])) = isAbsurdPatternName x
isAbsurdBody _                  = False

absurdPatternName :: PatVarName
absurdPatternName = "()"

isAbsurdPatternName :: PatVarName -> Bool
isAbsurdPatternName x = x == absurdPatternName

---------------------------------------------------------------------------
-- * Smart constructors
---------------------------------------------------------------------------

-- | Add 'DontCare' is it is not already a @DontCare@.
dontCare :: Term -> Term
dontCare v =
  case v of
    DontCare{} -> v
    _          -> DontCare v

-- | Construct a string representing the call-site that created the dummy thing.
dummyLocName :: CallStack -> String
dummyLocName cs = maybe __IMPOSSIBLE__ prettyCallSite (headCallSite cs)

-- | Aux: A dummy term to constitute a dummy term/level/sort/type.
dummyTermWith :: String -> CallStack -> Term
dummyTermWith kind cs = flip Dummy [] . DummyNamed $ concat [kind, ": ", dummyLocName cs]

__DUMMY_TERM_WITH__ :: HasCallStack => String -> Term
__DUMMY_TERM_WITH__ = withCallerCallStack . dummyTermWith

-- | A dummy term created at location.
--   Note: use macro __DUMMY_TERM__ !
dummyTerm :: CallStack -> Term
dummyTerm = dummyTermWith "dummyTerm"

__DUMMY_TERM__ :: HasCallStack => Term
__DUMMY_TERM__ = withCallerCallStack dummyTerm

-- | A dummy level to constitute a level/sort created at location.
--   Note: use macro __DUMMY_LEVEL__ !
dummyLevel :: CallStack -> Level
dummyLevel = atomicLevel . dummyTermWith "dummyLevel"

__DUMMY_LEVEL__ :: HasCallStack => Level
__DUMMY_LEVEL__ = withCallerCallStack dummyLevel

-- | A dummy sort created at location.
--   Note: use macro __DUMMY_SORT__ !
dummySort :: CallStack -> Sort
dummySort = DummyS . dummyLocName

__DUMMY_SORT__ :: HasCallStack => Sort
__DUMMY_SORT__ = withCallerCallStack dummySort

-- | A dummy type created at location.
--   Note: use macro __DUMMY_TYPE__ !
dummyType :: CallStack -> Type
dummyType cs = El (dummySort cs) $ dummyTermWith "dummyType" cs

__DUMMY_TYPE__ :: HasCallStack => Type
__DUMMY_TYPE__ = withCallerCallStack dummyType

-- | Context entries without a type have this dummy type.
--   Note: use macro __DUMMY_DOM__ !
dummyDom :: CallStack -> Dom Type
dummyDom = defaultDom . dummyType

__DUMMY_DOM__ :: HasCallStack => Dom Type
__DUMMY_DOM__ = withCallerCallStack dummyDom

-- | Constant level @n@
pattern ClosedLevel :: Integer -> Level
pattern ClosedLevel n = Max n []

atomicLevel :: t -> Level' t
atomicLevel a = Max 0 [ Plus 0 a ]

varSort :: Int -> Sort
varSort n = Type $ atomicLevel $ var n

tmSort :: Term -> Sort
tmSort t = Type $ atomicLevel t

tmSSort :: Term -> Sort
tmSSort t = SSet $ atomicLevel t

-- | Given a constant @m@ and level @l@, compute @m + l@
levelPlus :: Integer -> Level -> Level
levelPlus m (Max n as) = Max (m + n) $ map' pplus as
  where pplus (Plus n l) = Plus (m + n) l

levelSuc :: Level -> Level
levelSuc = levelPlus 1

mkType :: Integer -> Sort
mkType n = Type $ ClosedLevel n

mkProp :: Integer -> Sort
mkProp n = Prop $ ClosedLevel n

mkSSet :: Integer -> Sort
mkSSet n = SSet $ ClosedLevel n

impossibleTerm :: CallStack -> Term
impossibleTerm = flip Dummy [] . DummyNamed . show . Impossible

---------------------------------------------------------------------------
-- * Sorts.
---------------------------------------------------------------------------

isSort :: Term -> Maybe Sort
isSort = \case
  Sort s -> Just s
  _      -> Nothing

-- | Get the flavor of the universe. 'Nothing' could also mean "don't know".
sortUniv :: Sort' t -> Maybe Univ
sortUniv = \case
  Univ u _ -> Just u
  Inf  u _ -> Just u
  _        -> Nothing

-- | Is this a Prop universe?  Answers are yes ('True') or maybe ('False').
isProp :: Sort' t -> Bool
isProp = (Just UProp ==) . sortUniv

-- | Is this a strict universe inhabitable by data types?
isStrictDataSort :: Sort' t -> Bool
isStrictDataSort = maybe False ((IsStrict ==) . univFibrancy) . sortUniv

-- | Turn a known 'UProp' sort into a 'UType' sort, leave others unchanged.
propToType :: Sort' t -> Sort' t
propToType = \case
  Univ UProp l -> Univ UType l
  Inf  UProp l -> Inf  UType l
  s -> s

---------------------------------------------------------------------------
-- * Telescopes.
---------------------------------------------------------------------------

-- | A traversal for the names in a telescope.
mapAbsNamesM :: Applicative m => (ArgName -> m ArgName) -> Tele a -> m (Tele a)
mapAbsNamesM _ EmptyTel                  = pure EmptyTel
mapAbsNamesM f (ExtendTel a (  Abs x b)) = ExtendTel a <$> (  Abs <$> f x <*> mapAbsNamesM f b)
mapAbsNamesM f (ExtendTel a (NoAbs x b)) = ExtendTel a <$> (NoAbs <$> f x <*> mapAbsNamesM f b)
  -- Ulf, 2013-11-06: Last case is really impossible but I'd rather find out we
  --                  violated that invariant somewhere other than here.

mapAbsNames :: (ArgName -> ArgName) -> Tele a -> Tele a
mapAbsNames f = runIdentity . mapAbsNamesM (Identity . f)

-- | Telescope as list.
type ListTel' a = [Dom (a, Type)]
type ListTel = ListTel' ArgName

telFromList' :: (a -> ArgName) -> ListTel' a -> Telescope
telFromList' f = List.foldr extTel EmptyTel
  where
    extTel dom@Dom'{unDom = (x, a)} = ExtendTel (dom{unDom = a}) . Abs (f x)

-- | Convert a list telescope to a telescope.
telFromList :: ListTel -> Telescope
telFromList = telFromList' id

-- | Convert a telescope to its list form.
telToList :: Tele (Dom t) -> [Dom (ArgName,t)]
telToList EmptyTel                    = []
telToList (ExtendTel arg (Abs x tel)) = (fmap (x,) arg :) $! telToList tel
telToList (ExtendTel _    NoAbs{}   ) = __IMPOSSIBLE__

-- | Lens to edit a 'Telescope' as a list.
listTel :: Lens' Telescope ListTel
listTel f = fmap telFromList . f . telToList

-- | Drop the types from a telescope.
class TelToArgs a where
  telToArgs :: a -> [Arg ArgName]

instance TelToArgs ListTel where
  telToArgs = map' \dom -> Arg (domInfo dom) (fst $ unDom dom)

instance TelToArgs Telescope where
  telToArgs = telToArgs . telToList

-- | Constructing a singleton telescope.
class SgTel a where
  sgTel :: a -> Telescope

instance SgTel (ArgName, Dom Type) where
  sgTel (x, !dom) = ExtendTel dom $ Abs x EmptyTel

instance SgTel (Dom (ArgName, Type)) where
  sgTel dom = ExtendTel (snd <$> dom) $ Abs (fst $ unDom dom) EmptyTel

instance SgTel (Dom Type) where
  sgTel dom = sgTel (stringToArgName "_", dom)

---------------------------------------------------------------------------
-- * Simple operations on terms and types.
---------------------------------------------------------------------------

-- | Removing a topmost 'DontCare' constructor.
stripDontCare :: Term -> Term
stripDontCare = \case
  DontCare v -> v
  v          -> v

-- | Doesn't do any reduction.
arity :: Type -> Nat
arity t = case unEl t of
  Pi  _ b -> 1 + arity (unAbs b)
  _       -> 0

-- | Suggest a name if available (i.e. name is not "_")
class Suggest a where
  suggestName :: a -> Maybe String

instance Suggest String where
  suggestName "_" = Nothing
  suggestName  x  = Just x

instance Suggest (Abs b) where
  suggestName = suggestName . absName

instance Suggest Name where
  suggestName = suggestName . nameToArgName

instance Suggest Term where
  suggestName (Lam _ v) = suggestName v
  suggestName _         = Nothing

-- Wrapping @forall a. (Suggest a) => a@ into a datatype because
-- GHC doesn't support impredicative polymorphism
data Suggestion = forall a. Suggest a => Suggestion a

suggests :: [Suggestion] -> String
suggests []     = "x"
suggests (Suggestion x : xs) = fromMaybe (suggests xs) $ suggestName x

---------------------------------------------------------------------------
-- * Eliminations.
---------------------------------------------------------------------------

{-
Note: 'unSpine' is computed quite often, so it makes sense to optimize it. The first optimization is
to check with 'hasProj' and skip building a new term if the spine doesn't contain projections. The
second optimization is to use an unboxed sum type to distinguish the three cases for reconstructing
a term with spines ('Var', 'Def' and 'MetaV'), thereby avoiding heap allocation.

Docs on unboxed sums: https://downloads.haskell.org/ghc/9.14.1/docs/users_guide/exts/primitives.html#unboxed-sums
-}

hasProj :: Elims -> Bool
hasProj = \case
  []       -> False
  Proj{}:_ -> True
  _:es     -> hasProj es

#if __GLASGOW_HASKELL__ < 906
data SpineHead' = SHVar !Int | SHDef !QName | SHMetaV {-# UNPACK #-} !MetaId
newtype SpineHead = SpineHead SpineHead'
#else
data SpineHead' = SHVar !Int | SHDef !QName | SHMetaV {-# UNPACK #-} !MetaId
data SpineHead = SpineHead {-# UNPACK #-} !SpineHead'
#endif

applySpineHead :: SpineHead -> Elims -> Term
applySpineHead h !es = case h of
  SpineHead (SHVar x  ) -> Var x es
  SpineHead (SHDef f  ) -> Def f es
  SpineHead (SHMetaV x) -> MetaV x es

unSpineLoop :: SpineHead -> Elims -> Elims -> Term
unSpineLoop !h !res es = case es of
  []             -> applySpineHead h $! reverse res
  Proj _ f : es' -> let !v = defaultArg $! (applySpineHead h $! reverse res) in
                    unSpineLoop (SpineHead (SHDef f)) [Apply v] es'
  e        : es' -> unSpineLoop h (e : res) es'

-- | Convert top-level postfix projections into prefix projections.
unSpine :: Term -> Term
unSpine t = case t of
  Var i es   | hasProj es -> unSpineLoop (SpineHead (SHVar i  )) [] es
  Def f es   | hasProj es -> unSpineLoop (SpineHead (SHDef f  )) [] es
  MetaV x es | hasProj es -> unSpineLoop (SpineHead (SHMetaV x)) [] es
  t -> t

-- | Convert 'Proj' projection eliminations
--   according to their 'ProjOrigin' into
--   'Def' projection applications.
unSpine' :: (ProjOrigin -> QName -> Bool) -> Term -> Term
unSpine' p v =
  case hasElims v of
    Just (h, es) -> loop h [] es
    Nothing      -> v
  where
    loop :: (Elims -> Term) -> Elims -> Elims -> Term
    loop h res es =
      case es of
        []                     -> h $! reverse res
        Proj o f : es' | p o f -> let !v = defaultArg $! (h $! reverse res) in
                                  loop (Def f) [Apply v] es'
        e        : es'         -> loop h (e : res) es'

{-# INLINE hasElims #-}
-- | A view distinguishing the neutrals @Var@, @Def@, and @MetaV@ which
--   can be projected.
hasElims :: Term -> Maybe (Elims -> Term, Elims)
hasElims v =
  case v of
    Var   i es -> Just (Var   i, es)
    Def   f es -> Just (Def   f, es)
    MetaV x es -> Just (MetaV x, es)
    Con{}      -> Nothing
    Lit{}      -> Nothing
    Lam{}      -> Nothing
    Pi{}       -> Nothing
    Sort{}     -> Nothing
    Level{}    -> Nothing
    DontCare{} -> Nothing
    Dummy{}    -> Nothing


---------------------------------------------------------------------------
-- * Type family for type-directed operations.
---------------------------------------------------------------------------

-- @TypeOf a@ contains sufficient type information to do
-- a type-directed traversal of @a@.
type family TypeOf a

type instance TypeOf Term        = Type                  -- Type of the term
type instance TypeOf Elims       = (Type, Elims -> Term) -- Head symbol type + constructor
type instance TypeOf (Abs Term)  = (Dom Type, Abs Type)  -- Domain type + codomain type
type instance TypeOf (Abs Type)  = Dom Type              -- Domain type
type instance TypeOf (Arg a)     = Dom (TypeOf a)
type instance TypeOf (Dom a)     = TypeOf a
type instance TypeOf Type        = ()
type instance TypeOf Sort        = ()
type instance TypeOf Level       = ()
type instance TypeOf [PlusLevel] = ()
type instance TypeOf PlusLevel   = ()

---------------------------------------------------------------------------
-- * (Local) rewrite rules
---------------------------------------------------------------------------

-- | NLPat might become definitionally singular (after a substitution)
data DefSing
  = NeverSing
    -- ^ Never definitionally singular
  | MaybeSing
    -- ^ Might become definitionally singular after a substitution
  | AlwaysSing
    -- ^ Always definitionally singular (e.g. irrelevant or in |Prop|)
  deriving (Show, Generic, Enum, Bounded)

relToDefSing :: Relevance -> DefSing
relToDefSing r = if isIrrelevant r then AlwaysSing else NeverSing

-- Only approximate if both sides are |NotDefSingIfInj| with non-empty
-- injective constraints
minDefSing :: DefSing -> DefSing -> DefSing
minDefSing s s' = toEnum $ fromEnum s `min` fromEnum s'

maxDefSing :: DefSing -> DefSing -> DefSing
maxDefSing s s' = toEnum $ fromEnum s `max` fromEnum s'

isAlwaysSing :: DefSing -> Bool
isAlwaysSing AlwaysSing = True
isAlwaysSing _          = False

-- | Non-linear (non-constructor) first-order pattern.
data NLPat
  = PVar DefSing !Int [Arg Int]
    -- ^ Matches anything (modulo non-linearity) that only contains bound
    --   variables that occur in the given arguments.
    --   Tracks the definitional singularity of the surrounding pattern (not
    --   the type of the variable itself)
  | PDef QName PElims
    -- ^ Matches @f es@
  | PLam LamInfo (Abs NLPat)
    -- ^ Matches @λ x → t@
  | PPi (Dom NLPType) (Abs NLPType)
    -- ^ Matches @(x : A) → B@
  | PSort NLPSort
    -- ^ Matches a sort of the given shape.
  | PBoundVar {-# UNPACK #-} !Int PElims
    -- ^ Matches @x es@ where x is a lambda-bound variable
  | PTerm Term
    -- ^ Matches the term modulo β (ideally βη).
  deriving (Show, Generic)
type PElims = [Elim' NLPat]


type instance TypeOf NLPat = Type
type instance TypeOf [Elim' NLPat] = (Type, Elims -> Term)


data NLPType = NLPType
  { nlpTypeSort :: NLPSort
  , nlpTypeUnEl :: NLPat
  } deriving (Show, Generic)


data NLPSort
  = PUniv Univ NLPat
  | PInf Univ Integer
  | PSizeUniv
  | PLockUniv
  | PLevelUniv
  | PIntervalUniv
  deriving (Show, Generic)

pattern PType, PProp, PSSet :: NLPat -> NLPSort
pattern PType p = PUniv UType p
pattern PProp p = PUniv UProp p
pattern PSSet p = PUniv USSet p

{-# COMPLETE
  PType, PSSet, PProp, PInf,
  PSizeUniv, PLockUniv, PLevelUniv, PIntervalUniv #-}

data RewriteHead
  = RewDefHead QName
  | RewVarHead Nat
    -- ^ de Bruijn index of head symbol (excluding rewContext variables)
  deriving (Show, Generic, Eq)

headToPat :: Nat -> RewriteHead -> PElims -> NLPat
headToPat _        (RewDefHead f) = PDef f
headToPat telStart (RewVarHead x) = PBoundVar (x + telStart)

headToTerm :: Nat -> RewriteHead -> Elims -> Term
headToTerm _        (RewDefHead f) = Def f
headToTerm telStart (RewVarHead x) = Var (x + telStart)

-- | Undirected equational constraint ("the LHS and RHS
--   must be convertible in the calling context").
--   Admits arbitrary substitution.
data LocalEquation' t = LocalEquation
  { lEqContext :: !(Tele (Dom' t (Type'' t t)))
  , lEqLHS     :: t
  , lEqRHS     :: t
  , lEqType    :: Type'' t t
  }
  deriving (Show, Generic)

type LocalEquation = LocalEquation' Term

-- | Directed rewrite rules generic over the type of head symbol.
--   Generally unstable under substitution.
data RewriteRule = RewriteRule
  { rewContext :: Telescope
  , rewHead    :: RewriteHead
  , rewPats    :: PElims     -- patterns (including rewContext variables)
  , rewRHS     :: Term
  , rewType    :: Type
  }
  deriving (Show, Generic)

lrewHasProjectionPattern :: RewriteRule -> Bool
lrewHasProjectionPattern rew = any (isJust . isProjElim) $ rewPats rew

class LensLocalEquation a where
  getLocalEq :: a -> Maybe LocalEquation

---------------------------------------------------------------------------
-- * Null instances.
---------------------------------------------------------------------------

instance Null (Tele a) where
  empty = EmptyTel
  null EmptyTel    = True
  null ExtendTel{} = False

instance Null ClauseRecursive where
  empty = MaybeRecursive

-- | A 'null' clause is one with no patterns and no rhs.
--   Should not exist in practice.
instance Null Clause where
  empty = Clause empty empty empty empty empty empty empty empty empty empty empty
  null (Clause _ _ tel pats body _ _ _ _ _ wm)
    =  null tel
    && null pats
    && null body
    && null wm


---------------------------------------------------------------------------
-- * Show instances.
---------------------------------------------------------------------------

instance Show a => Show (Abs a) where
  showsPrec p (Abs x a) = showParen (p > 0) $
    showString "Abs " . shows x . showString " " . showsPrec 10 a
  showsPrec p (NoAbs x a) = showParen (p > 0) $
    showString "NoAbs " . shows x . showString " " . showsPrec 10 a

-- instance Show t => Show (Blocked t) where
--   showsPrec p (Blocked m x) = showParen (p > 0) $
--     showString "Blocked " . shows m . showString " " . showsPrec 10 x
--   showsPrec p (NotBlocked x) = showsPrec p x

---------------------------------------------------------------------------
-- * Sized instances and TermSize.
---------------------------------------------------------------------------

-- | The size of a telescope is its length (as a list).
instance Sized (Tele a) where
  size  EmptyTel         = 0
  size (ExtendTel _ tel) = 1 + size tel

  natSize EmptyTel          = Zero
  natSize (ExtendTel _ tel) = Succ $ natSize tel

instance Sized a => Sized (Abs a) where
  size    = size    . unAbs
  natSize = natSize . unAbs

-- | The size of a term is roughly the number of nodes in its
--   syntax tree.  This number need not be precise for logical
--   correctness of Agda, it is only used for reporting
--   (and maybe decisions regarding performance).
--
--   Not counting towards the term size are:
--
--     * sort and color annotations,
--     * projections.
--
class TermSize a where
  termSize :: a -> Int
  termSize = getSum . tsize

  tsize :: a -> Sum Int

instance {-# OVERLAPPABLE #-} (Foldable t, TermSize a) => TermSize (t a) where
  tsize = foldMap tsize

instance TermSize Term where
  tsize = \case
    Var _ vs    -> 1 + tsize vs
    Def _ vs    -> 1 + tsize vs
    Con _ _ vs    -> 1 + tsize vs
    MetaV _ vs  -> 1 + tsize vs
    Level l     -> tsize l
    Lam _ f     -> 1 + tsize f
    Lit _       -> 1
    Pi a b      -> 1 + tsize a + tsize b
    Sort s      -> tsize s
    DontCare mv -> tsize mv
    Dummy{}     -> 1

instance TermSize Sort where
  tsize = \case
    Univ _ l  -> 1 + tsize l
    Inf _ _   -> 1
    SizeUniv  -> 1
    LockUniv  -> 1
    LevelUniv -> 1
    IntervalUniv -> 1
    PiSort _c a s1 s2 -> 1 + tsize a + tsize s1 + tsize s2
    FunSort s1 s2 -> 1 + tsize s1 + tsize s2
    UnivSort s -> 1 + tsize s
    MetaS _ es -> 1 + tsize es
    DefS _ es  -> 1 + tsize es
    DummyS{}   -> 1

instance TermSize Level where
  tsize (Max _ as) = 1 + tsize as

instance TermSize PlusLevel where
  tsize (Plus _ a)      = tsize a

instance TermSize a => TermSize (Substitution' a) where
  tsize IdS                  = 1
  tsize (EmptyS _)           = 1
  tsize (Wk _ rho)           = 1 + tsize rho
  tsize (t :# rho)           = 1 + tsize t + tsize rho
  tsize (Strengthen _ _ rho) = 1 + tsize rho
  tsize (Lift _ rho)         = 1 + tsize rho

---------------------------------------------------------------------------
-- * KillRange instances.
---------------------------------------------------------------------------

instance KillRange ConHead where
  killRange (ConHead c d i h fs) = killRangeN ConHead c d i h fs

instance KillRange Term where
  killRange = \case
    Var i vs    -> killRangeN (Var i) vs
    Def c vs    -> killRangeN Def c vs
    Con c ci vs -> killRangeN Con c ci vs
    MetaV m vs  -> killRangeN (MetaV m) vs
    Lam i f     -> killRangeN Lam i f
    Lit l       -> killRangeN Lit l
    Level l     -> killRangeN Level l
    Pi a b      -> killRangeN Pi a b
    Sort s      -> killRangeN Sort s
    DontCare mv -> killRangeN DontCare mv
    v@Dummy{}   -> v

instance KillRange a => KillRange (Level' a) where
  killRange (Max n as) = killRangeN (Max n) as

instance KillRange a => KillRange (PlusLevel' a) where
  killRange (Plus n l) = killRangeN (Plus n) l

instance (KillRange a, KillRange b) => KillRange (Type'' a b) where
  killRange (El s v) = killRangeN El s v

instance KillRange a => KillRange (Sort' a) where
  killRange = \case
    Inf u n    -> Inf u n
    SizeUniv   -> SizeUniv
    LockUniv   -> LockUniv
    LevelUniv  -> LevelUniv
    IntervalUniv -> IntervalUniv
    Univ u a   -> killRangeN (Univ u) a
    PiSort c a s1 s2 -> killRangeN PiSort c a s1 s2
    FunSort s1 s2 -> killRangeN FunSort s1 s2
    UnivSort s -> killRangeN UnivSort s
    MetaS x es -> killRangeN (MetaS x) es
    DefS d es  -> killRangeN DefS d es
    s@DummyS{} -> s

instance KillRange Substitution where
  killRange IdS                    = IdS
  killRange (EmptyS err)           = EmptyS err
  killRange (Wk n rho)             = killRangeN (Wk n) rho
  killRange (t :# rho)             = killRangeN (:#) t rho
  killRange (Strengthen err n rho) = killRangeN (Strengthen err n) rho
  killRange (Lift n rho)           = killRangeN (Lift n) rho

instance KillRange PatOrigin where
  killRange = \case
    PatOSystem     -> PatOSystem
    PatOSplit      -> PatOSplit
    PatOSplitArg n -> killRangeN PatOSplitArg n
    PatOVar n      -> killRangeN PatOVar n
    PatODot        -> PatODot
    PatOWild       -> PatOWild
    PatOCon        -> PatOCon
    PatORec        -> PatORec
    PatOLit        -> PatOLit
    PatOAbsurd     -> PatOAbsurd

instance KillRange PatternInfo where
  killRange (PatternInfo o xs) = killRangeN PatternInfo o xs

instance KillRange ConPatternInfo where
  killRange (ConPatternInfo i mr b mt lz prio) = killRangeN (ConPatternInfo i mr b) mt lz prio

instance KillRange DBPatVar where
  killRange (DBPatVar x i) = killRangeN DBPatVar x i

instance KillRange a => KillRange (Pattern' a) where
  killRange p =
    case p of
      VarP o x         -> killRangeN VarP o x
      DotP o v         -> killRangeN DotP o v
      ConP con info ps -> killRangeN ConP con info ps
      LitP o l         -> killRangeN LitP o l
      ProjP o q        -> killRangeN (ProjP o) q
      IApplyP o u t x  -> killRangeN (IApplyP o) u t x
      DefP o q ps      -> killRangeN (DefP o) q ps

instance KillRange ClauseRecursive where
  killRange = id

instance KillRange Clause where
  killRange (Clause rl rf tel ps body t catchall recursive unreachable ell wm) =
    killRangeN Clause rl rf tel ps body t catchall recursive unreachable ell wm


instance KillRange NLPat where
  killRange (PVar s x y)    = killRangeN (PVar s) x y
  killRange (PDef x y)      = killRangeN PDef x y
  killRange (PLam x y)      = killRangeN PLam x y
  killRange (PPi x y)       = killRangeN PPi x y
  killRange (PSort x)       = killRangeN PSort x
  killRange (PBoundVar x y) = killRangeN PBoundVar x y
  killRange (PTerm x)       = killRangeN PTerm x

instance KillRange NLPType where
  killRange (NLPType s a) = killRangeN NLPType s a

instance KillRange NLPSort where
  killRange (PUniv u l) = killRangeN (PUniv u) l
  killRange s@(PInf _f _n) = s
  killRange PSizeUniv = PSizeUniv
  killRange PLockUniv = PLockUniv
  killRange PLevelUniv = PLevelUniv
  killRange PIntervalUniv = PIntervalUniv

instance KillRange RewriteHead where
  killRange (RewVarHead a) =
    killRangeN RewVarHead a
  killRange (RewDefHead a) =
    killRangeN RewDefHead a

instance KillRange t => KillRange (LocalEquation' t) where
  killRange (LocalEquation a b c d) =
    killRangeN LocalEquation a b c d

instance KillRange RewriteRule where
  killRange (RewriteRule a b c d e) =
    killRangeN RewriteRule a b c d e

instance KillRange a => KillRange (Tele a) where
  killRange = fmap killRange

instance KillRange a => KillRange (Blocked a) where
  killRange = fmap killRange

instance KillRange a => KillRange (Abs a) where
  killRange = fmap killRange

instance KillRange a => KillRange (BlockedDepCheck a) where

-----------------------------------------------------------------------------
-- * Simple pretty printing
-----------------------------------------------------------------------------

instance Pretty a => Pretty (Substitution' a) where
  prettyPrec = pr
    where
    pr p rho = case rho of
      IdS                -> "idS"
      EmptyS _err        -> "emptyS"
      t :# rho           -> mparens (p > 2) $
                            sep [ pr 2 rho <> ",", prettyPrec 3 t ]
      Strengthen _ n rho -> mparens (p > 9) $
                            text ("strS " ++! show n) <+> pr 10 rho
      Wk n rho           -> mparens (p > 9) $
                            text ("wkS " ++! show n) <+> pr 10 rho
      Lift n rho         -> mparens (p > 9) $
                            text ("liftS " ++! show n) <+> pr 10 rho

instance Pretty Term where
  prettyPrec p v =
    case v of
      Var x els -> text ("@" ++! show x) `pApp` els
      Lam ai b   ->
        mparens (p > 0) $
        sep [ "λ" <+> prettyHiding (lamArgInfo ai) id (text . absName $ b) <+> "->"
            , nest 2 $ pretty (unAbs b) ]
      Lit l                -> pretty l
      Def q els            -> pretty q `pApp` els
      Con c _ci vs         -> pretty (conName c) `pApp` vs
      Pi a (NoAbs _ b)     -> mparens (p > 0) $
        sep [ pretty (getModality a) <+> prettyPrec 1 (unDom a) <+> "->"
            , nest 2 $ pretty b ]
      Pi a b               -> mparens (p > 0) $
        sep [ pDom (domInfo a) (pretty (getModality a) <+> text (absName b) <+> ":" <+> pretty (unDom a)) <+> "->"
            , nest 2 $ pretty (unAbs b) ]
      Sort s      -> prettyPrec p s
      Level l     -> prettyPrec p l
      MetaV x els -> pretty x `pApp` els
      DontCare v  -> prettyPrec p v

      Dummy kind es -> case kind of
        DummyNamed s  -> parens (text s) `pApp` es
        DummyBrave hd -> pretty hd `pApp` es
    where
      pApp d els = mparens (not (null els) && p > 9) $
                   sep [d, nest 2 $ fsep (map' (prettyPrec 10) els)]

instance Pretty t => Pretty (Abs t) where
  pretty (Abs   x t) = "Abs"   <+> (text x <> ".") <+> pretty t
  pretty (NoAbs x t) = "NoAbs" <+> (text x <> ".") <+> pretty t

instance Pretty t => Pretty (BlockedDepCheck t) where
  pretty (CodomainSortOld s) = "CodomainSortOld" <+> pretty s
  pretty CodomainSortSame    = "CodomainSortSame"

instance (Pretty t, Pretty e) => Pretty (Dom' t e) where
  pretty dom = pLock <+> pTac <+> pDom dom (pretty (getModality dom) <+> pretty (unDom dom))
    where
      pTac | Just t <- domTactic dom = "@" <> parens ("tactic" <+> pretty t)
           | otherwise               = empty
      pLock | IsLock{} <- getLock dom = "@lock"
            | otherwise = empty

pDom :: LensHiding a => a -> Doc -> Doc
pDom i =
  case getHiding i of
    NotHidden  -> parens
    Hidden     -> braces
    Instance{} -> braces . braces

instance Pretty ClauseRecursive where
  pretty = \case
    YesRecursive   -> "+Rec"
    NotRecursive   -> "-Rec"
    MaybeRecursive -> "?Rec"

instance Pretty Clause where
  pretty Clause{clauseTel = tel, namedClausePats = ps, clauseBody = b, clauseType = t} =
    sep [ pretty tel <+> "|-"
        , nest 2 $ sep [ fsep (map' (prettyPrec 10) ps) <+> "="
                       , nest 2 $ pBody b t ] ]
    where
      pBody Nothing _ = "(absurd)"
      pBody (Just b) Nothing  = pretty b
      pBody (Just b) (Just t) = sep [ pretty b <+> ":", nest 2 $ pretty t ]

instance Pretty a => Pretty (Tele (Dom a)) where
  pretty tel = fsep [ pDom a (text x <+> ":" <+> pretty (unDom a)) | (x, a) <- telToList tel ]
    where
      telToList EmptyTel = []
      telToList (ExtendTel a tel) = (absName tel, a) : telToList (unAbs tel)

prettyPrecLevelSucs :: Int -> Integer -> (Int -> Doc) -> Doc
prettyPrecLevelSucs p 0 d = d p
prettyPrecLevelSucs p n d = mparens (p > 9) $ "lsuc" <+> prettyPrecLevelSucs 10 (n - 1) d

instance Pretty Level where
  prettyPrec p (Max n as) =
    case as of
      []  -> prettyN
      [a] | n == 0 -> prettyPrec p a
      _   -> mparens (p > 9) $ List.foldr1 (\a b -> "lub" <+> a <+> b) $
        [ prettyN | n > 0 ] ++! map' (prettyPrec 10) as
    where
      prettyN = prettyPrecLevelSucs p n (const "lzero")

instance Pretty PlusLevel where
  prettyPrec p (Plus n a) = prettyPrecLevelSucs p n $ \p -> prettyPrec p a

instance Pretty Sort where
  prettyPrec p s =
    case s of
      Univ u (ClosedLevel n) -> text $ suffix n $ showUniv u
      Univ u l -> mparens (p > 9) $ text (showUniv u) <+> prettyPrec 10 l
      Inf u n -> text $ suffix n $ showUniv u ++! "ω"
      SizeUniv -> "SizeUniv"
      LockUniv -> "LockUniv"
      LevelUniv -> "LevelUniv"
      IntervalUniv -> "IntervalUniv"
      PiSort c a s1 s2 -> mparens (p > 9) $
        "piSort" <+> pDom (domInfo a) (text (absName s2) <+> ":" <+> pretty (unDom a) <+> ":" <+> pretty s1)
                      <+> parens (pretty (unAbs s2))
      FunSort a b -> mparens (p > 9) $
        "funSort" <+> prettyPrec 10 a <+> prettyPrec 10 b
      UnivSort s -> mparens (p > 9) $ "univSort" <+> prettyPrec 10 s
      MetaS x es -> prettyPrec p $ MetaV x es
      DefS d es  -> prettyPrec p $ Def d es
      DummyS s   -> parens $ text s
   where
     suffix n = applyWhen (n /= 0) (++! show n)

instance Pretty Type where
  prettyPrec p (El _ a) = prettyPrec p a

instance Pretty DBPatVar where
  prettyPrec _ x = text $ patVarNameToString (dbPatVarName x) ++! "@" ++! show (dbPatVarIndex x)

instance Pretty a => Pretty (Pattern' a) where
  prettyPrec n (VarP _o x)   = prettyPrec n x
  prettyPrec _ (DotP _o t)   = "." <> prettyPrec 10 t
  prettyPrec n (ConP c i nps)= mparens (n > 0 && not (null nps)) $
    (lazy <> pretty (conName c)) <+> fsep (map' (prettyPrec 10) ps)
    where ps = map' (fmap namedThing) nps
          lazy | conPLazy i = "~"
               | otherwise  = empty
  prettyPrec n (DefP _o q nps)= mparens (n > 0 && not (null nps)) $
    pretty q <+> fsep (map' (prettyPrec 10) ps)
    where ps = map' (fmap namedThing) nps
  -- -- Version with printing record type:
  -- prettyPrec _ (ConP c i ps) = (if b then braces else parens) $ prTy $
  --   text (show $ conName c) <+> fsep (map (pretty . namedArg) ps)
  --   where
  --     b = maybe False (== ConOSystem) $ conPRecord i
  --     prTy d = caseMaybe (conPType i) d $ \ t -> d  <+> ":" <+> pretty t
  prettyPrec _ (LitP _ l)    = pretty l
  prettyPrec _ (ProjP _o q)  = text ("." ++! prettyShow q)
  prettyPrec n (IApplyP _o _ _ x) = prettyPrec n x
--  prettyPrec n (IApplyP _o u0 u1 x) = text "@[" <> prettyPrec 0 u0 <> text ", " <> prettyPrec 0 u1 <> text "]" <> prettyPrec n x

instance Pretty a => Pretty (Blocked a) where
  pretty = \case
    NotBlocked ReallyNotBlocked a -> pretty a
    NotBlocked nb a -> pretty a <+> ("[ blocked on" <+> pretty nb <+> "]")
    Blocked     b a -> pretty a <+> ("[ stuck on" <+> pretty  b <+> "]")

instance Pretty a => Pretty (NoSubst t a) where
  pretty = pretty . unNoSubst

-----------------------------------------------------------------------------
-- * NFData instances
-----------------------------------------------------------------------------

-- Note: only strict in the shape of the terms.

instance NFData Term where
  rnf = \case
    Var _ es   -> rnf es
    Lam _ b    -> rnf (unAbs b)
    Lit l      -> rnf l
    Def _ es   -> rnf es
    Con _ _ vs -> rnf vs
    Pi a b     -> rnf (unDom a, unAbs b)
    Sort s     -> rnf s
    Level l    -> rnf l
    MetaV _ es -> rnf es
    DontCare v -> rnf v
    Dummy _ es -> rnf es

instance NFData Type where
  rnf (El s v) = rnf (s, v)

instance NFData Sort where
  rnf = \case
    Univ _ l   -> rnf l
    Inf _ _  -> ()
    SizeUniv -> ()
    LockUniv -> ()
    LevelUniv -> ()
    IntervalUniv -> ()
    PiSort a b c d -> rnf (a, b, c, unAbs d)
    FunSort a b -> rnf (a, b)
    UnivSort a -> rnf a
    MetaS _ es -> rnf es
    DefS _ es  -> rnf es
    DummyS _   -> ()

instance NFData Level where
  rnf (Max n as) = rnf (n, as)

instance NFData PlusLevel where
  rnf (Plus n l) = rnf (n, l)

instance NFData e => NFData (Dom e) where
  rnf (Dom a c d e f g) = rnf a `seq` rnf c `seq` rnf d `seq` rnf e `seq` rnf f `seq` rnf g

instance NFData a => NFData (DataOrRecord' a)
instance NFData ConHead
instance NFData a => NFData (Abs a)
instance NFData a => NFData (Tele a)
instance NFData IsFibrant
instance NFData ClauseRecursive
instance NFData Clause
instance NFData PatternInfo
instance NFData PatOrigin
instance NFData x => NFData (Pattern' x)
instance NFData DBPatVar
instance NFData ConPatternInfo
instance NFData LitPatternInfo
instance NFData a => NFData (Substitution' a)
instance NFData DefSing
instance NFData NLPat
instance NFData NLPType
instance NFData NLPSort
instance NFData RewriteHead
instance NFData LocalEquation
instance NFData RewriteRule
instance NFData LocalRewriteOrigin
instance NFData SmartWithRewritePhase
instance NFData RewDom
instance NFData a => NFData (BlockedDepCheck a)
