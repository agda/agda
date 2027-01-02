{-# LANGUAGE NondecreasingIndentation #-}

-- | Pattern matcher used in the reducer for clauses that
--   have not been compiled to case trees yet.

module Agda.TypeChecking.Patterns.Match where

import Prelude hiding (null)

import Control.Monad
import Data.IntMap (IntMap)
import qualified Data.IntMap as IntMap

import Agda.Syntax.Common
import qualified Agda.Syntax.Common.Pretty as P
import Agda.Syntax.Internal
import Agda.Syntax.Internal.Pattern

import Agda.TypeChecking.Reduce
import Agda.TypeChecking.Reduce.Monad
import Agda.TypeChecking.Substitute
import Agda.TypeChecking.Monad
import Agda.TypeChecking.Monad.Builtin (getName', builtinHComp)
import Agda.TypeChecking.Pretty
import Agda.TypeChecking.Records

import Agda.Utils.Empty
import Agda.Utils.Functor (for, ($>), (<&>))
import Agda.Utils.Maybe
import Agda.Utils.Monad ( anyM, or2M)
import Agda.Utils.Null
import Agda.Utils.Singleton
import Agda.Utils.Size
import Agda.Utils.Tuple

import Agda.Utils.Impossible

-- | Result of matching a pattern against a term.
data Match a
  = Yes Simplification (IntMap (Arg a))
      -- ^ Matches with the given substitution for the pattern variables.
  | No MatchPrio
      -- ^ Mismatch where the constructor/literal pattern has the given priority.
  | DontKnow MatchPrio OnlyLazy (Blocked ())
      -- ^ Stuck where the constructor/literal pattern has the given priority.
      -- If matching is inconclusive we also want to know whether it is on a
      -- lazy pattern and whether it is due to a particular meta variable.
  deriving (Show, Functor)

instance Null (Match a) where
  empty = Yes empty empty
  null (Yes simpl as) = null simpl && null as
  null _              = False

instance P.Pretty a => P.Pretty (Match a) where
  pretty (Yes simp xs) = "Yes" P.<+> P.pretty (IntMap.toList xs)
  pretty (No _) = "No"
  pretty (DontKnow _ _ b) = "DontKnow" P.<+> P.pretty b

matchedArgs :: Empty -> Int -> IntMap (Arg a) -> [Arg a]
matchedArgs err n vs = map (fromMaybe (absurd err)) $ matchedArgs' n vs

matchedArgs' :: Int -> IntMap (Arg a) -> [Maybe (Arg a)]
matchedArgs' n vs = map get [0 .. n - 1]
  where
    get k = IntMap.lookup k vs

-- | Builds a proper substitution from an IntMap produced by match(Co)patterns
{-# INLINABLE buildSubstitution #-}
buildSubstitution :: (DeBruijn a)
                  => Impossible -> Int -> IntMap (Arg a) -> Substitution' a
buildSubstitution err n vs = foldr cons idS $ matchedArgs' n vs
  where cons Nothing  = strengthenS' err 1
        cons (Just v) = consS (unArg v)

-- | Combining match results.
-- When combining 'No' and 'DontKnow', the lower priority wins!
-- See issue #3054 / #8559.
instance Semigroup (Match a) where
  m <> m' = case (m, m') of
    -- @NotBlocked (StuckOn e)@ means blocked by a variable.
    -- In this case, no instantiation of meta-variables will make progress.
    (DontKnow p l b , DontKnow p' l' b' ) -> DontKnow (p <> p') (l <> l') (b <> b')
    (DontKnow{}     , Yes{}             ) -> m
    -- Issue #7181: Whatever splitting order we decide on, non-lazy matches will
    -- happen before lazy ones. Hence if one pattern is blocked on a lazy match
    -- and another pattern is negative, it is safe to assume the overall match
    -- is negative.
    (DontKnow p l _ , No p'             ) -> if | OnlyLazy <- l -> m'
                                                | p < p'        -> m
                                                | otherwise     -> m'
    (Yes{}          , DontKnow{}        ) -> m'
    (No p           , DontKnow p' l _   ) -> if | OnlyLazy <- l -> m
                                                | p' < p        -> m'
                                                | otherwise     -> m
    (No p           , No p'             ) -> No (p <> p')
    (No{}           , Yes{}             ) -> m
    (Yes{}          , No{}              ) -> m'
    (Yes s us       , Yes s' vs         ) -> Yes (s <> s') (us <> vs)

instance Monoid (Match a) where
    mempty = empty
    mappend = (<>)

-- | Whether the inconclusive matches are only on lazy patterns.
data OnlyLazy = OnlyLazy | NonLazy
  deriving (Show)

instance Semigroup OnlyLazy where
  NonLazy  <> _        = NonLazy
  _        <> NonLazy  = NonLazy
  OnlyLazy <> OnlyLazy = OnlyLazy

instance Monoid OnlyLazy where
  mempty = OnlyLazy
  mappend = (<>)

-- | Instead of 'zipWithM', we need to use this lazy version
--   of combining pattern matching computations.

-- Andreas, 2014-05-08, see Issue 1124:
--
-- Due to a bug in TypeChecking.Patterns.Match
-- a failed match of (C n b) against (C O unit)
-- turned into (C n unit).
-- This was because all patterns were matched in
-- parallel, and evaluations of successfull matches
-- (and a record constructor like unit can always
-- be successfully matched) were returned, leading
-- to a reassembly of (C n b) as (C n unit) which is
-- illtyped.

-- Now patterns are matched left to right and
-- upon failure, no further matching is performed.

foldMatch
  :: forall m p v . (IsProjP p, MonadMatch m)
  => (p -> v -> m (Match Term, v))
  -> [p] -> [v] -> m (Match Term, [v])
foldMatch match = loop where
  loop :: [p] -> [v] -> m (Match Term, [v])
  loop ps0 vs0 = do
    case (ps0, vs0) of
      ([], []) -> return (empty, [])
      (p : ps, v : vs) -> do
        (r, v') <- match p v
        case r of
          No prio | Just{} <- isProjP p -> return (No prio, v' : vs)
          No _ -> do
            -- Issue 2964: Even when the first pattern doesn't match we should
            -- continue to the next patterns (and potentially block on them)
            -- because the splitting order in the case tree may not be
            -- left-to-right.
            (r', _vs') <- loop ps vs
            -- Issue 2968: do not use vs' here, because it might
            -- contain ill-typed terms due to eta-expansion at wrong
            -- type.
            return (r <> r', v' : vs)
          DontKnow _ OnlyLazy _ -> do
            (r', _vs') <- loop ps vs
            return (r <> r', v' : vs)
          DontKnow prio NonLazy m -> return (DontKnow prio NonLazy m, v' : vs)
          Yes{} -> do
            (r', vs') <- loop ps vs
            return (r <> r', v' : vs')
      _ -> __IMPOSSIBLE__


-- TODO refactor matchPattern* to work with Elim instead.
mergeElim :: Elim -> Arg Term -> Elim
mergeElim Apply{} arg = Apply arg
mergeElim (IApply x y _) arg = IApply x y (unArg arg)
mergeElim Proj{} _ = __IMPOSSIBLE__

mergeElims :: [Elim] -> [Arg Term] -> [Elim]
mergeElims = zipWith mergeElim

type MonadMatch m = PureTCM m

-- | @matchCopatterns ps es@ matches spine @es@ against copattern spine @ps@.
--
--   Returns 'Yes' and a substitution for the pattern variables
--   (in form of IntMap Term) if matching was successful.
--
--   Returns 'No' if there was a constructor or projection mismatch.
--
--   Returns 'DontKnow' if an argument could not be evaluated to
--   constructor form because of a blocking meta variable.
--
--   In any case, also returns spine @es@ in reduced form
--   (with all the weak head reductions performed that were necessary
--   to come to a decision).
{-# INLINABLE matchCopatterns #-}
matchCopatterns :: MonadMatch m
                => [NamedArg DeBruijnPattern]
                -> [Elim]
                -> m (Match Term, [Elim])
matchCopatterns ps vs = do
  traceSDoc "tc.match" 50
    (vcat [ "matchCopatterns"
          , nest 2 $ "ps =" <+> fsep (punctuate comma $ map (prettyTCM . namedArg) ps)
          , nest 2 $ "vs =" <+> fsep (punctuate comma $ map prettyTCM vs)
          ]) $ do
  -- Buggy, see issue 1124:
  -- first mconcat . unzip <$> zipWithM' (matchCopattern . namedArg) ps vs
  foldMatch (matchCopattern . namedArg) ps vs

-- | Match a single copattern.
matchCopattern :: MonadMatch m
               => DeBruijnPattern
               -> Elim
               -> m (Match Term, Elim)
matchCopattern pat@ProjP{} elim@(Proj _ q) = do
  p <- normaliseProjP pat <&> \case
         ProjP _ p -> p
         _         -> __IMPOSSIBLE__
  q       <- getOriginalProjection q
  return $ if p == q then (Yes YesSimplification empty, elim)
                     else (No empty,                    elim)
-- The following two cases are not impossible, see #2964
matchCopattern ProjP{} elim@Apply{}   = return (No empty, elim)
matchCopattern _       elim@Proj{}    = return (No empty, elim)
matchCopattern p       (Apply v) = second Apply <$> matchPattern p v
matchCopattern p       e@(IApply x y r) = second (mergeElim e) <$> matchPattern p (defaultArg r)

{-# SPECIALIZE matchPatterns :: [NamedArg DeBruijnPattern] -> [Arg Term] -> TCM (Match Term, [Arg Term]) #-}
{-# INLINABLE matchPatterns #-}
matchPatterns :: MonadMatch m
              => [NamedArg DeBruijnPattern]
              -> [Arg Term]
              -> m (Match Term, [Arg Term])
matchPatterns ps vs = do
  reportSDoc "tc.match" 20 $
     vcat [ "matchPatterns"
          , nest 2 $ "ps =" <+> prettyTCMPatternList ps
          , nest 2 $ "vs =" <+> fsep (punctuate comma $ map prettyTCM vs)
          ]

  traceSDoc "tc.match" 50
    (vcat [ "matchPatterns"
          , nest 2 $ "ps =" <+> fsep (punctuate comma $ map pretty ps)
          , nest 2 $ "vs =" <+> fsep (punctuate comma $ map pretty vs)
          ]) $ do
  -- Buggy, see issue 1124:
  -- (ms,vs) <- unzip <$> zipWithM' (matchPattern . namedArg) ps vs
  -- return (mconcat ms, vs)
  foldMatch (matchPattern . namedArg) ps vs

-- | Match a single pattern.
{-# INLINABLE matchPattern #-}
matchPattern :: MonadMatch m
             => DeBruijnPattern
             -> Arg Term
             -> m (Match Term, Arg Term)
matchPattern p u = debugMatchPattern $ case (p, u) of
  (ProjP{}, _            ) -> __IMPOSSIBLE__
  (IApplyP _ _ _ x , arg ) -> return (Yes NoSimplification entry, arg)
    where entry = singleton (dbPatVarIndex x, arg)
  (VarP _ x , arg          ) -> return (Yes NoSimplification entry, arg)
    where entry = singleton (dbPatVarIndex x, arg)
  (DotP _ _ , arg@(Arg _ v)) -> return (Yes NoSimplification empty, arg)
  (LitP LitPatternInfo{ litPPrio = prio } l , arg@(Arg _ v)) -> do
    w <- reduceB v
    let arg' = arg $> ignoreBlocking w
    case w of
      NotBlocked _ (Lit l')
          | l == l'   -> return (Yes YesSimplification empty , arg')
          | otherwise -> return (No prio                     , arg')
      Blocked b _     -> return (DontKnow prio NonLazy $ Blocked b ()     , arg')
      NotBlocked r t  -> return (DontKnow prio NonLazy $ NotBlocked r' () , arg')
        where r' = stuckOn (Apply arg') r

  -- Case constructor pattern.
  (ConP c cpi ps, Arg info v) -> do
    let prio = conPPrio cpi
    let lazy = if conPLazy cpi then OnlyLazy else NonLazy
    if not (conPRecord cpi) then fallback c prio lazy ps (Arg info v) else do
    isEtaRecordConstructor (conName c) >>= \case
      Nothing -> fallback c prio lazy ps (Arg info v)
      -- Case: Eta record constructor.
      -- This case is necessary if we want to use the clauses before
      -- record pattern translation (e.g., in type-checking definitions by copatterns).
      Just (_r, def) -> do
        reportSDoc "tc.match" 50 $ vcat
          [ "matchPattern: eta record"
          , nest 2 $ "c  = " <+> prettyTCM c
          , nest 2 $ "ps = " <+> prettyTCMPatternList ps
          , nest 2 $ "v  = " <+> prettyTCM v
          ]
        -- Issue #7266: in case we are brazenly matching potentially ill-typed arguments,
        -- `v` might be an application of a *different* constructor.
        -- In that case we certainly have no match.
        case v of
          Con c' _ _ | c /= c' -> return (No prio, u)
          _ -> do
            let fs = map argFromDom $ _recFields def
            unless (size fs == size ps) __IMPOSSIBLE__
            second (Arg info . Con c (fromConPatternInfo cpi) . map Apply) <$> do
              matchPatterns ps $ for fs $ \ (Arg ai f) -> Arg ai $ v `applyE` [Proj ProjSystem f]
  (DefP o q ps, v) -> do
    let f (Def q' vs) | q == q' = Just (Def q, vs)
        f _                     = Nothing
    fallback' f empty NonLazy ps v
 where
  debugMatchPattern go = do
    reportSDoc "tc.match" 20 $
       vcat [ "matchPattern"
            , nest 2 $ "p =" <+> prettyTCM p
            , nest 2 $ "u =" <+> prettyTCM u
            ]
    reportSDoc "tc.match" 60 $
       vcat [ nest 2 $ "p (raw) =" <+> pretty p
            ]
    (m, t) <- go
    reportSDoc "tc.match" 60 $
      vcat [ nest 2 $ "result = " <+> pretty m ]
    -- reportSDoc "tc.match" 20 $
    --   vcat [ nest 2 $ "result = " <+> prettyTCM m ]
    return (m, t)

    -- Default: not an eta record constructor.
  fallback :: MonadMatch m
           => ConHead -> MatchPrio -> OnlyLazy -> [NamedArg DeBruijnPattern] -> Arg Term -> m (Match Term, Arg Term)
  fallback c prio lazy ps v = do
    let f (Con c' ci' vs) | c == c' = Just (Con c' ci',vs)
        f _                         = Nothing
    fallback' f prio lazy ps v

  -- Regardless of blocking, constructors can be matched on.
  -- Since hcomp clauses are only computed during coverage checking
  -- and clause-based reduction is only used *before* coverage checking,
  -- we do not consider hcomp patterns here (see issue #8700).
  isMatchable :: Blocked Term -> Maybe Term
  isMatchable r =
      case ignoreBlocking r of
        t@Con{} -> Just t
        _       -> Nothing

  -- DefP hcomp and ConP matching.
  fallback' :: MonadMatch m
            => (Term -> Maybe (Elims -> Term , Elims))
            -> MatchPrio
            -> OnlyLazy
            -> [NamedArg DeBruijnPattern]
            -> Arg Term
            -> m (Match Term, Arg Term)
  fallback' mtc prio lazy ps (Arg info v) = do

        w <- reduceB v
        -- Unfold delayed (corecursive) definitions one step. This is
        -- only necessary if c is a coinductive constructor, but
        -- it does not hurt to do it all the time.
{-
        w <- case w of
               NotBlocked r (Def f es) ->   -- Andreas, 2014-06-12 TODO: r == ReallyNotBlocked sufficient?
                 unfoldDefinitionE True reduceB' (Def f []) f es
                   -- reduceB is used here because some constructors
                   -- are actually definitions which need to be
                   -- unfolded (due to open public).
               _ -> return w
-}
        -- Jesper, 23-06-2016: Note that unfoldCorecursion may destroy
        -- constructor forms, so we only call constructorForm after.
        w <- traverse constructorForm =<< case w of
               NotBlocked r u -> liftReduce $ unfoldCorecursion u  -- Andreas, 2014-06-12 TODO: r == ReallyNotBlocked sufficient?
               _ -> return w
        let v = ignoreBlocking w
            arg = Arg info v  -- the reduced argument

        reportSDoc "tc.match" 40 $ vcat
          [ "  v = " <+> prettyTCM v <?> pretty (void w)
          ]

        case w of
          b | Just t <- isMatchable b ->
            case mtc t of
              Just (bld, vs) -> do
                (m, vs1) <- matchPatterns ps (fromMaybe __IMPOSSIBLE__ $ allApplyElims vs)
                return (yesSimplification m, Arg info $ bld (mergeElims vs vs1))
              Nothing
                                    -> return (No prio                               , arg)
          Blocked b _               -> return (DontKnow prio lazy $ Blocked b ()     , arg)
          NotBlocked r _            -> return (DontKnow prio lazy $ NotBlocked r' () , arg)
            where r' = stuckOn (Apply arg) r

yesSimplification :: Match a -> Match a
yesSimplification = \case
  Yes _ vs -> Yes YesSimplification vs
  m -> m

-- Matching patterns against patterns -------------------------------------

-- | Match a single pattern.
matchPatternP :: MonadMatch m
              => DeBruijnPattern
              -> Arg DeBruijnPattern
              -> m (Match DeBruijnPattern)
matchPatternP p (Arg info (DotP _ v)) = do
  (m, arg) <- matchPattern p (Arg info v)
  return $ fmap (DotP defaultPatternInfo) m
matchPatternP p arg@(Arg info q) = do
  let varMatch x = return $ Yes NoSimplification $ singleton (dbPatVarIndex x, arg)
      termMatch  = do
        (m, arg) <- matchPattern p (fmap patternToTerm arg)
        return $ fmap (DotP defaultPatternInfo) m
  case p of
    ProjP{}         -> __IMPOSSIBLE__
    IApplyP _ _ _ x -> varMatch x
    VarP _ x        -> varMatch x
    DotP _ _        -> return $ Yes NoSimplification empty
    LitP{}          -> termMatch -- Literal patterns bind no variables so we can fall back to the Term version.
    DefP{}          -> termMatch

    ConP c cpi ps ->
      case q of
        ConP c' _ qs | c == c'   -> matchPatternsP ps ((map . fmap) namedThing qs)
                     | otherwise -> return $ No (conPPrio cpi)
        LitP{} -> fmap toLitP <$> termMatch
          where toLitP (DotP _ (Lit l)) = litP l   -- All bindings should be to literals
                toLitP _                = __IMPOSSIBLE__
        _      -> termMatch

matchPatternsP :: MonadMatch m
               => [NamedArg DeBruijnPattern]
               -> [Arg DeBruijnPattern]
               -> m (Match DeBruijnPattern)
matchPatternsP ps qs = do
  mconcat <$> zipWithM matchPatternP (map namedArg ps) qs

{-# SPECIALIZE properlyMatching :: Pattern' a -> TCM Bool #-}
-- | Does the pattern perform a match that could fail?
properlyMatching :: HasConstInfo m => Pattern' a -> m Bool
properlyMatching = properlyMatching' True True

properlyMatching' :: HasConstInfo m
  => Bool       -- ^ Should absurd patterns count as proper match?
  -> Bool       -- ^ Should projection patterns count as proper match?
  -> Pattern' a -- ^ The pattern.
  -> m Bool
properlyMatching' absP projP = \case
  p | absP && patternOrigin p == Just PatOAbsurd -> return True
  ConP con ci ps    -- eta record constructors do not count as proper matches themselves
    | conPRecord ci -> (isNothing <$> isEtaRecordConstructor (conName con)) `or2M` anyM (properlyMatching . namedArg) ps
    | otherwise     -> return True
  LitP{}    -> return True
  DefP{}    -> return True
  ProjP{}   -> return projP
  VarP{}    -> return False
  DotP{}    -> return False
  IApplyP{} -> return False
