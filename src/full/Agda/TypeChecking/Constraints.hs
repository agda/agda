{-# OPTIONS_GHC -Wunused-imports #-}

{-# LANGUAGE NondecreasingIndentation #-}

module Agda.TypeChecking.Constraints where

import Prelude hiding (null)

import qualified Data.List as List
import qualified Data.Set as Set

import Agda.Syntax.Common
import Agda.Syntax.Common.Pretty ( prettyShow )
import Agda.Syntax.Internal

import Agda.TypeChecking.Monad
import Agda.TypeChecking.InstanceArguments
import Agda.TypeChecking.Pretty
import Agda.TypeChecking.Reduce
import Agda.TypeChecking.LevelConstraints
import Agda.TypeChecking.SizedTypes
import Agda.TypeChecking.Sort
import Agda.TypeChecking.Warnings

import Agda.TypeChecking.Irrelevance
import {-# SOURCE #-} Agda.TypeChecking.Rules.Application
import {-# SOURCE #-} Agda.TypeChecking.Rules.Data ( checkDataSort )
import {-# SOURCE #-} Agda.TypeChecking.Rules.Def
import {-# SOURCE #-} Agda.TypeChecking.Rules.Term
import {-# SOURCE #-} Agda.TypeChecking.Conversion
import {-# SOURCE #-} Agda.TypeChecking.MetaVars
import {-# SOURCE #-} Agda.TypeChecking.Empty
import {-# SOURCE #-} Agda.TypeChecking.Lock
import {-# SOURCE #-} Agda.TypeChecking.CheckInternal ( checkType )
import {-# SOURCE #-} Agda.TypeChecking.Rewriting

import Agda.Utils.CallStack ( withCurrentCallStack )
import Agda.Utils.List
import qualified Agda.Utils.List1 as List1
import Agda.Utils.Maybe
import Agda.Utils.Monad
import Agda.Utils.Null (unlessNullM)
import qualified Agda.Interaction.Options.ProfileOptions as Profile
import Agda.Utils.Singleton

import Agda.Utils.Impossible
import Agda.Utils.Function (applyUnless)

instance MonadConstraint TCM where
  addConstraint u c = ifImpureConv (addConstraintTCM u c) $ patternViolation u
  addAwakeConstraint u c  = ifImpureConv (addAwakeConstraint' u c) $ patternViolation u

  solveConstraint c = ifImpureConv (solveConstraintTCM c) $
    patternViolation alwaysUnblock -- TODO: does this happen?

  solveSomeAwakeConstraints s f = ifImpureConv (solveSomeAwakeConstraintsTCM s f) $ return ()

  {-# INLINE wakeConstraints #-}
  wakeConstraints w             = ifImpureConv (wakeConstraintsTCM w)  $ return ()

  {-# INLINE stealConstraints #-}
  stealConstraints w            = ifImpureConv (stealConstraintsTCM w) $ return ()

  {-# INLINE modifyConstraints #-}
  modifyConstraints f g = ifImpureConv
    (modifyTC (mapAwakeConstraints f . mapSleepingConstraints g))
    (patternViolation alwaysUnblock) -- TODO: does this happen?


addConstraintTCM :: Blocker -> Constraint -> TCM ()
addConstraintTCM unblock c = do
  pids <- viewTC eActiveProblems
  reportSDoc "tc.constr.add" 20 $ hsep
    [ "adding constraint"
    , prettyTCM . PConstr pids unblock =<< buildClosure c
    , "unblocker: " , prettyTCM unblock
    ]
  -- Jesper, 2022-10-22: We should never block on a meta that is
  -- already solved.
  forM_ (allBlockingMetas unblock) $ \ m ->
    whenM (isInstantiatedMeta m) $ do
      reportSDoc "tc.constr.add" 5 $ "Attempted to block on solved meta" <+> prettyTCM m
      __IMPOSSIBLE__
  -- Need to reduce to reveal possibly blocking metas
  c <- reduce =<< instantiateFull c
  caseMaybeM (simpl c) {-no-} (addConstraint' unblock c) $ {-yes-} \ cs -> do
      reportSDoc "tc.constr.add" 20 $ "  simplified:" <+> prettyList (map prettyTCM cs)
      mapM_ solveConstraint_ cs
  -- The added constraint can cause instance constraints to be solved,
  -- but only the constraints which aren’t blocked on an uninstantiated meta.
  unless (isInstanceConstraint c) $
     wakeConstraints' isWakeableInstanceConstraint
  where
    isWakeableInstanceConstraint :: ProblemConstraint -> WakeUp
    isWakeableInstanceConstraint c =
      case clValue $ theConstraint c of
        FindInstance{}
          | constraintUnblocker c == alwaysUnblock -> WakeUp
        _ -> DontWakeUp Nothing

    isLvl LevelCmp{} = True
    isLvl _          = False

    -- Try to simplify a level constraint
    simpl :: Constraint -> TCM (Maybe [Constraint])
    simpl c
      | isLvl c = do
        -- Get all level constraints.
        lvlcs <- instantiateFull =<< do
          List.filter (isLvl . clValue) . map theConstraint <$> getAllConstraints
        List1.ifNull lvlcs (return Nothing) $ {-else-} \ lvlcs -> do
          reportSDoc "tc.constr.lvl" 40 $ vcat
            [ "simplifying level constraint" <+> prettyTCM c
            , nest 2 $ hang "using" 2 $ prettyTCM lvlcs
            ]
          -- Try to simplify @c@ using the other constraints.
          return $ simplifyLevelConstraint c $ fmap clValue lvlcs
      | otherwise = return Nothing

{-# INLINE wakeConstraintsTCM #-}
wakeConstraintsTCM :: (ProblemConstraint-> WakeUp) -> TCM ()
wakeConstraintsTCM wake = do
  tc <- getTC
  let c = tc ^. stSleepingConstraints
  let (wakeup, sleepin) = partitionEithers' $ map' checkWakeUp c
  reportSLn "tc.constr.wake" 50 $
    "waking up         " ++ show (List.map (Set.toList . constraintProblems) wakeup) ++ "\n" ++
    "  still sleeping: " ++ show (List.map (Set.toList . constraintProblems) sleepin)
  putTC $!
    mapAwakeConstraints (++! wakeup) $ -- TODO: quadratic append!!
      mapSleepingConstraints (const sleepin) tc
  where
    checkWakeUp c = case wake c of
      WakeUp              -> Left c
      DontWakeUp Nothing  -> Right c
      DontWakeUp (Just u) -> Right c{ constraintUnblocker = u }

-- | Add all constraints belonging to the given problem to the current problem(s).
stealConstraintsTCM :: ProblemId -> TCM ()
stealConstraintsTCM pid = do
  current <- viewTC eActiveProblems
  reportSLn "tc.constr.steal" 50 $ "problem " ++ show (Set.toList current) ++ " is stealing problem " ++ show pid ++ "'s constraints!"
  -- Add current to any constraint in pid.
  let rename pc@(PConstr pids u c) | Set.member pid pids = PConstr (Set.union current pids) u c
                                   | otherwise           = pc
  -- We should never steal from an active problem.
  whenM (Set.member pid <$> viewTC eActiveProblems) __IMPOSSIBLE__
  modifyTC $   mapAwakeConstraints    (map' rename)
             . mapSleepingConstraints (map' rename)

{-# SPECIALIZE noConstraints :: TCM a -> TCM a #-}
-- | Error out with @'NonFatalErrors' 'UnsolvedConstraints'@
-- if the computation produced blocking constraints.
--
-- WARNING: this does not mean that the given computation cannot
-- constrain the solution space further.
-- It can well do so, by solving metas.
noConstraints
  :: (MonadConstraint m, MonadWarning m, MonadFresh ProblemId m)
  => m a -> m a
noConstraints = noConstraints' False

-- | As 'noConstraints' but also fail for non-blocking constraints.
reallyNoConstraints
  :: (MonadConstraint m, MonadWarning m, MonadFresh ProblemId m)
  => m a -> m a
reallyNoConstraints = noConstraints' True

-- | Error out with @'NonFatalErrors' 'UnsolvedConstraints'@
--   when given computation produced constraints ('True') or blocking constraints ('False').
noConstraints' ::
     (MonadConstraint m, MonadWarning m, MonadFresh ProblemId m)
  => Bool -> m a -> m a
noConstraints' includingNonBlocking problem = do
  (pid, x) <- newProblem problem
  -- Consider only blocking constraints unless @includingNonBlocking@.
  let isBlocking = isBlockingConstraint . clValue . theConstraint
  cs <- applyUnless includingNonBlocking (List.filter isBlocking) <$> getConstraintsForProblem pid
  List1.unlessNull cs \ cs -> do
    withCurrentCallStack \ loc -> do
      w <- warning'_ loc $ UnsolvedConstraints cs
      typeError' loc $ NonFatalErrors $ singleton w
  return x

-- | Run a computation that should succeeds without constraining
--   the solution space, i.e., not add any information about meta-variables.
nonConstraining ::
  ( MonadConstraint m
  , MonadFresh ProblemId m
  , MonadWarning m
  ) => m a -> m a
nonConstraining = dontAssignMetas . noConstraints

{-# INLINE newProblem #-}
-- | Create a fresh problem for the given action.
newProblem
  :: (MonadFresh ProblemId m, MonadConstraint m)
  => m a -> m (ProblemId, a)
newProblem action = do
  pid <- fresh
  -- Don't get distracted by other constraints while working on the problem
  x <- nowSolvingConstraints $ solvingProblem pid action
  -- Now we can check any woken constraints
  solveAwakeConstraints
  return (pid, x)

{-# INLINE newProblem_ #-}
newProblem_
  :: (MonadFresh ProblemId m, MonadConstraint m)
  => m a -> m ProblemId
newProblem_ action = fst <$> newProblem action

{-# INLINE newProblemDontWake_ #-}
-- | Create a fresh problem for the given action. Don't wake problems after the action finishes.
newProblemDontWake_
  :: (MonadFresh ProblemId m, MonadConstraint m)
  => m a -> m ProblemId
newProblemDontWake_ action = do
  pid <- fresh
  -- Don't get distracted by other constraints while working on the problem
  _ <- nowSolvingConstraints $
         verboseBracket "tc.constr.solve" 50 ("working on problem " ++ show pid) $
           localTC (over eActiveProblems (Set.insert pid)) action
  pure pid

ifNoConstraints :: TCM a -> (a -> TCM b) -> (ProblemId -> a -> TCM b) -> TCM b
ifNoConstraints check ifNo ifCs = do
  (pid, x) <- newProblem check
  ifM (isProblemSolved pid) (ifNo x) (ifCs pid x)

ifNoConstraints_ :: TCM () -> TCM a -> (ProblemId -> TCM a) -> TCM a
ifNoConstraints_ check ifNo ifCs = ifNoConstraints check (const ifNo) (\pid _ -> ifCs pid)

-- | @guardConstraint c blocker@ tries to solve @blocker@ first.
--   If successful without constraints, it moves on to solve @c@, otherwise it
--   adds a @c@ to the constraint pool, blocked by the problem generated by @blocker@.
guardConstraint :: Constraint -> TCM () -> TCM ()
guardConstraint c blocker =
  ifNoConstraints_ blocker (solveConstraint c) (\ pid -> addConstraint (unblockOnProblem pid) c)

whenConstraints :: TCM () -> TCM () -> TCM ()
whenConstraints action handler =
  ifNoConstraints_ action (return ()) $ \pid -> do
    stealConstraints pid
    handler

{-# SPECIALIZE wakeupConstraints :: MetaId -> TCM () #-}
-- | Wake up the constraints depending on the given meta.
wakeupConstraints :: MonadMetaSolver m => MetaId -> m ()
wakeupConstraints x = do
  wakeConstraints' (wakeIfBlockedOnMeta x . constraintUnblocker)
  solveAwakeConstraints

-- | Wake up all constraints not blocked on a problem.
wakeupConstraints_ :: TCM ()
wakeupConstraints_ = do
  wakeConstraints' (wakeup . constraintUnblocker)
  solveAwakeConstraints
  where
    wakeup u | Set.null $ allBlockingProblems u = WakeUp
             | otherwise                        = DontWakeUp Nothing

-- | Solve awake constraints matching the predicate. If the second argument is
--   True solve constraints even if already 'isSolvingConstraints'.
solveSomeAwakeConstraintsTCM :: (ProblemConstraint -> Bool) -> Bool -> TCM ()
solveSomeAwakeConstraintsTCM solveThis force = do
    whenProfile Profile.Constraints $ liftTCM $ tickMax "max-open-constraints" . List.genericLength =<< getAllConstraints
    whenM ((force ||) . not <$> isSolvingConstraints) $ nowSolvingConstraints $ do
     -- solveSizeConstraints -- Andreas, 2012-09-27 attacks size constrs too early
     -- Ulf, 2016-12-06: Don't inherit problems here! Stored constraints
     -- already contain all their dependencies.
     locallyTC eActiveProblems (const Set.empty) solve
  where
    solve = do
      verboseS "tc.constr.solve" 10 do
        unlessNullM getAwakeConstraints \ cs ->
          reportSDoc "tc.constr.solve" 10 $ hsep
            [ "Solving awake constraints.", text . show $ length cs, "remaining."]
      whenJustM (takeAwakeConstraint' solveThis) \ c -> do
        withConstraint solveConstraint c
        solve

solveConstraintTCM :: Constraint -> TCM ()
solveConstraintTCM c = do
    whenProfile Profile.Constraints $ liftTCM $ tick "attempted-constraints"
    verboseBracket "tc.constr.solve" 20 "solving constraint" $ do
      pids <- viewTC eActiveProblems
      reportSDoc "tc.constr.solve.constr" 20 $ text (show $ Set.toList pids) <+> prettyTCM c
      solveConstraint_ c

solveConstraint_ :: Constraint -> TCM ()
solveConstraint_ (ValueCmp cmp a u v)       = compareAs cmp a u v
solveConstraint_ (ValueCmpOnFace cmp p a u v) = compareTermOnFace cmp p a u v
solveConstraint_ (ElimCmp cmp fs a e u v)   = compareElims cmp fs a e u v
solveConstraint_ (SortCmp cmp s1 s2)        = compareSort cmp s1 s2
solveConstraint_ (LevelCmp cmp a b)         = compareLevel cmp a b
solveConstraint_ (TwinCmp a u v)            = compareTwin a u v
solveConstraint_ (IsEmpty r t)              = ensureEmptyType r t
solveConstraint_ (CheckSizeLtSat t)         = checkSizeLtSat t
solveConstraint_ (UnquoteTactic tac hole goal) = unquoteTactic tac hole goal
solveConstraint_ (UnBlock m)                =   -- alwaysUnblock since these have their own unblocking logic (for now)
  ifM (isFrozen m `or2M` (not <$> viewTC eAssignMetas)) (do
        reportSDoc "tc.constr.unblock" 15 $ hsep ["not unblocking", prettyTCM m, "because",
                                                  ifM (isFrozen m) "it's frozen" "meta assignments are turned off"]
        addConstraint alwaysUnblock $ UnBlock m) $ do
    inst <- lookupMetaInstantiation m
    reportSDoc "tc.constr.unblock" 65 $ "unblocking a metavar yields the constraint:" <+> pretty inst
    case inst of
      BlockedConst t -> do
        reportSDoc "tc.constr.blocked" 15 $
          text ("blocked const " ++ prettyShow m ++ " :=") <+> prettyTCM t
        assignTerm m [] t
      PostponedTypeCheckingProblem cl -> enterClosure cl $ \prob -> do
          tel <- getContextTelescope
          v   <- liftTCM $ checkTypeCheckingProblem prob
          assignTerm m (telToArgs tel) v
      -- Andreas, 2009-02-09, the following were IMPOSSIBLE cases
      -- somehow they pop up in the context of sized types
      --
      -- already solved metavariables: should only happen for size
      -- metas (not sure why it does, Andreas?)
      -- Andreas, 2017-07-11:
      -- I think this is because the size solver instantiates
      -- some metas with infinity but does not clean up the UnBlock constraints.
      -- See also issue #2637.
      -- Ulf, 2018-04-30: The size solver shouldn't touch blocked terms! They have
      -- a twin meta that it's safe to solve.
      InstV{} -> __IMPOSSIBLE__
      OpenMeta{} -> __IMPOSSIBLE__
solveConstraint_ (FindInstance _ m cands) = findInstance m cands
solveConstraint_ (ResolveInstanceHead kwr q) = resolveInstanceHead kwr q
solveConstraint_ (CheckFunDef i q cs _err) = withoutCache $
  -- re #3498: checking a fundef would normally be cached, but here it's
  -- happening out of order so it would only corrupt the caching log.
  checkFunDef i q cs
solveConstraint_ (CheckLockedVars a b c d)   = checkLockedVars a b c d
solveConstraint_ (HasBiggerSort a)      = hasBiggerSort a
solveConstraint_ (HasPTSRule a b)       = hasPTSRule a b
solveConstraint_ (CheckDataSort q s)    = checkDataSort q s
solveConstraint_ (CheckMetaInst m)      = checkMetaInst m
solveConstraint_ (CheckType t)          = checkType t
solveConstraint_ (UsableAtModality cc ms mod t) = usableAtModality' ms cc mod t
solveConstraint_ (RewConstraint eq)     = checkRewConstraint eq

checkTypeCheckingProblem :: TypeCheckingProblem -> TCM Term
checkTypeCheckingProblem = \case
  CheckExpr cmp e t              -> checkExpr' cmp e t
  CheckArgs cmp eh hd args t0 t1 k -> checkArguments cmp eh hd args t0 t1 k
  CheckProjAppToKnownPrincipalArg cmp e o ds hd args t k v0 pt patm ->
    checkProjAppToKnownPrincipalArg cmp e o ds hd args t k v0 pt patm
  CheckLambda cmp args body target -> checkPostponedLambda cmp args body target
  DoQuoteTerm cmp et t           -> doQuoteTerm cmp et t
  DisambiguateConstructor bcd k  -> disambiguateConstructor' bcd k

debugConstraints :: TCM ()
debugConstraints = verboseS "tc.constr" 50 $ do
  awake    <- useTC stAwakeConstraints
  sleeping <- useTC stSleepingConstraints
  reportSDoc "tc.constr" 50 $ vcat
    [ "Current constraints"
    , nest 2 $ vcat [ "awake " <+> vcat (map prettyTCM awake)
                    , "asleep" <+> vcat (map prettyTCM sleeping) ] ]

-- Update the blocker after some instantiation or pruning might have happened.
updateBlocker :: (PureTCM m) => Blocker -> m Blocker
updateBlocker = instantiate

{-# INLINE addAndUnblocker #-}
addAndUnblocker :: (PureTCM m, MonadBlock m) => Blocker -> m a -> m a
addAndUnblocker u
  | u == alwaysUnblock = id
  | otherwise          = catchPatternErr $ \ u' -> do
      u <- updateBlocker u
      patternViolation (unblockOnBoth u u')

{-# INLINE addOrUnblocker #-}
addOrUnblocker :: (PureTCM m, MonadBlock m) => Blocker -> m a -> m a
addOrUnblocker u
  | u == neverUnblock = id
  | otherwise         = catchPatternErr $ \ u' -> do
      u <- updateBlocker u
      patternViolation (unblockOnEither u u')

-- Reduce a term and call the continuation. If the continuation is
-- blocked, the whole call is blocked either on what blocked the reduction
-- or on what blocked the continuation (using `blockedOnEither`).
withReduced
  :: (Reduce a, IsMeta a, PureTCM m, MonadBlock m)
  => a -> (a -> m b) -> m b
withReduced a cont = ifBlocked a (\b a' -> addOrUnblocker b $ cont a') (\_ a' -> cont a')
