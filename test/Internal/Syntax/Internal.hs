{-# LANGUAGE TemplateHaskell #-}

module Internal.Syntax.Internal ( tests ) where

import Control.Exception (evaluate, try)
import Data.Either (isLeft)

import Agda.Syntax.Common
import Agda.Syntax.Internal
import Agda.Syntax.Position (noRange)
import Agda.TypeChecking.CompiledClause (pattern Done)
import Agda.TypeChecking.CompiledClause.Compile (Cl(..), compile, ensureNPatterns)
import Agda.TypeChecking.Monad
  ( Comparison(CmpEq), Frozen(Instantiable), Instantiation(..), Judgement(HasType)
  , MetaInstantiation(InstV), createMetaInfo, liftReduce, newMetaTCM'
  , normalMetaPriority, runTCMTop
  )
import Agda.TypeChecking.Reduce (instantiate)
import Agda.TypeChecking.Reduce.Fast (fastReduce)
import Agda.TypeChecking.Substitute
import Agda.Utils.Impossible (Impossible)
import Agda.Utils.Permutation (idP)

import Internal.Helpers
import Internal.Syntax.Common ()
import Internal.Syntax.Abstract.Name ()

------------------------------------------------------------------------
-- Instances

instance Arbitrary NotBlocked where
  arbitrary = oneof
    [ pure Underapplied
    , pure AbsurdMatch
    , MissingClauses <$> arbitrary
    , pure ReallyNotBlocked
    -- , StuckOn Elim  -- TODO
    ]

instance Arbitrary (Blocked ()) where
  arbitrary = do
    m  <- arbitrary
    bs <- arbitrary
    elements [ blocked_ m, NotBlocked bs () ]

------------------------------------------------------------------------------
-- Properties

-- | 'NotBlocked' is a monoid.
prop_monoid_NotBlocked :: Property3 NotBlocked
prop_monoid_NotBlocked = isMonoid

-- | 'Blocked_' is a monoid.
prop_monoid_Blocked_ :: Property3 Blocked_
prop_monoid_Blocked_ = isMonoid

prop_mkPathLam_checksArgInfo :: Property
prop_mkPathLam_checksArgInfo = once $ ioProperty $ do
  let body = Abs "i" (var 0)
      explicitDefault = setQuantity (Quantityω (Qω noRange)) defaultArgInfo
  result <- try (evaluate (mkPathLam defaultIrrelevantArgInfo body)) :: IO (Either Impossible Term)
  pure $ conjoin
    [ counterexample "non-default info was accepted" $ isLeft result
    , mkPathLam explicitDefault body === ILam body
    ]

prop_lamView_preservesPathBinders :: Property
prop_lamView_preservesPathBinders = once $
  uncurry unlamView (lamView term) === term
  where
    term = Lam (PiLam defaultArgInfo) $ Abs "x" $ ILam $ Abs "i" $ var 1

prop_compiledEtaExpansion_preservesPathBinder :: Property
prop_compiledEtaExpansion_preservesPathBinder = once $
  case compile [ensureNPatterns 1 [pathPattern] clause] of
    Done _ _ binders body -> unlamView binders body === path
    other -> counterexample (show other) False
  where
    path = ILam (Abs "i" (var 0))
    pathPattern = defaultArg (IApplyP defaultPatternInfo (var 0) (var 0) "i")
    clause = Cl 0 NotRecursive [] (Just path)

prop_underappliedMeta_preservesPathBinder :: Property
prop_underappliedMeta_preservesPathBinder = once $ ioProperty $ do
  let solution = Instantiation [piLamBinder (defaultArg "x"), LamBinder PathLam "i"] (var 1)
      path = ILam (Abs "i" (var 1))
  result <- runTCMTop $ do
    info <- createMetaInfo
    meta <- newMetaTCM' (InstV solution) Instantiable info normalMetaPriority (idP 2)
              (HasType () CmpEq (sort (mkType 0)))
    let application = MetaV meta [Apply (defaultArg (var 0))]
    (,) <$> instantiate application <*> (ignoreBlocking <$> liftReduce (fastReduce application))
  pure $ case result of
    Left err -> counterexample (show err) False
    Right terms -> terms === (path, path)

------------------------------------------------------------------------
-- * All tests
------------------------------------------------------------------------

-- Template Haskell hack to make the following $allProperties work
-- under ghc-7.8.
return [] -- KEEP!

-- | All tests as collected by 'allProperties'.
--
-- Using 'allProperties' is convenient and superior to the manual
-- enumeration of tests, since the name of the property is added
-- automatically.

tests :: TestTree
tests = testProperties "Internal.Syntax.Internal" $allProperties
