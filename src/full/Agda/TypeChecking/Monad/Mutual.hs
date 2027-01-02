{-# OPTIONS_GHC -Wunused-imports #-}

module Agda.TypeChecking.Monad.Mutual where

import Prelude hiding (null)

import Control.Monad (unless)
import qualified Data.Set as Set
import qualified Data.IntMap as IntMap

import Agda.Syntax.Info as Info
import Agda.Syntax.Internal
import Agda.TypeChecking.Monad.Base
import Agda.TypeChecking.Monad.State

import Agda.Utils.Null

noMutualBlock :: TCM a -> TCM a
noMutualBlock = localTC (set eMutualBlock Nothing)

-- | Pass the current mutual block id
--   or create a new mutual block if we are not already inside on.
inMutualBlock :: (MutualId -> TCM a) -> TCM a
inMutualBlock m = do
  mi <- viewTC eMutualBlock
  case mi of
    Nothing -> do
      i <- fresh
      localTC (set eMutualBlock (Just i)) $ m i
    -- Don't create a new mutual block if we're already inside one.
    Just i -> m i

-- | Set the mutual block info for a block if non-existing.

insertMutualBlockInfo :: MutualId -> Info.MutualInfo -> TCM ()
insertMutualBlockInfo (MutualId i) info =
  stMutualBlocks `modifyTCLens` IntMap.alter f (fromIntegral i)
  where
  f Nothing = Just empty{ mutualInfo = info }
  f (Just mb)
    | null (mutualInfo mb) = Just mb{ mutualInfo = info }
    | otherwise  = Just mb

-- | Set the mutual block for a definition.

setMutualBlock :: MutualId -> QName -> TCM ()
setMutualBlock m@(MutualId i) x = do
  stMutualBlocks `modifyTCLens` IntMap.alter f (fromIntegral i)
  stSignature    `modifyTCLens` updateDefinition x \ defn -> defn { defMutual = m }
  where
  f Nothing   = Just empty{ mutualNames = Set.singleton x }
  f (Just mb) = Just mb{ mutualNames = Set.insert x (mutualNames mb) }

-- | Get the current mutual block, if any, otherwise a fresh mutual
-- block is returned.
currentOrFreshMutualBlock :: TCM MutualId
currentOrFreshMutualBlock = maybe fresh return =<< viewTC eMutualBlock

-- | Schedule a check in the context in which the declaration was accepted.
queueIncoherentCheck :: MutualId -> IncoherentCheck -> TCM ()
queueIncoherentCheck (MutualId i) q = do
  check <- buildClosure q
  modifyTCLens' stMutualBlocks $ IntMap.adjust
    (\ mb -> mb{ mutualIncoherentChecks = check : mutualIncoherentChecks mb })
    (fromIntegral i)

-- | Take the checks in declaration order and release their saved contexts.
takeIncoherentChecks :: MutualId -> TCM [Closure IncoherentCheck]
takeIncoherentChecks mid@(MutualId i) = do
  checks <- mutualIncoherentChecks <$> lookupMutualBlock mid
  unless (null checks) $
    modifyTCLens' stMutualBlocks $ IntMap.adjust
      (\ mb -> mb{ mutualIncoherentChecks = [] }) (fromIntegral i)
  pure $ reverse checks

lookupMutualBlock :: ReadTCState tcm => MutualId -> tcm MutualBlock
lookupMutualBlock (MutualId i) =
  IntMap.findWithDefault empty (fromIntegral i) <$> useTC stMutualBlocks
    -- can be empty if we ask for the current mutual block and there is none
