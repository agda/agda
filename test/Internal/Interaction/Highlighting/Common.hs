{-# LANGUAGE TemplateHaskell #-}

module Internal.Interaction.Highlighting.Common ( tests ) where

import Agda.Interaction.Highlighting.Common ( toAtoms )
import Agda.Interaction.Highlighting.Precise

import qualified Data.Text as Text

import Internal.Helpers

------------------------------------------------------------------------
-- toAtoms

-- | 'toAtoms' keeps the casing of a 'URL' payload.

prop_toAtoms_URL_preserves_case :: Property
prop_toAtoms_URL_preserves_case = once $
  toAtoms (mempty { aspect = Just (URL (Text.pack url)) })
    === ["url " ++ show url]
  where
  url = "https://example.org/CaseSensitive?Key=Value#Section"

------------------------------------------------------------------------
-- * All tests
------------------------------------------------------------------------

-- Template Haskell hack to make the following $allProperties work
-- under ghc-7.8.
return [] -- KEEP!

-- | All tests as collected by 'allProperties'.
-- Using 'allProperties' is convenient and superior to the manual
-- enumeration of tests, since the name of the property is added
-- automatically.

tests :: TestTree
tests = testProperties "Internal.Interaction.Highlighting.Common" $allProperties
