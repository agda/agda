module Issue8958.B where

open import Issue8958.Base

instance postulate b : C
{-# INCOHERENT b #-}

module Reexport where
  module Second where
    instance postulate second : D
    {-# INCOHERENT second #-}

open Reexport public using (module Second)
