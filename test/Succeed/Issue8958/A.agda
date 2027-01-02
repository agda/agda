module Issue8958.A where

open import Issue8958.Base

instance postulate a : C
{-# INCOHERENT a #-}

module First where
  instance postulate first : D
  {-# INCOHERENT first #-}
