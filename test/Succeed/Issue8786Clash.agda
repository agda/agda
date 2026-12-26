-- Issue #8786
-- Renaming a constructor to the name of something that is not a constructor
-- still triggers the ClashesViaRenaming warning.

module _ where

module M where
  open import Agda.Builtin.Nat  public
  open import Agda.Builtin.Bool public

  pattern one = suc zero

-- Constructor and data type

module A = M renaming (false to Nat)

-- Constructor and function

module B = M renaming (false to _+_)

-- Constructor and pattern synonym

module C = M renaming (false to one)
