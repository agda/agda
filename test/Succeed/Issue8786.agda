-- Issue #8786, reported by Andreas Abel.
-- Renaming a constructor, field, or pattern synonym to a name of the same sort
-- that is already imported is just overloading, so there should be no
-- ClashesViaRenaming warning.

{-# OPTIONS -Werror #-}

module _ where

-- Constructors

module M where
  open import Agda.Builtin.Nat  public
  open import Agda.Builtin.Bool public

module Constructors where

  open M renaming (false to zero)

  n : Nat
  n = zero

  b : Bool
  b = zero

  not : Bool → Bool
  not zero = true
  not true = zero

-- A module application and a public import.

module N = M renaming (false to zero)

testN : N.Bool
testN = N.zero

module P where
  open M public renaming (false to zero)

testP : P.Bool
testP = P.zero

-- Fields

module Fields where

  module F where
    record R : Set₁ where
      field f : Set
    record S : Set₁ where
      field g : Set
    open R public
    open S public

  open F renaming (g to f)

  test : R → S → Set
  test r s = r .f → s .f

-- Pattern synonyms

module PatternSynonyms where

  module Q where
    data D : Set where
      c : D → D
      d : D
    pattern p = c d
    pattern q = c (c d)

  open Q renaming (q to p)
