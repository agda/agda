-- Issue #3001: the arguments of a constructor are only compared early
-- if they have to be equal.  This is not the case for a forced size.

{-# OPTIONS --sized-types #-}

module Issue3001Sized where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Size

-- D is covariant in the size.

data D : Size → Nat → Set where
  c : (i : Size) (n : Nat) → D i (n + n)

postulate
  X : Set
  p : (n : Nat) (x : D ∞ 2) → c ∞ 1 ≡ x → n ≡ 1 → X

test : (i : Size) → X
test i = let n : Nat
             n = _
         in  p n (c i n) refl refl
