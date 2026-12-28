-- Issue #3001: a term must not be used as a solution at a wrong type.
-- Here, the types of y and nil are only known to be different at the end.
-- The error should not mention y = nil, since this is ill-typed.

module Issue3001IllTyped where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

data K : Set where
  r g b : K

h : K → Nat
h r = 0
h b = 0
h g = 1

data Vec : Nat → Set where
  nil  : Vec 0
  cons : Vec 1

foo : (k : K) → Vec (h k) → Nat
foo r nil  = 0
foo b nil  = 0
foo g cons = 0

postulate
  X : Set
  p : (k : K) (y y' : Vec (h k)) → y ≡ y' → foo k y ≡ 0 → k ≡ g → X

test : X
test = p _ _ nil refl refl refl
