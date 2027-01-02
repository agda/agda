-- Issue #3001: different constructors are not equal,
-- even if the types are not known to be equal yet.

module Issue3001 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

data D : Nat → Set where
  c c' : (n : Nat) → D (n + n)

test : c 1 ≡ c' _
test = refl

-- The error should mention the constructors,
-- instead of only an unsolved constraint for the index.
