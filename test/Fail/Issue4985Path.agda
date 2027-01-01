{-# OPTIONS --cubical #-}

-- Issue #4985, variant of Issue4985Function with a path type.
--
-- Eta-expansion at the path type must not apply the literal @5@.

module Issue4985Path where

open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma

postulate
  N    : Set
  n    : N
  g    : n ≡ n
  Path : (A : Set) → A → A → Set

Eq : (A : Set) → A → A → Set
Eq A = Path A

postulate
  cong : (A B : Set) (f : A → B) (x y : A) → Eq A x y → Eq B (f x) (f y)
  p    : Eq Nat 5 5

test : Eq (Σ N (λ _ → n ≡ n)) (n , g) (n , g)
test = cong _ (Σ N (λ _ → _)) (_,_ n) _ _ p

-- Expected error: Nat != n ≡ n
