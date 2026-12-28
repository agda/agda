-- Issue #4985, variant with a function type instead of a record type.
--
-- Agda solves @_x : _T n@ with the literal @5@ while the equation
-- @Nat = _T n@ is still unsolved.  Then @_T n@ becomes a function type,
-- and eta-expansion at this type must not apply the literal.

module Issue4985Function where

open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma

postulate
  N    : Set
  n    : N
  g    : N → N
  Path : (A : Set) → A → A → Set

Eq : (A : Set) → A → A → Set
Eq A = Path A

postulate
  cong : (A B : Set) (f : A → B) (x y : A) → Eq A x y → Eq B (f x) (f y)
  p    : Eq Nat 5 5

test : Eq (Σ N (λ _ → N → N)) (n , g) (n , g)
test = cong _ (Σ N (λ _ → _)) (_,_ n) _ _ p

-- Expected error: Nat != N → N
