-- Issue #4985, variant where the wrong solution arrives late.
--
-- The type of @q _@ relates two meta variables, @_h : N → N@ and @_x : _T n@.
-- Agda identifies them while the equation @N → N = _T n@ is still unsolved.
-- Only the next argument, @is@, solves them with a lambda.
-- Then @_T n@ becomes a record type, and eta-expansion at this type
-- must not project from the lambda.

module Issue4985Meta where

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

record Box (A : Set) : Set where
  constructor [_]
  field
    unbox : A

postulate
  N    : Set
  n    : N
  g    : N → N
  Is   : (N → N) → Set
  Path : (N → N) → (A : Set) → A → A → Set

Eq : (N → N) → (A : Set) → A → A → Set
Eq h A = Path h A

postulate
  cong : (h : N → N) (A B : Set) (f : A → B) (x y : A) →
         Eq h A x y → Is h → Eq g B (f x) (f y)
  q    : (h : N → N) → Eq h (N → N) h h
  is   : Is (λ z → n)

test : Eq g (Σ N (λ _ → Box (N → N))) (n , [ g ]) (n , [ g ])
test = cong _ _ (Σ N (λ _ → _)) (_,_ n) _ _ (q _) is

-- Expected error: N → N != Box (N → N)
