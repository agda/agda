-- Andreas, 2026-12-30 issue #9047
-- A variant (by Codex GPT-6.3-Astra) not involving inversion.
-- It uses primForce though, so only traces the bug back till 2.5.1.1.

primitive
  primForce : ∀ {a b} {A : Set a} {B : A → Set b} (x : A) → (∀ x → B x) → B x

data Nat : Set where
  zero : Nat
  suc  : (n : Nat) → Nat

data _≡_ {a} {A : Set a} (x : A) : A → Set a where
  refl : x ≡ x

data ⊥ : Set where

record R : Set where
  constructor mk
  field n : Nat

f : R → R
f w = primForce {B = λ _ → R} w λ x → mk (suc (R.n x))

record Bad : Set where
  field
    w : R
    p : w ≡ f w             -- Unsolvable constraint.
    q : w ≡ mk (suc zero)   -- This solves the meta.

bad : Bad
bad = record { w = _ ; p = refl ; q = refl }  -- Meta should not be solved.

-- Forcing w eta-expands it to mk ?n.  Overwriting that solution with
-- mk (suc ?n) lets q solve ?n := zero without function inversion.

-- Expected error: [UnequalTerms]
-- The terms
--   zero
-- and
--   suc zero
-- are not equal at type Nat
-- when checking that the expression refl has type
-- mk (suc zero) ≡ f (mk (suc zero))

absurd : mk (suc zero) ≡ mk (suc (suc zero)) → ⊥
absurd ()

oops : ⊥
oops = absurd (Bad.p bad)
