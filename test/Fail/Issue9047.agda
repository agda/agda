-- Andreas, 2026-12-30 issue #9047
-- Report and test case by Nate Soares (slightly altered by me).
-- `etaExpandBlocked` in `compareAtom` loses constraint on meta.

record ⊤ : Set where
data ⊥ : Set where

data _≡_ {A : Set} (a : A) : A → Set where
  refl : a ≡ a

cong : {A B : Set} (f : A → B) {a b : A} → a ≡ b → f a ≡ f b
cong f refl = refl

case_of_ : {A B : Set} (a : A) (f : A → B) → B
case a of f = f a

data Tri : Set where
  zero one two : Tri

record WrappedTri : Set where
  constructor mk
  field tri : Tri

pred0W : Tri → WrappedTri
pred0W zero = mk zero
pred0W one  = mk zero
pred0W two  = mk one

record CannotBeTwo (t : Tri) : Set where
  field
    w : WrappedTri
    p : w ≡ pred0W (WrappedTri.tri w)  -- Unsolvable constraint, gets lost.
    q : w ≡ pred0W t                   -- This constraint solves the meta.

bad : (t : Tri) → CannotBeTwo t
bad t = record{ w = _; p = refl; q = refl }
  -- This meta should not be solved (without error).

-- Expected error: [UnequalTerms]
-- The terms
--   pred0W t .WrappedTri.tri
-- and
--   t
-- are not equal at type Tri
-- when checking that the expression refl has type
-- mk (pred0W t .WrappedTri.tri) ≡ pred0W (pred0W t .WrappedTri.tri)

it : WrappedTri
it = CannotBeTwo.w (bad two)

foo : it ≡ pred0W (WrappedTri.tri it)
foo = CannotBeTwo.p (bad two)

oops : ⊥
oops = case foo of λ()
