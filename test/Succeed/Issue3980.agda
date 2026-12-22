-- Andreas, 2026-12-10, issue #3980
-- Report and test case by G. Allais
-- Fixed in 2.9.0

{-# OPTIONS --safe #-}

open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

record R : Set₁ where
  field
    A : Set
    P : A → Set
    F : ∀ a → P a → Nat
open R

test : (m n : Nat) → R
test zero n          .A              = Σ Nat λ _ → Nat
test (suc m) zero    .A              = Nat
test (suc m) (suc n) .A              = Nat
test zero    n       .P (k , l)      = k ≡ l
test (suc m) n       .P              = λ _ → Nat
test zero    n       .F (k , l) refl = 0     -- This clause used to be rejected.
test (suc m) n       .F              = λ _ _ → 1

-- 2.8.0 error was [SplitError.NotADatatype]
-- Cannot split on argument of non-datatype r zero n .P a
-- when checking that the pattern refl has type r zero n .P a

-- Issue #8245 (duplicate) report and test case by Nate Soares

data ⊥ : Set where
record ⊤ : Set where

data _∨_ (A B : Set) : Set where
  inl : A → A ∨ B
  inr : B → A ∨ B

record Thing : Set1 where
  field
    Base : Set
    ExtT : Base → Set
    Ext> : ∀ a → ExtT a → ExtT a → Set
open Thing

data Side : Set where
  bas : Side
  ext : Side

Env : Thing → Side → Set
Env thing bas = ⊤
Env thing ext = thing .Base

adjoin : ∀ thing side → Env thing side → Thing
adjoin thing bas _ .Base                   = thing .Base ∨ ⊤
adjoin thing bas _ .ExtT (inl a)           = thing .ExtT a
adjoin thing bas _ .ExtT (inr _)           = ⊥
adjoin thing bas _ .Ext> (inl a)           = thing .Ext> a
adjoin thing bas _ .Ext> (inr _) ()
adjoin thing ext a .Base                   = thing .Base
adjoin thing ext a .ExtT a'                = (thing .ExtT a) ∨ (a ≡ a')
adjoin thing ext a .Ext> _ (inl x) (inl y) = thing .Ext> a x y
adjoin thing ext a .Ext> _ (inr _) (inl y) = thing .Ext> a y y
adjoin thing ext a .Ext> a' x      (inr y) = ⊥

-- Had same error: [SplitError.NotADatatype]

-- Should succeed
