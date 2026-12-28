-- Issue #3001, reported by Christian Sattler, test case by Jesper Cockx.
--
-- A term whose type is only equal to the expected type once a meta is solved
-- is replaced by a new meta, its twin.
-- The solution of the twin was not compared to the term
-- before the types were equal,
-- even if this comparison was needed to solve the types.

{-# OPTIONS --rewriting #-}

module Issue3001 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat

module Original where

  postulate
    A   : Set
    a   : A
    id  : A → A
    id≡ : id a ≡ a

  data T : A → Set where
    t : (a : A) → T (id a)

  {-# REWRITE id≡ #-}

  unification : t a ≡ t _
  unification = refl

-- Rewriting is not needed, an index that is blocked on a meta is enough.

data Fin : Nat → Set where
  fzero : (n : Nat) → Fin (suc n)
  fsuc  : (n : Nat) → Fin n → Fin (suc n)

data Double : Nat → Set where
  double : (n : Nat) → Double (n + n)

right : double 1 ≡ double _
right = refl

left : double _ ≡ double 1
left = refl

-- Parameters.

data Param (A : Set) : Nat → Set where
  param : A → (n : Nat) → Param A (n + n)

parameter : {A : Set} (x : A) → param x 1 ≡ param _ _
parameter x = refl

-- Forced arguments, and arguments whose type depends on another one.

data Forced : Nat → Nat → Set where
  forced : (n : Nat) (i : Fin n) (m : Nat) → Forced n (m + m)

forcedArgument : forced 1 (fzero 0) 1 ≡ forced _ _ _
forcedArgument = refl

data Dep : Nat → Set where
  dep : (n : Nat) (i : Fin n) → Dep (n + n)

dependent : dep 1 (fzero 0) ≡ dep _ (fzero _)
dependent = refl

-- Nested constructors.

data Nest : Nat → Set where
  nest : (n : Nat) → Double (n + n) → Nest (n + n)

nested : nest 1 (double 1) ≡ nest _ (double _)
nested = refl

-- Metas under a binder.

binder : _≡_ {A = (k : Nat) → Double (k + k)} (λ k → double k) (λ k → double _)
binder = refl

-- The twin is solved in several steps.

postulate
  X     : Set
  steps : (x y : Double 2) → x ≡ y → x ≡ double 1 → X

inSteps : X
inSteps = steps _ (double _) refl refl
