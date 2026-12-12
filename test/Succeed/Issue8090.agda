{-# OPTIONS --cubical-compatible --safe #-}

-- Issue #8090: the transport clauses generated for a match on an
-- indexed family were exponential in the number of indices.
-- The function f below used to need minutes and gigabytes.

module Issue8090 where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data P : Nat → Set where
  p : ∀ {n} → P n

data Q : (n : Nat) → P n → Set where
  q : ∀ {n} {x : P n} → Q n x

-- Indices that depend on each other.

data D : (n : Nat)
         (x₁ : P n) (y₁ : Q n x₁) (x₂ : P n) (y₂ : Q n x₂)
         (x₃ : P n) (y₃ : Q n x₃) (x₄ : P n) (y₄ : Q n x₄)
         (x₅ : P n) (y₅ : Q n x₅) (x₆ : P n) (y₆ : Q n x₆) → Set where
  c : ∀ {n x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ x₅ y₅ x₆ y₆} →
      D n x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ x₅ y₅ x₆ y₆
  d : ∀ {n x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ x₅ y₅ x₆ y₆} →
      D n x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ x₅ y₅ x₆ y₆ →
      D n x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ x₅ y₅ x₆ y₆

f : ∀ {n x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ x₅ y₅ x₆ y₆} →
    D n x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ x₅ y₅ x₆ y₆ → Nat
f c     = zero
f (d x) = suc (f x)

-- Repeated variables and constructor arguments under constructors.

data E : (n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀ n₁₁ n₁₂ : Nat) → Set where
  e₀ : ∀ {n} → E n (suc n) n (suc n) n (suc n) n (suc n) n (suc n) n (suc n)
  e₁ : ∀ {n m} →
       E n m n m n m n m n m n m →
       E (suc n) (suc m) m n (suc n) (suc m) m n (suc n) (suc m) m n

g : ∀ {n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀ n₁₁ n₁₂} →
    E n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀ n₁₁ n₁₂ → Nat
g e₀     = zero
g (e₁ x) = suc (g x)
