{-# OPTIONS --lossy-unification #-}
-- minimized Cubical/CW/Instances/Sn.agda that failed CI on #8985
-- metavariable inference needs to keep reduction progress
module ReductionProgress where

open import Agda.Builtin.Nat renaming (Nat to ℕ; _<_ to _<ᵇ_)
open import Agda.Builtin.Bool
open import Agda.Builtin.Unit renaming (⊤ to Unit)
open import Agda.Builtin.Equality

data ⊥ : Set where

Bool→Type : Bool → Set
Bool→Type true = Unit
Bool→Type false = ⊥

_<ᵗ_ : ℕ → ℕ → Set
n <ᵗ m = Bool→Type (n <ᵇ m)

cong : ∀ {a b} → a ≡ b → suc a ≡ suc b
cong refl = refl

data Trichotomyᵗ (m n : ℕ) : Set where
  lt : m <ᵗ n → Trichotomyᵗ m n
  eq : m ≡ n → Trichotomyᵗ m n
  gt : n <ᵗ m → Trichotomyᵗ m n

Trichotomyᵗ-suc : ∀ {n m} → Trichotomyᵗ n m → Trichotomyᵗ (suc n) (suc m)
Trichotomyᵗ-suc (lt x) = lt x
Trichotomyᵗ-suc (eq x) = eq (cong x)
Trichotomyᵗ-suc (gt x) = gt x

_≟ᵗ_ : ∀ m n → Trichotomyᵗ m n
zero ≟ᵗ zero = eq refl
zero ≟ᵗ suc n = lt tt
suc m ≟ᵗ zero = gt tt
suc m ≟ᵗ suc n = Trichotomyᵗ-suc (m ≟ᵗ n)

module Sgen (n : ℕ) where
  Sfam : (m : ℕ) → Trichotomyᵗ m (suc n) → Set
  Sfam zero p = ⊥
  Sfam (suc m) (lt x) = Unit
  Sfam (suc m) (eq x) = Unit
  Sfam (suc m) (gt x) = Unit

Sn→SfamGen : ∀ {n k : ℕ} (p : Trichotomyᵗ k (suc n))
  → 0 <ᵗ k → Unit → Sgen.Sfam n k p
Sn→SfamGen {n = n} {suc k} (lt x₁) _ x = tt
Sn→SfamGen {n = n} {suc k} (eq x₁) _ x = x
Sn→SfamGen {n = n} {suc k} (gt x₁) _ x = x

module _ (n : ℕ) where
  <ᵗ→0<ᵗ : {n m : ℕ} → n <ᵗ m → 0 <ᵗ m
  <ᵗ→0<ᵗ {n} {suc m} _ = tt

  test : ∀ k → (p : _) → Sgen.Sfam n k p → Unit
  test (suc k) (lt x₁) x = tt
  test (suc k) (eq x₁) x = tt
  test (suc k) (gt x₁) x = test k (k ≟ᵗ suc n) (Sn→SfamGen _ (<ᵗ→0<ᵗ x₁) x)
