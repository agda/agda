{-# OPTIONS --safe --without-K #-}
module IrrelevantMetaProgress where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<ᵗ_ : Nat → Nat → Set
m <ᵗ n = suc m ≤ n

s≤s⁻¹ : ∀ {m n} → suc m ≤ suc n → m ≤ n
s≤s⁻¹ (s≤s p) = p

data Fin : Nat → Set where
  zero : ∀ {n} → Fin (suc n)
  suc : ∀ {n} → Fin n → Fin (suc n)

toℕ : ∀ {n} → Fin n → Nat
toℕ zero = zero
toℕ (suc i) = suc (toℕ i)

lower : ∀ {m n} (i : Fin m) → .(toℕ i <ᵗ n) → Fin n
lower {n = suc n} zero p = zero
lower {n = suc n} (suc i) p = suc (lower i (s≤s⁻¹ p))

suc-injective : ∀ {n} {i j : Fin n} → suc i ≡ suc j → i ≡ j
suc-injective refl = refl

cong-suc : ∀ {n} {i j : Fin n} → i ≡ j → suc i ≡ suc j
cong-suc refl = refl

lower-injective : ∀ {m n} (i j : Fin m)
  .{i<n : toℕ i <ᵗ n} .{j<n : toℕ j <ᵗ n} →
  lower i i<n ≡ lower j j<n → i ≡ j
lower-injective {n = suc n} zero zero eq = refl
lower-injective {n = suc n} (suc i) (suc j) eq =
  cong-suc (lower-injective i j (suc-injective eq))
