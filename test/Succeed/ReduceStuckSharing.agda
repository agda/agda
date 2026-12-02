{-# OPTIONS --safe --without-K #-}
module ReduceStuckSharing where

module Base where
  open import Agda.Builtin.Nat
  open import Agda.Builtin.Equality

  data Vec (A : Set) : Nat → Set where
    [] : Vec A zero
    _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

  data Fin : Nat → Set where
    zero : ∀ {n} → Fin (suc n)
    suc : ∀ {n} → Fin n → Fin (suc n)

  lookup : ∀ {n} → Vec Nat n → Fin n → Nat
  lookup (x ∷ xs) zero = x
  lookup (x ∷ xs) (suc i) = lookup xs i

  _++_ : ∀ {m n} → Vec Nat m → Vec Nat n → Vec Nat (m + n)
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  take : (m : Nat) → ∀ {n} → Vec Nat (m + n) → Vec Nat m
  take zero xs = []
  take (suc m) (x ∷ xs) = x ∷ take m xs

  drop : (m : Nat) → ∀ {n} → Vec Nat (m + n) → Vec Nat n
  drop zero xs = xs
  drop (suc m) (x ∷ xs) = drop m xs

  zip : ∀ {n} → Vec Nat n → Vec Nat n → Vec Nat n
  zip [] [] = []
  zip (x ∷ xs) (y ∷ ys) = (x + y) ∷ zip xs ys

  step : ∀ {n} → Vec Nat (n + n) → Vec Nat (n + n)
  step {n} xs = zip (take n xs) (drop n xs) ++ zip (take n xs) (drop n xs)

  abstract
    Rel : ∀ {n} → Vec Nat n → Vec Nat n → Set
    Rel xs ys = (i : Fin _) → lookup xs i ≡ lookup ys i
    unpack : ∀ {n} {xs ys : Vec Nat n} → Rel xs ys → (i : Fin n) → lookup xs i ≡ lookup ys i
    unpack h i = h i

  unpack-self : ∀ {n} (f : Vec Nat n → Vec Nat n) →
    ((xs : Vec Nat n) → Rel (f xs) xs) →
    (xs : Vec Nat n) (i : Fin n) → lookup (f xs) i ≡ lookup xs i
  unpack-self f h xs i = unpack (h xs) i

open Base
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

repro : ((xs : Vec Nat 2) → Rel (step {1} (step {1} (step {1} (step {1} (step {1} (step {1} (step {1} (step {1} (step {1} (step {1} (step {1} (xs)))))))))))) xs) →
  (xs : Vec Nat 2) (i : Fin 2) → lookup (step {1} (step {1} (step {1} (step {1} (step {1} (step {1} (step {1} (step {1} (step {1} (step {1} (step {1} (xs)))))))))))) i ≡ lookup xs i
repro h xs i = unpack-self {n = 2} (λ ys → step {1} (step {1} (step {1} (step {1} (step {1} (step {1} (step {1} (step {1} (step {1} (step {1} (step {1} (ys)))))))))))) h xs i

example : step {1} (4 ∷ (5 ∷ [])) ≡ (9 ∷ (9 ∷ []))
example = refl
