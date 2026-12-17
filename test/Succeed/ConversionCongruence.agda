{-# OPTIONS --safe --without-K #-}
module ConversionCongruence where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

-- Equal applications can be compared through the function's arguments.
id : ∀ {A : Set} → A → A
id x = x

succ : Nat → Nat
succ n = suc n

congruent : ∀ n → succ (id n) ≡ succ n
congruent n = refl

-- A failed argument comparison must fall back to reducing the function.
constant : Bool → Nat
constant true  = zero
constant false = zero

fallback : constant true ≡ constant false
fallback = refl

-- Pure speculation cannot discharge a comparison that must solve a meta.
choose : ∀ {n : Nat} → n ≡ n
choose = refl

infer : (n : Nat) → n ≡ n
infer n = choose
