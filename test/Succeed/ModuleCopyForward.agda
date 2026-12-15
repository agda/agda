{-# OPTIONS --without-K #-}
module ModuleCopyForward where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

module Weights (parameter : Nat) where
  indicator : Nat → Nat
  indicator zero = parameter
  indicator (suc _) = 1

module Counting where
  open Weights zero public

sum : Nat → (Nat → Nat) → Nat
sum zero f = zero
sum (suc n) f = f n + sum n f

postulate event : Nat → Nat

module Source where
  Transferred : Set
  Transferred = sum 4294967296 (λ s → Weights.indicator zero (event s)) ≤ zero
  postulate transfer : Transferred

open Counting using (indicator)

repro : sum 4294967296 (λ s → indicator (event s)) ≤ zero
repro = Source.transfer
