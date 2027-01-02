{-# OPTIONS --safe --without-K #-}
module ModuleCopyForwardMetas where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

module Original (n : Nat) where
  f : Nat → Nat
  f x = n + x
  g : .(m : Nat) → Nat → Nat
  g _ x = x

module Copy = Original zero

-- Metavariables are solved by ordinary conversion before the copy is compared.
meta : (x : Nat) → Original.f zero x ≡ Copy.f x
meta x = refl {x = Original.f zero _}

-- Irrelevant arguments do not matter.
irr : .(a b : Nat) (x : Nat) → Original.g zero a x ≡ Copy.g b x
irr a b x = refl
