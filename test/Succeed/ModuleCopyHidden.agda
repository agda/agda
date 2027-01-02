{-# OPTIONS --safe --without-K #-}
module ModuleCopyHidden where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
module Original (n : Nat) where
  abstract
    f : Nat → Nat
    f x = n + x
module Copy = Original zero
same : (x : Nat) → Original.f zero x ≡ Copy.f x
same x = refl
