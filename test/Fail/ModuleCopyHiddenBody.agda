{-# OPTIONS --safe --without-K #-}
module ModuleCopyHiddenBody where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
module Original (n : Nat) where
  abstract
    f : Nat → Nat
    f x = n + x
module Copy = Original zero
-- The forwarding shortcut must not expose the abstract body.
bad : (x : Nat) → Copy.f x ≡ x
bad x = refl
