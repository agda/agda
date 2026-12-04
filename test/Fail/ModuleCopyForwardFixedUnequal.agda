{-# OPTIONS --safe --without-K #-}
module ModuleCopyForwardFixedUnequal where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
module Original (n : Nat) where
  forwarding : Nat → Nat
  forwarding x = n + x
module Copy = Original zero
bad : Original.forwarding (suc zero) zero ≡ Copy.forwarding zero
bad = refl
