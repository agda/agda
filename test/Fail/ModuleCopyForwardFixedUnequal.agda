{-# OPTIONS --without-K #-}
module ModuleCopyForwardFixedUnequal where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
module Original (n : Nat) where
  postulate forwarding : Nat → Nat
module Copy = Original zero
bad : Original.forwarding (suc zero) zero ≡ Copy.forwarding zero
bad = refl
