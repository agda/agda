{-# OPTIONS --safe --without-K #-}
module ModuleCopyForwardUnequal where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
module Original (n : Nat) where
  forwarding : Nat → Nat
  forwarding x = x
module Copy = Original zero
bad : Original.forwarding zero zero ≡ Copy.forwarding (suc zero)
bad = refl
