{-# OPTIONS --without-K #-}
module ModuleCopyForwardManyElims where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
module Original (parameter : Nat) where
  forwarding : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  forwarding a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 n = n
module Copy = Original zero
sum : Nat → (Nat → Nat) → Nat
sum zero f = zero
sum (suc n) f = f n + sum n f
postulate
  event : Nat → Nat
  source : sum 4294967296 (λ x → Original.forwarding zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero (event x)) ≡ zero
result : sum 4294967296 (λ x → Copy.forwarding zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero (event x)) ≡ zero
result = source
