{-# OPTIONS --without-K #-}
module ModuleCopyForwardMany where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
module Original (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Nat) where
  forwarding : Nat → Nat
  forwarding zero = p0
  forwarding (suc _) = 1
module Copy = Original zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero
sum : Nat → (Nat → Nat) → Nat
sum zero f = zero
sum (suc n) f = f n + sum n f
postulate
  event : Nat → Nat
  source : sum 4294967296 (λ x → Original.forwarding zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero (event x)) ≡ zero
result : sum 4294967296 (λ x → Copy.forwarding (event x)) ≡ zero
result = source
