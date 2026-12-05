{-# OPTIONS --safe --without-K #-}
module Issue4060Sharing where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data Box : Set where
  box : Nat → Box

unbox : Box → Nat
unbox (box x) = x

twice : Box → Nat
twice b = unbox b + unbox b

f : Nat → Nat
f zero = 1
f (suc n) = twice (box (f n))

example : f 28 ≡ 268435456
example = refl
