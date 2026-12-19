{-# OPTIONS --cubical #-}
module ModuleCopyForwardCubical where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path using (_≡_)

module Original (n : Nat) where
  p : (x : Nat) → x ≡ x
  p x = λ _ → x
module Copy = Original zero

same : (x : Nat) (i : I) → Original.p zero x i ≡ Copy.p x i
same x i = λ _ → Original.p zero x i
