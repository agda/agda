{-# OPTIONS --smart-with #-}

open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat

variable
  A : Set
  x y : A
  n m : Nat

subst : (P : A → Set) → x ≡ y → P x → P y
subst P refl d = d

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : A → Vec A n → Vec A (suc n)

_++_ : Vec A n → Vec A m → Vec A (n + m)
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

+zero : (n : Nat) → n + zero ≡ n
+zero zero    = refl
+zero (suc n)
  rewrite +zero n
  = refl

++[] : (xs : Vec A n) → subst (Vec A) (+zero n) (xs ++ []) ≡ xs
++[]             []
  = refl
++[] {n = suc n} (x ∷ xs)
  rewrite +zero n
  rewrite ++[] xs
  = refl
