{-# OPTIONS --cubical #-}

-- Agda must not solve a meta of path type with a path lambda
-- whose end points do not match the type of the meta.
--
-- Here, the comparison of the type families of the two PathP types
-- gets stuck on _r i0 = b.  Then compareElims compares the end points
-- _r and λ i → q i at the anti-unified type.  The shortcut for metas
-- solved _r : a ≡ a with λ i → q i : b ≡ a.  After that, _r i0
-- reduced to b, so the stuck comparison also succeeded.
--
-- The same problem made Agda accept a wrong annotation in the cubical
-- library: flipSquareEquiv {a₀₀ = f x} in
-- Cubical.Foundations.Equiv.Properties.

module PathMetaSolutionEndPoints where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

postulate
  A : Set
  a b : A
  q : b ≡ a

-- The type family of F mentions the end points of r.
F : {x y : A} → x ≡ y → Set
F r = PathP (λ i → r i0 ≡ r i1) r r

f : {r : a ≡ a} → F r → Set
f _ = A

test : PathP (λ i → b ≡ a) (λ i → q i) (λ i → q i) → Set
test = f

-- Expected error: [UnequalTerms]
-- The terms a and b are not equal at type A
