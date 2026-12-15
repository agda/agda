-- Path application of transp, hcomp and comp at a PathP type.
-- Checking the side conditions of these primitives turned each IApply
-- after their own arguments into an Apply, so --double-check failed
-- with ShouldBePi.  (Issue3601 hit the same error.)

{-# OPTIONS --cubical --safe #-}

module DoubleCheckCubicalPrimitivePathApplication where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

module _ {A : Set} (x : A) where

  transpPath : I → A
  transpPath i = primTransp (λ _ → x ≡ x) i0 (λ _ → x) i

  hcompPath : I → A
  hcompPath i = primHComp {A = x ≡ x} {φ = i0} (λ _ → isOneEmpty) (λ _ → x) i

  compPath : I → A
  compPath i = primComp (λ _ → x ≡ x) {φ = i0} (λ _ → isOneEmpty) (λ _ → x) i
