-- Issue #9032: primFaceForall returns an interval element, not a face.
-- Discarding inconsistent disjuncts such as (x ∧ ~ x) makes its
-- reduction unstable under diagonal substitution y := x and yields an
-- inconsistency under --safe --cubical=no-glue.

{-# OPTIONS --safe --cubical=no-glue #-}
module Issue9032 where

open import Agda.Primitive.Cubical
  renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Cubical.HCompU using (primFaceForall)
open import Agda.Builtin.Unit using (⊤; tt)

F : I → I → I
F x y = primFaceForall (λ i → i ∨ (x ∧ (~ y)))

cover : (x y : I) → IsOne (~ (F x y)) → IsOne ((~ x) ∨ y)
cover x y h = h

data Empty : Set where

boundary : (x : I) → Partial ((~ x) ∨ x) Set
boundary x (x = i0) = ⊤
boundary x (x = i1) = Empty

impossible : Empty
impossible = primTransp (λ x → boundary x (cover x x itIsOne)) i0 tt

-- Expected error: i1 != (~ x) ∨ x of type I
