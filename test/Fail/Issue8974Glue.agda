-- Issue #8974: at a Glue type, conversion must also compare the terms
-- on the face φ, not only their unglue images.

{-# OPTIONS --cubical --safe #-}
module Issue8974Glue where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.Glue
open import Agda.Builtin.Unit

module _ (T : Set) (e : T ≃ ⊤) (s s′ : T) where

  G : I → Set
  G i = primGlue ⊤ {φ = i} (λ _ → T) (λ _ → e)

  -- Both terms unglue to tt, but at i = i1 they reduce to s and s′.

  same : (i : I) → PathP (λ _ → G i)
    (prim^glue {φ = i} (λ _ → s) tt)
    (prim^glue {φ = i} (λ _ → s′) tt)
  same i = λ _ → prim^glue {φ = i} (λ _ → s) tt

  -- Expected error: s != s′ of type T
