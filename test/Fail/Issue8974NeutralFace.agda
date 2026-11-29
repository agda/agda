-- Issue #8974: a face with a disjunct that has no variable to
-- substitute, here f i.  Conversion must end (compare issue #5955)
-- and must not fall back to comparing only the unglue images.

{-# OPTIONS --cubical --safe #-}
module Issue8974NeutralFace where

open import Agda.Primitive.Cubical renaming (primIMax to infixr 20 _∨_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.Glue
open import Agda.Builtin.Unit

module _ (T : Set) (e : T ≃ ⊤) (f : I → I) (s s′ : T) where

  G : I → I → Set
  G i j = primGlue ⊤ {φ = f i ∨ j} (λ _ → T) (λ _ → e)

  same : (i j : I) → PathP (λ _ → G i j)
    (prim^glue {φ = f i ∨ j} (λ _ → s) tt)
    (prim^glue {φ = f i ∨ j} (λ _ → s′) tt)
  same i j = λ _ → prim^glue {φ = f i ∨ j} (λ _ → s) tt

  -- Expected error: s != s′ of type T
