-- Issue #8974: at an hcomp in the universe, conversion must also compare
-- the terms on the face φ, not only their unglueU images.

{-# OPTIONS --cubical --safe #-}
module Issue8974HCompU where

open import Agda.Primitive.Cubical
  renaming (primIMax to infixr 20 _∨_; primINeg to infix 30 ~_; primHComp to hcomp)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.Glue
open Helpers
open import Agda.Builtin.Cubical.Sub using (inS)
open import Agda.Builtin.Cubical.HCompU
open import Agda.Builtin.Sigma

record ⊤₁ : Set₁ where
  constructor tt₁

idE : ⊤₁ ≃ ⊤₁
idE .fst x = x
idE .snd .equiv-proof y =
  (y , refl) , λ z i → z .snd (~ i) , λ j → z .snd (~ i ∨ j)

module _ (T : Set₁) (e : T ≃ ⊤₁) (s s′ : T) where
  L : I → Set₁
  L j = primGlue ⊤₁ {φ = j ∨ ~ j}
    (λ { (j = i0) → ⊤₁ ; (j = i1) → T })
    (λ { (j = i0) → idE ; (j = i1) → e })

  H : I → Set₁
  H i = hcomp {φ = i} (λ j _ → L j) ⊤₁

  same : (i : I) → PathP (λ _ → H i)
    (prim^glueU {φ = i} {T = λ j _ → L j} {A = inS ⊤₁} (λ _ → s) tt₁)
    (prim^glueU {φ = i} {T = λ j _ → L j} {A = inS ⊤₁} (λ _ → s′) tt₁)
  same i = refl

  -- Expected error: s != s′ of type T
