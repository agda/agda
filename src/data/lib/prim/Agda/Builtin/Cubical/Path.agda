{-# OPTIONS --cubical=no-glue --safe --no-sized-types --no-guardedness --no-irrelevance --no-eta-singleton -WnoNoEtaSingletonWithDefinitionalSingletons #-}

module Agda.Builtin.Cubical.Path where

  open import Agda.Primitive.Cubical using (PathP) public


  infix 4 _≡_

  -- We have a variable name in `(λ i → A)` as a hint for case
  -- splitting.
  _≡_ : ∀ {ℓ} {A : Set ℓ} → A → A → Set ℓ
  _≡_ {A = A} = PathP (λ i → A)

  {-# BUILTIN PATH         _≡_     #-}
