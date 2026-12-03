{-# OPTIONS --local-rewriting --prop --show-irrelevant #-}

open import Agda.Builtin.Equality
import Agda.Builtin.Equality.Rewrite

{-
Used to fail with:

> error: [IlltypedRewriteRule]
> Set should be a function type, but it isn't.
> Do you have any non-confluent rewrite rules?
> when checking the parameters of module _

The problem was due to "patternFrom" not handing projection-like applications
correctly.
-}

infix 4 _≡ᴾ_
data _≡ᴾ_ {ℓ} {A : Set ℓ} (x : A) : A → Prop ℓ where
  refl : x ≡ᴾ x

postulate
  ↑≡ : ∀ {ℓ} {A : Set ℓ} (x y : A) → x ≡ᴾ y → x ≡ y

module _ (Ob : Set) (Hom : Ob → Ob → Set)
         (id : ∀ {x} → Hom x x)
         (_⨾_ : ∀ {x y z} → Hom y x → Hom z y → Hom z x)
 where

  record Psh : Set₁ where
    field
      El   : Ob → Set
      _⟨_⟩ : ∀ {W V} → El W → Hom V W → El V
      ⟨id⟩ : ∀ {W} x → x ⟨ id {W} ⟩ ≡ᴾ x

  module _ (Γ : Psh) (X : Set) (open Psh Γ) where
    module _ {W} (ρ : El W) (@rewrite eq : (ρ ⟨ id ⟩) ≡ ρ)
             (@rewrite eq' : ↑≡  (ρ ⟨ id ⟩) ρ (⟨id⟩ ρ) ≡ refl) where
      test : ↑≡  (ρ ⟨ id ⟩) ρ (⟨id⟩ ρ) ≡ refl
      test = refl
