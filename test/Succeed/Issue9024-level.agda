{-# OPTIONS --cubical --local-rewriting #-}

-- A local rewrite rule must not change the level at which transp and hcomp
-- at a function type move the domain or the codomain.
--
-- Agda read these levels outside binders that were not in the context: the
-- binder of the type line, and the variable of the function type.  There
-- Lv b'  has the de Bruijn index that  Lv b  has outside them, so the rule
-- Lv b ↦ lzero  fired, and Agda moved the domain or codomain at level lzero.

module Issue9024-level where

open import Agda.Primitive
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical renaming (primTransp to transp; primHComp to hcomp)

{-# BUILTIN REWRITE _≡_ #-}

refl : ∀ {ℓ} {X : Set ℓ} {x : X} → x ≡ x
refl {x = x} = λ _ → x

postulate Lv : Bool → Level

-- transp, the domain: one binder.
module _ (b b' : Bool) (@rewrite p : Lv b ≡ lzero)
         (A : Set (Lv b')) (C : A → Set) (f : (x : A) → C x) (a : A) where

  domain : transp (λ k → (x : A) → C x) i0 f a
         ≡ transp (λ i → C (transp (λ j → A) i a)) i0 (f (transp (λ j → A) i0 a))
  domain = refl

-- transp, the codomain: two binders.
module _ (b c b' : Bool) (@rewrite p : Lv b ≡ lzero)
         (A : Set) (C : A → Set (Lv b')) (f : (x : A) → C x) (a : A) where

  codomain : transp (λ k → (x : A) → C x) i0 f a
           ≡ transp (λ i → C (transp (λ j → A) i a)) i0 (f (transp (λ j → A) i0 a))
  codomain = refl

-- hcomp, the codomain: one binder.
module _ (b b' : Bool) (@rewrite p : Lv b ≡ lzero)
         (A : Set) (C : A → Set (Lv b')) (f : (x : A) → C x) (a : A) where

  hcodomain : hcomp {φ = i0} (λ _ → isOneEmpty) f a ≡ hcomp {φ = i0} (λ _ → isOneEmpty) (f a)
  hcodomain = refl
