{-# OPTIONS --cubical --rewriting #-}

-- Error WAS:
-- Checking either proof triggered an internal error in doPiKanOp
-- (__IMPOSSIBLE__ in toLevel, Primitive/Cubical.hs:233:27 at f114e5e2f6).
--
-- Expected:
-- Both hcomp-apply and transp-apply should type-check by refl.

module Issue9024-pisort where

open import Agda.Primitive
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical renaming (primTransp to transp; primHComp to hcomp)

{-# BUILTIN REWRITE _≡_ #-}

refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} = λ _ → x

postulate
  g : Bool → Bool
  L : Bool → Bool → Level
  p : ∀ b → g b ≡ true

{-# REWRITE p #-}

postulate
  C : (x y : Bool) → Set (L (g x) (g y))
  f : (x y : Bool) → C x y

-- The rule p reduces L (g x) (g y) to L true true, so the level is
-- independent of y and (y : Bool) → C x y lives in Set (L true true).
--
-- After substituting for x, doPiKanOp used to compute this sort again.
-- This time Agda checked the original level with rewriting disabled.
-- Since g y still contained y, Agda classified the function type as Setω.

hcomp-apply : hcomp {φ = i0} (λ _ → isOneEmpty) f false
            ≡ hcomp {φ = i0} (λ _ → isOneEmpty) (f false)
hcomp-apply = refl

transp-apply : transp (λ _ → (x y : Bool) → C x y) i0 f false
             ≡ transp (λ _ → (y : Bool) → C false y) i0 (f false)
transp-apply = refl
