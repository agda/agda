{-# OPTIONS --cubical --rewriting #-}

-- Inside M the rewrite rule p makes  T b  equal to Bool, also under the
-- binder of a type line, so transp over  λ _ → T b  is the identity.
-- Agda used to reduce the body  T b  outside the binder.  There the index
-- of b points elsewhere, so p did not fire, and transp did not compute.

module Issue9024 where

open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical renaming (primTransp to transp)

{-# BUILTIN REWRITE _≡_ #-}

postulate T : Bool → Set

module M (b : Bool) where
  postulate p : T b ≡ Bool
  {-# REWRITE p #-}

  good : (x : T b) → transp (λ _ → T b) i0 x ≡ x
  good x = λ _ → x
