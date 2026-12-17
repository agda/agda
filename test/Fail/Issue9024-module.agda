{-# OPTIONS --cubical --rewriting #-}

-- Inside M the rewrite rule p applies to  T b,  not to  T b'.
-- Agda used to reduce the body  T b'  of the type line outside the binder.
-- There b' has the index that b has outside the binder, so p fired, and
-- transp over  λ _ → T b'  became the identity.

module Issue9024-module where

open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical renaming (primTransp to transp)

{-# BUILTIN REWRITE _≡_ #-}

postulate T : Bool → Set

module M (b : Bool) where
  postulate p : T b ≡ Bool
  {-# REWRITE p #-}

  module N (b' : Bool) where
    bad : (x : T b') → transp (λ _ → T b') i0 x ≡ x
    bad x = λ _ → x
