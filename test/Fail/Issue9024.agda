{-# OPTIONS --cubical --local-rewriting #-}

-- The local rewrite rule p is about  T b,  not  T b'.  Agda used to reduce
-- the body  T b'  of the type line outside the binder.  There b' has the
-- index that b has outside the binder, so p fired, and transp over
-- λ _ → T b'  became the identity.  But at b = true and b' = false the
-- rule holds, and transp over A is not the identity, so bad must fail.

module Issue9024 where

open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical renaming (primTransp to transp)

{-# BUILTIN REWRITE _≡_ #-}

postulate A : Set

T : Bool → Set
T true  = Bool
T false = A

module M (b b' : Bool) (@rewrite p : T b ≡ Bool) where
  bad : (x : T b') → transp (λ _ → T b') i0 x ≡ x
  bad x = λ _ → x
