-- Issue #9031: primGlue must require the base type and partial type to
-- live at the same universe level; otherwise gluing over Set at i0
-- embeds Set into Set₀ and yields an inconsistency under --safe --cubical.

{-# OPTIONS --safe --cubical #-}
module Issue9031 where

open import Agda.Primitive.Cubical using (i0; isOneEmpty; Partial)
open import Agda.Builtin.Cubical.Glue using (primGlue; _≃_)

data Empty : Set where

e : Partial i0 (Empty ≃ Set)
e = isOneEmpty {A = λ _ → Empty ≃ Set}

U : Set
U = primGlue Set {φ = i0} (λ _ → Empty) e
