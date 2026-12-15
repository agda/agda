{-# OPTIONS --safe --without-K #-}
module ModuleCopyForwardProjLike where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record Box : Set where
  constructor box
  field unbox : Nat

module Original (n : Nat) where
  -- Projection-like, and also a record projection copy.
  get : Box → Nat
  get b = Box.unbox b + n

module Copy = Original zero

same : (b : Box) → Original.get zero b ≡ Copy.get b
same b = refl

proj : (b : Box) → Original.get zero b ≡ Box.unbox b + zero
proj b = refl
