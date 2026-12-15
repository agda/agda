{-# OPTIONS --guardedness #-}

-- Operator parts printed inside expressions should be highlighted
-- with the real name kinds of their operators in the information buffer.

module OperatorNameKinds where

data U : Set where
  u v : U

data _D⟨_⟩_ (x y z : U) : Set where
record _R⟨_⟩_ (x y z : U) : Set where
postulate _P⟨_⟩_ : U → U → U → Set

_F⟨_⟩_ : U → U → U → Set
u F⟨ y ⟩ z = U
v F⟨ y ⟩ z = U

record S : Set where
  coinductive
  constructor _C⟨_⟩_
  field
    left right : U
    tail : S

postulate
  a : U
  s : S
  W : S → Set

goal : (a D⟨ a ⟩ a) → (a R⟨ a ⟩ a) → (a P⟨ a ⟩ a) → (a F⟨ a ⟩ a) → W (a C⟨ a ⟩ s)
goal = ?
