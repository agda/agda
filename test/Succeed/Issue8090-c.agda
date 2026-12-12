{-# OPTIONS --cubical-compatible --erasure #-}

-- Issue #8090: the transport clause for refl generated here used to
-- mention the erased variable x in a position that is not erased.

module Issue8090-c where

data Id {A : Set} : A → A → Set where
  refl : ∀ {x} → Id x x

subst : ∀ {A : Set} (P : A → Set) {@0 x} {y} → Id x y → P x → P y
subst P refl p = p
