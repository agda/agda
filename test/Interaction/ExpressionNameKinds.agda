{-# OPTIONS --guardedness #-}

-- Names printed inside expressions should be highlighted
-- with their real name kinds in the information buffer.

module ExpressionNameKinds where

open import Agda.Builtin.Reflection

data D : Set where
record R : Set where
postulate P : Set

record S : Set where
  coinductive
  constructor cons
  field tail : S

goal : D → R → P → S
goal = ?
