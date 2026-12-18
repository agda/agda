{-# OPTIONS --smart-with --cubical-compatible #-}

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

data IsTrue : Bool → Set where
  is-true : IsTrue true

foo : (b : Bool) → IsTrue b → b ≡ true
foo b p with is-true ← p = refl

bar : IsTrue true → Bool
bar p with is-true ← p = true
