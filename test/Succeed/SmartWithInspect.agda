{-# OPTIONS --smart-with #-}

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Maybe

foo : (f : Nat → Nat) (n : Nat) → Maybe (f n ≡ 0)
foo f n with f n in eq
... | 0 = just eq
... | _ = nothing
