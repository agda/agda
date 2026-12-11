{-# OPTIONS --smart-with #-}

open import Agda.Builtin.Equality
import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat
open import Agda.Builtin.String
open import Agda.Builtin.Maybe

foo : (f : String → String) (s : String) → Maybe (f s ≡ "Hello world!")
foo f s with f s
foo f s | "Hello world!" = just refl
foo f s | _              = nothing
