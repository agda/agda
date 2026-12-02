{-# OPTIONS --local-rewriting #-}

open import Agda.Builtin.Equality
import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat

module LocalRewriteHigherOrder where

module _ (F : Set)
         (f : F → Nat)
         (g : F)
         (@rewrite rw1 : F ≡ (Nat → Nat))
         (@rewrite rw2 : f (λ x → g x) ≡ 0) where
  test : f (λ x → g x) ≡ 0
  test = refl
