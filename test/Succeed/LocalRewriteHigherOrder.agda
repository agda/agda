{-# OPTIONS --local-rewriting #-}

open import Agda.Builtin.Equality
import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat

{-
Used to fail with:

> error: [UnequalTerms]
> The terms
>   f (λ x → g x)
> and
>   zero
> are not equal at type Nat
> when checking that the expression refl has type f (λ x → g x) ≡ 0

The problem was due to the "MonadAddContext ReduceM" instance not updating
the local rewrite rule heads in "updateContext".
-}

module LocalRewriteHigherOrder where

module _ (F : Set)
         (f : F → Nat)
         (g : F)
         (@rewrite rw1 : F ≡ (Nat → Nat))
         (@rewrite rw2 : f (λ x → g x) ≡ 0) where
  test : f (λ x → g x) ≡ 0
  test = refl
