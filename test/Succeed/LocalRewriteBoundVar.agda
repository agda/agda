{-# OPTIONS --local-rewriting #-}

open import Agda.Builtin.Equality
import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat

{-
Used to fail with:

> error: [UnequalTerms]
> The terms
>   g f y
> and
>   zero
> are not equal at type Nat
> when checking that the expression refl has type g f y ≡ zero

With "-v rewriting.match:20" reporting:

> application at non-pi type (possible non-confluence?)  @7

For this test to work, the type of bound variable head |f| must be in the
correct context in order to apply the |rw₁| rewrite.
-}

module LocalRewriteBoundVar where

module _ (F : Set)
         (@rewrite rw₁ : F ≡ (Nat → Nat))
         (f : F)
         (g : F → Nat → Nat)
         (@rewrite rw₂ : ∀ {y} → g (λ x → f x) y ≡ zero)
         where
  test : ∀ {y} → g (λ x → f x) y ≡ zero
  test = refl
