{-# OPTIONS --allow-unsolved-metas --local-rewriting #-}

open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

{-
Adapted example from https://github.com/agda/agda/issues/3594

Used to fail with:

> error: [MetaCannotDependOn]
> Cannot instantiate the metavariable _A_17 to solution P (_<_ (f y))
> since it contains the variable y
> which is not in scope of the metavariable
> when checking that the expression q y has type _A_17

To avoid throwing an occurs error here, we need to correctly return
'Underapplied' as the reason for not reducing underapplied primops
-}

postulate
  P : (Nat → Bool) → Set

module _ (f : Nat → Nat) (@rewrite rw : ∀ {n} → _<_ (f n) ≡ λ _ → false) where
  postulate
    q : ∀ n → P (_<_ (f n))
    g : ∀ (A : Set) → (∀ (y : Nat) → A) → Nat

  test = g _ (λ y → q y)
