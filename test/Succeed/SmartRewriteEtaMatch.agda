{-# OPTIONS --smart-with #-}

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Sigma

test : ∀ {z₁ z₂ z₃} (z : Σ Nat (λ _ → Nat)) (x y : Nat) (p : z .fst ≡ x)
     → z₁ ≡ z₃ → z ≡ (z₁ , z₂) → x ≡ z₃
test z x y p q r
  rewrite p
  with refl ← r
  = q

test' : ∀ {z₁ z₂ z₃} (z : Σ Nat (λ _ → Nat)) (x y : Nat) (p : x ≡ z .fst)
     → z₁ ≡ z₃ → z ≡ (z₁ , z₂) → x ≡ z₃
test' z x y p q r
  rewrite p
  with refl ← r
  = q
