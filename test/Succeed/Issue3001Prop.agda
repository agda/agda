-- Issue #3001: the arguments of a constructor are only compared early
-- if they have to be equal.  This is not the case for proofs and irrelevant arguments.

{-# OPTIONS --prop #-}

module Issue3001Prop where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

data _≡P_ {A : Prop} (x : A) : A → Set where
  refl : x ≡P x

postulate
  X : Set

data P : Nat → Prop where
  c : (n : Nat) → Bool → P (n + n)

postulate
  p : (n : Nat) (x : P 2) → c 1 true ≡P x → n ≡ 1 → X

proof : X
proof = let n : Nat
            n = _
        in  p n (c n false) refl refl

data Q : Nat → Set where
  d : (n : Nat) → .Bool → Q (n + n)

postulate
  q : (n : Nat) (x : Q 2) → d 1 true ≡ x → n ≡ 1 → X

irrelevant : X
irrelevant = let n : Nat
                 n = _
             in  q n (d n false) refl refl
