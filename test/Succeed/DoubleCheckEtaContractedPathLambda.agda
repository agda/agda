-- A path with an ordinary application in its body must survive eta-contraction.
-- Regression cases from #8964.

{-# OPTIONS --cubical --double-check #-}

module DoubleCheckEtaContractedPathLambda where

open import Agda.Primitive using (Level)
open import Agda.Primitive.Cubical renaming (primTransp to transp)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool using (true)

variable
  ℓ : Level

transport : {A B : Set ℓ} → A ≡ B → A → B
transport p a = transp (λ i → p i) i0 a

postulate
  toPathP : {A : I → Set ℓ} {x : A i0} {y : A i1}
          → transport (λ i → A i) x ≡ y → PathP A x y

isProp : Set ℓ → Set ℓ
isProp A = (x y : A) → x ≡ y

isProp→PathP : {B : I → Set ℓ} → ((i : I) → isProp (B i))
             → (b0 : B i0) (b1 : B i1)
             → PathP B b0 b1
isProp→PathP hB b0 b1 = toPathP (hB _ _ _)

postulate
  P  : {A B : Set} {f g : A → B} → ((x : A) → f x ≡ g x) → Set
  mk : {A B : Set} {f g : A → B} (H : (x : A) → f x ≡ g x) → P H

test₁ : {A B : Set} (h : A → I → B)
      → P {f = λ x → h x i0} {g = λ x → h x i1} (λ x i → h x i)
test₁ h = mk _

Square : {A : Set ℓ} {a₀₀ a₀₁ : A} (a₀₋ : a₀₀ ≡ a₀₁)
         {a₁₀ a₁₁ : A} (a₁₋ : a₁₀ ≡ a₁₁)
         (a₋₀ : a₀₀ ≡ a₁₀) (a₋₁ : a₀₁ ≡ a₁₁) → Set ℓ
Square a₀₋ a₁₋ a₋₀ a₋₁ = PathP (λ i → a₋₀ i ≡ a₋₁ i) a₀₋ a₁₋

cube-comp₋₀₋ : {A : Set ℓ} (c : I → I → I → A) {a' : Square _ _ _ _}
             → (λ i i₁ → c i i0 i₁) ≡ a' → I → I → I → A
cube-comp₋₀₋ c p i j k =
  primHComp (λ l → λ { (j = i0) → p l i k
                     ; (j = i1) → c i i1 k })
            (c i j k)

cube-comp₀₋₋ : {A : Set ℓ} (c : I → I → I → A) {a' : Square _ _ _ _}
             → (λ i i₁ → c i0 i i₁) ≡ a' → I → I → I → A
cube-comp₀₋₋ c p i j k =
  primHComp (λ l → λ { (i = i0) → p l j k
                     ; (i = i1) → c i1 j k })
            (c i j k)

postulate
  Box  : {X : Set} → X → Set
  wrap : {X : Set} (x : X) → Box x

test₄ : {A B : Set} (h : A → I → B)
      → Box {X = P {f = λ x → h x i0} {g = λ x → h x i1} (λ x i → h x i)}
            (mk (λ x i → h x i))
test₄ h = wrap _

-- Normalizing the type of the with-function underapplies the compiled clause.
clause-path : {A : Set} (f : I → A) → f i0 ≡ f i1
clause-path f i = f i

postulate
  Q : {A : Set} {x y : A} → x ≡ y → Set

use-clause : {A : Set} (f : I → A) → Q (clause-path f) → Q (clause-path f)
use-clause f q with true
... | _ = q
