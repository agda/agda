{-# OPTIONS --cubical #-}

-- Issue #8090: the clauses generated for transports of constructors
-- of indexed families have to compute.

module Issue8090-b where

open import Agda.Primitive
open import Agda.Primitive.Cubical renaming
  ( primIMax to _∨_ ; primIMin to _∧_ ; primINeg to ~_ ; primTransp to transp )
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat

refl : ∀ {a} {A : Set a} {x : A} → x ≡ x
refl {x = x} _ = x

cong : ∀ {a b} {A : Set a} {B : Set b} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f p i = f (p i)

+-zero : ∀ n → n + 0 ≡ n
+-zero zero    = refl
+-zero (suc n) = cong suc (+-zero n)

data Fin : Nat → Set where
  zero : ∀ {n} → Fin (suc n)
  suc  : ∀ {n} → Fin n → Fin (suc n)

toNat : ∀ {n} → Fin n → Nat
toNat zero    = 0
toNat (suc i) = suc (toNat i)

data Vec (A : Set) : Nat → Set where
  []  : Vec A 0
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

sum : ∀ {n} → Vec Nat n → Nat
sum []       = 0
sum (x ∷ xs) = x + sum xs

-- Two indices, the second depending on the first.
data D : (n : Nat) → Fin n → Set where
  c : ∀ {n} (i : Fin n) → D n i
  d : ∀ {n} {i : Fin n} → D n i → D (suc n) (suc i)

val : ∀ {n} {i : Fin n} → D n i → Nat
val (c i) = toNat i
val (d x) = suc (val x)

-- Arguments depending on the indices before and after the split.
wgt : ∀ {n} {i : Fin n} (v : Vec Nat n) → D n i → (w : Vec Nat n) → Nat
wgt v (c i) w = sum v + toNat i + sum w
wgt v (d x) w = suc (sum v + val x + sum w)

-- Three indices, the last one mentioning a variable which is solved by the first.
data E : (n : Nat) → Fin n → Vec Nat n → Set where
  e₀ : ∀ {n} (i : Fin n) (v : Vec Nat n) → E n i v
  e₁ : ∀ {n} {i : Fin n} {v : Vec Nat n} (k : Nat) → E n i v → E (suc n) (suc i) (k ∷ v)

tot : ∀ {n} {i : Fin n} {v : Vec Nat n} → E n i v → Nat
tot (e₀ i v) = toNat i + sum v
tot (e₁ k x) = k + tot x

-- Mixed directions: an index mentions a constructor argument that is also an index.
data T : Nat → Nat → Set where
  t₀ : ∀ {n} → T n (suc n)
  t₁ : ∀ {n m} → T n m → T (suc n) (suc m)

len : ∀ {n m} → T n m → Nat
len (t₀ {n}) = n
len (t₁ x)   = suc (len x)

two : Fin 3
two = suc (suc zero)

-- Lines in the indices.
p : 3 + 0 ≡ 3
p = +-zero 3

q : (x : Fin (3 + 0)) → PathP (λ i → Fin (p i)) x (transp (λ i → Fin (p i)) i0 x)
q x i = transp (λ j → Fin (p (i ∧ j))) (~ i) x

vs : (x : Vec Nat (3 + 0)) → PathP (λ i → Vec Nat (p i)) x (transp (λ i → Vec Nat (p i)) i0 x)
vs x i = transp (λ j → Vec Nat (p (i ∧ j))) (~ i) x

v₃ : Vec Nat (3 + 0)
v₃ = 1 ∷ (2 ∷ (3 ∷ []))

test₁ : val (transp (λ i → D (p i) (q two i)) i0 (c two)) ≡ 2
test₁ = refl

test₂ : val (transp (λ i → D (p i) (q two i)) i0 (d (d (c zero)))) ≡ 2
test₂ = refl

test₃ : wgt (transp (λ i → Vec Nat (p i)) i0 v₃)
            (transp (λ i → D (p i) (q two i)) i0 (d (c (suc zero))))
            (transp (λ i → Vec Nat (p i)) i0 v₃) ≡ 14
test₃ = refl

test₄ : tot (transp (λ i → E (p i) (q two i) (vs v₃ i)) i0 (e₀ two v₃)) ≡ 8
test₄ = refl

test₅ : tot (transp (λ i → E (p i) (q two i) (vs v₃ i)) i0 (e₁ 1 (e₀ (suc zero) (2 ∷ (3 ∷ []))))) ≡ 7
test₅ = refl

test₆ : len (transp (λ i → T (p i) (suc (p i))) i0 t₀) ≡ 3
test₆ = refl

test₇ : len (transp (λ i → T (p i) (suc (p i))) i0 (t₁ (t₁ (t₁ t₀)))) ≡ 3
test₇ = refl

-- Transporting twice, and composing.
test₈ : val (transp (λ i → D (p (~ i)) (q two (~ i))) i0
              (transp (λ i → D (p i) (q two i)) i0 (c two))) ≡ 2
test₈ = refl

-- An index in the type of the function which is not a variable.
len₀ : ∀ {m} → T 0 m → Nat
len₀ {m} t₀ = m

test₉ : len₀ (transp (λ i → T 0 (suc (+-zero 0 i))) i0 t₀) ≡ 1
test₉ = refl
