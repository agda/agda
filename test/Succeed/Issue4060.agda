{-# OPTIONS --safe --without-K #-}
module Issue4060 where

-- Reduced from https://github.com/agda/agda/issues/4060.
data and {i} (A B : Set i) : Set i where
   pair : A → B → and A B

prj1 : {A B : Set} → and A B → A
prj1 (pair a b) = a

prj2 : {A B : Set} → and A B → B
prj2 (pair a b) = b

data Σ (A : Set) (B : A → Set) : Set where
   _,_ : (a : A) → B a → Σ A B

pj1 : {A : Set} {B : A → Set} → Σ A B → A
pj1 (a , b) = a

pj2 : {A : Set} {B : A → Set} → (z : Σ A B) → B (pj1 z)
pj2 (a , b) = b

data Bool : Set where
  true false : Bool

-- Aczel's V

data V : Set1 where
   sup : (A : Set) → (f : A → V) → V

# : V → Set
# (sup A f) = A

_‣_ : (t : V) → (# t) → V
_‣_ (sup A f) = f

-- equality of set-trees is defined by bismulation

_≐_ : V → V → Set
_≐_ (sup A f) (sup B g) = and ((x : A) → Σ B (λ y → f x ≐ g y))
                              ((y : B) → Σ A (λ x → f x ≐ g y))

refV : {u : V} → u ≐ u
refV {sup A f} = pair (λ x → (x , refV))
                      (λ y → (y , refV))

symV : {u v : V} → u ≐ v → v ≐ u
symV {sup A f} {sup B g} p = pair (λ x → pj1 (prj2 p x) , symV (pj2 (prj2 p x)))
                                  (λ y → pj1 (prj1 p y) , symV (pj2 (prj1 p y)))

traV : {u v z : V} → u ≐ v → v ≐ z → u ≐ z
traV {sup A f} {sup B g} {sup C h} p q = pair (λ x → (pj1 (prj1 q (pj1 (prj1 p x)))) ,
                                                     traV (pj2 (prj1 p x)) (pj2 (prj1 q (pj1 (prj1 p x)))))
                                              (λ y → (pj1 (prj2 p (pj1 (prj2 q y)))) ,
                                                     traV (pj2 (prj2 p (pj1 (prj2 q y)))) (pj2 (prj2 q y)))

-- membership relation defined in terms of equality

_∈_ : (u v : V) → Set
_∈_ u v = Σ (# v) (λ y → u ≐ (v ‣ y))

triv-memV : (A : Set) (f : A → V) (x : A)
          → f x ∈ sup A f
triv-memV A f x = (x , refV)

-- another version of inclusion

_⊆_ : (u v : V) → Set1
_⊆_ u v = (x : V) → x ∈ u → x ∈ v

extensional-eqV : {u v : V} → u ⊆ v → v ⊆ u → u ≐ v
extensional-eqV {sup A f} {sup B g} p q
    = pair (λ x → p (f x) (triv-memV A f x))
           (λ y → (pj1 (q (g y) (triv-memV B g y)) , symV (pj2 (q (g y) (triv-memV B g y)))))

-- unordered and ordered pairs

unord-branch : V → V → Bool → V
unord-branch x y true  = x
unord-branch x y false = y

unord : V → V → V
unord x y = sup Bool (unord-branch x y)

unord-ext-lm : {x y z u : V} → x ≐ z → y ≐ u → (unord x y) ⊆ (unord z u)
unord-ext-lm p q t (true , p') = (true , traV p' p)
unord-ext-lm p q t (false , q') = (false , traV q' q)

unord-ext : {x y z u : V} → x ≐ z → y ≐ u → (unord x y) ≐ (unord z u)
unord-ext p q = extensional-eqV (unord-ext-lm p q)
                                (unord-ext-lm (symV p) (symV q))

pairV-lm1 : {x y : V} → x ∈ (unord y y) → x ≐ y
pairV-lm1 (true , p) = p
pairV-lm1 (false , q) = q

pairV-lm2-L : {x y z : V} → (unord x x) ≐ (unord y z) → (x ≐ y)
pairV-lm2-L p = symV (pairV-lm1 (pj1 (prj1 (symV p) true) , traV refV (pj2 (prj1 (symV p) true))))

data _==_ {i} {A : Set i} (a : A) : A → Set i where
  refl : a == a

-- This is just to fool the syntactic equality checker
id : ∀ {i} {A : Set i} → A → A
id y = y

nest : V → V → V
nest a b = unord (unord (unord (unord (unord (unord (unord (unord (unord (unord (a) b) b) b) b) b) b) b) b) b) b

test : (a b : V) →
  (pairV-lm2-L (unord-ext {x = nest a b} {y = nest a b} {z = nest a b} {u = nest a b} refV refV))
  == (pairV-lm2-L (unord-ext {x = nest a b} {y = nest a b} {z = nest a b} {u = nest a b} refV (id refV)))
test a b = refl
