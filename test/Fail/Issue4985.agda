-- Issue #4985, reported by nad, shrunk by Saizan and Andreas Abel.
--
-- The type of @extFun ...@ is an equation in @KFun f@, but the goal is an
-- equation in @Box (KFun f)@.  Agda solves a meta variable with a function
-- before it knows that the type of the meta variable is @Box (KFun f)@.
-- Eta-expansion at this record type then projected from the function,
-- which was an internal error.

module Issue4985 where

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ

postulate
  Bool       : Set
  true false : Bool
  PathP      : (A : Bool → Set) → A true → A false → Set

_≡_ : {A : Set} → A → A → Set
_≡_ {A = A} = PathP (λ _ → A)

postulate
  cong      : (A B : Set) (f : A → B) (x y : A) → x ≡ y → f x ≡ f y

record Box (A : Set) : Set where
  constructor [_]
  field
    unbox : A

postulate
  Nat   : Set
  suc   : Nat → Nat
  P     : Nat → Set
  step  : ∀ n → P n → P (suc n)
  Kstep : ∀ n (x : P n)
        → _≡_ {A = Σ Nat P} (suc n , step n x) (n , x)

Fun = ∀ n → P n → Bool

KFun : Fun → Set
KFun f = ∀ n x → f (suc n) (step n x) ≡ f n x

mkK : (f : Fun) → KFun f
mkK f n x = cong (Σ Nat P) Bool (λ p → f (fst p) (snd p)) (suc n , step n x) (n , x) (Kstep n x)

to : Fun → Σ Fun λ f → Box (KFun f)
to h = h , [ mkK h ]

postulate
  f         : Fun
  b         : Box (KFun f)
  mk-is-any : ∀ (k : KFun f) n (x : P n) → mkK f n x ≡ k n x
  extFun    : ∀ {k k' : KFun f} → (∀ n x → k n x ≡ k' n x) → k ≡ k'

test : to f ≡ (f , b)
test =
  cong _ (Σ Fun λ f → _) (_,_ f) [ mkK f ] b
    (extFun (mk-is-any _))

-- Expected error: KFun f != Box (KFun f)
