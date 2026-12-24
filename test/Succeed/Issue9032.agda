-- Issue #9032: verify that primFaceForall reduction preserves
-- inconsistent disjuncts (such as x ∧ ~ x) and is stable under
-- substitution.

{-# OPTIONS --safe --cubical=no-glue #-}
module Issue9032 where

open import Agda.Primitive.Cubical
  renaming ( primIMin to infixr 20 _∧_
           ; primIMax to infixr 20 _∨_
           ; primINeg to infix  30 ~_
           )
open import Agda.Builtin.Cubical.HCompU using (primFaceForall)

record EqI (x y : I) : Set₁ where
  constructor eqI
  field
    substI : (P : I → Set) → P x → P y

reflI : ∀ {x : I} → EqI x x
reflI = eqI (λ _ a → a)

F : I → I → I
F x y = primFaceForall (λ i → i ∨ (x ∧ ~ y))

offdiag : (x y : I) → EqI (F x y) (x ∧ ~ y)
offdiag x y = reflI

diag : (x : I) → EqI (F x x) (x ∧ ~ x)
diag x = reflI

diagNeg : (x : I) → EqI (~ F x x) (~ x ∨ x)
diagNeg x = reflI

cnfDiag : (x : I) → EqI (primFaceForall (λ i → (i ∨ x) ∧ (~ i ∨ ~ x))) (x ∧ ~ x)
cnfDiag x = reflI

exclBound : EqI (primFaceForall (λ i → i ∨ ~ i)) i0
exclBound = reflI

contraBound : EqI (primFaceForall (λ i → i ∧ ~ i)) i0
contraBound = reflI

neutralConst : (f : I → I) (x : I) → EqI (primFaceForall (λ i → (λ (_ : I) → f x) i)) (f x)
neutralConst f x = reflI

neutralOr : (f : I → I) (x : I) → EqI (primFaceForall (λ i → i ∨ f x)) (f x)
neutralOr f x = reflI

neutralAnd : (f g : I → I) →
  EqI (primFaceForall (λ i → f i ∧ g i))
      (primFaceForall (λ i → f i) ∧ primFaceForall (λ i → g i))
neutralAnd f g = reflI
