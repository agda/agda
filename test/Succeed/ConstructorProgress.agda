-- Example for failed attempt to fix #4060
-- reducing first occurrence of a shared argument should also
-- ensure that reduction in its second occurrence
module ConstructorProgress where
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.String
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit

postulate wrap : Bool → Set
choose : Bool → Bool
choose true = false
choose false = true
f′ : Bool → Bool → Set
f′ true y = wrap y
f′ false y = wrap y
f : Bool → Set
f x = f′ x x

macro
  inspect : Term → TC ⊤
  inspect goal = bindTC (reduce (def (quote f) (arg (arg-info visible (modality relevant quantity-ω)) (def (quote choose) (arg (arg-info visible (modality relevant quantity-ω)) (con (quote false) []) ∷ [])) ∷ []))) λ where
    (def _ (arg _ (con _ []) ∷ [])) → unify goal (con (quote tt) [])
    t → typeError (strErr "Lost constructor reduction: " ∷ termErr t ∷ [])

example : ⊤
example = inspect
