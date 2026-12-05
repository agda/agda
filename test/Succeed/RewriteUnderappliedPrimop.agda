{-# OPTIONS --rewriting #-}

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

postulate
  rw : ∀ {n} → (zero < n) ≡ false
  {-# REWRITE rw #-}
  rw2 : ∀ {n} → (zero == n) ≡ false
  {-# REWRITE rw2 #-}


-- _-'_ : Nat → Nat → Nat

-- -- n     - zero = n
-- -- zero  - suc m = zero
-- -- suc n - suc m = n - m

test : _<_ zero ≡ _==_ zero
test = refl
-- test = {!!}
-- test : + 0 ≡ _* 1
-- test = refl

-- postulate
--   A : Set
--   f : A → A → A
--   g : A → A
--   a : A
--   f-rw : ∀ {x y} → f x y ≡ g y
--   {-# REWRITE f-rw #-}

-- test : ∀ {x} → f x ≡ g
-- test = refl

-- _ = {!   !}
