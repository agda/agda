module Issue3135Syntax where

postulate
  _+_ : Set → Set → Set
  _+  : Set → Set → Set
  _≡_ : (Set → Set) → (Set → Set) → Set
  all : (Set → Set) → Set

infix 4 _≡_
syntax all (λ x → body) = ∀[ x ] body ∎

ok : Set
ok = ∀[ x ] _+_ x ≡ _+_ x ∎

G : Set
G = ∀[ x ] _+ x ≡ _+ x ∎

-- Old error: [AmbiguousParseForApplication]
-- Don't know how to parse ∀[ x ] _+ x ≡ _+ x ∎. Could mean any one
-- of:
--   all λ x → ((_+ x) ≡ (_+ x))
--   all λ x → ((_+ x) ≡ (_+ x))
--   all λ x → ((_+ x) ≡ (_+ x))
--   all λ x → ((_+ x) ≡ (_+ x))

-- Expected error: [AmbiguousParseForApplication]
-- Don't know how to parse ∀[ x ] _+ x ≡ _+ x ∎. Could mean any one
-- of:
--   all λ x → ((_+ x (section)) ≡ (_+ x))
--   all λ x → ((_+ x (section)) ≡ (_+ x (section)))
--   all λ x → ((_+ x) ≡ (_+ x (section)))
--   all λ x → ((_+ x) ≡ (_+ x))
