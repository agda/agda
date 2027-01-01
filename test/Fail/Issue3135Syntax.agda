module Issue3135Syntax where

postulate
  _+_ : Set → Set → Set
  _+  : Set → Set → Set
  _≡_ : (Set → Set) → (Set → Set) → Set
  all : (Set → Set) → Set

infix 4 _≡_
syntax all (λ x → body) = ∀[ x ] body ∎

ok : (Set → Set) → Set → Set
ok f a = a + f ∀[ x ] _+_ x ≡ _+_ x ∎

G : (Set → Set) → Set → Set
G f a = a + f ∀[ x ] _+ x ≡ _+ x ∎

-- Old error: [AmbiguousParseForApplication]
-- Don't know how to parse a + f ∀[ x ] _+ x ≡ _+ x ∎. Could mean any
-- one of:
--   a + (f (all λ x → ((_+ x) ≡ (_+ x))))
--   a + (f (all λ x → ((_+ x) ≡ (_+ x))))
--   a + (f (all λ x → ((_+ x) ≡ (_+ x))))
--   a + (f (all λ x → ((_+ x) ≡ (_+ x))))

-- Expected error: [AmbiguousParseForApplication]
-- Don't know how to parse a + f ∀[ x ] _+ x ≡ _+ x ∎. Could mean any
-- one of:
--   a + (f (all λ x → ((_+ x (section)) ≡ (_+ x))))
--   a + (f (all λ x → ((_+ x (section)) ≡ (_+ x (section)))))
--   a + (f (all λ x → ((_+ x) ≡ (_+ x (section)))))
--   a + (f (all λ x → ((_+ x) ≡ (_+ x))))
