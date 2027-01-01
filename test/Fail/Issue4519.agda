-- Issue #4519

_ : (Set → Set) → Set → Set
_ = λ f x → f x

_ = λ f x → f x

-- Old error: [UnsolvedConstraints]
-- Unsolved constraints

-- Expected error: [UnsolvedConstraints]
-- Failed to solve the following constraints:
--   _18 := (_ : _3) [x] :? _9 (blocked on _3)
