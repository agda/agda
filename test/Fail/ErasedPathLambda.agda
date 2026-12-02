-- Andreas, 2026-12-02
-- Codex GPT-6.2-Sol detected that we allow modalities in path-lambdas.
-- This is of course non-sensical and should be forbidden.

{-# OPTIONS --cubical --erasure -WUnusedImports #-}

open import Agda.Primitive renaming (Set to Type)
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

-- Path lambdas with default attributes are acceptable.
ok : (A : Type) (a : A) → a ≡ a
ok A a = λ (@relevant @ω i) → a

-- Erased path lambdas should be rejected (as well as other non-standard ones).
test : (A : Type) (a : A) → a ≡ a
test A a = λ (@0 i) → a

-- Expected error: [UnequalTypes]
-- The type
--   (@0 i : _5) → A
-- is not a subtype of
--   a ≡ a
-- when checking that the expression λ (@0 i) → a has type a ≡ a
