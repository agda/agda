-- Andreas, 2026-12-07, issue #8991
-- Report and test case by @vicgeentor

{-# OPTIONS -v tc.unquote.def:10 #-} -- keep!

module Issue8991 where

open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Reflection
open import Agda.Builtin.Sigma

hidden-arg : {A : Set} → A → Arg A
hidden-arg = arg (arg-info hidden (modality relevant quantity-ω))

unquoteDecl data D constructor c =
  bindTC
    (declareData D 1
      (pi (hidden-arg (agda-sort (lit 0))) (abs "A" (agda-sort (lit 0)))))
    (λ _ →
      defineData D
        ((c , quantity-ω , def D (hidden-arg (var 0 []) ∷ [])) ∷ []))

-- This used to debug-print the constructor type as
--
--     (dummy : Set₀) → D {dummy}
--
-- with the wrong hiding in the Pi-type and the wrong parameter name.
--
-- Expected instead:
--
--     {A : Set₀} → D {A}
