-- Andreas, 2026-12-10, issue #3857
-- Report and test case by Guillaume Allais.
-- Projection not recognized in display pragma.

open import Agda.Builtin.Nat
open import Agda.Builtin.Char

record Pointed (A : Set) : Set where
  constructor [_]
  field point : A
open Pointed

nat : Pointed Nat
nat .point = 0

char : Pointed Char
char = [ ' ' ]

CHAR = char .point

-- This display pragma used to fire also on `point nat`:

{-# DISPLAY point char = CHAR #-}

module _ (R : Nat → Char → Set) where

  test : R (point nat) (point char)
  test = Set

-- Error up to 2.8.0:
-- Set₁ !=< R CHAR CHAR
-- when checking that the expression Set has type R CHAR CHAR

-- Expected error: [UnequalTypes]
-- The type
--   Set₁
-- is not a subtype of
--   R (point nat) CHAR
-- when checking that the expression Set has type R (point nat) CHAR
