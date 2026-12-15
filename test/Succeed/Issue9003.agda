-- Jackson Brough, 2026-12-07, issue #9003
-- UnusedImports should count copattern projections as uses.

{-# OPTIONS -WUnusedImports #-}

module Issue9003 where

record Pair (A B : Set) : Set where
  field
    first  : A
    second : B

module Postfix where

  open Pair

  -- Postfix copatterns
  swap : {A B : Set} → Pair A B → Pair B A
  swap p .first  = Pair.second p
  swap p .second = Pair.first p

module Prefix where

  open Pair

  -- Prefix copatterns
  swap : {A B : Set} → Pair A B → Pair B A
  first  (swap p) = Pair.second p
  second (swap p) = Pair.first p

-- In the unused imports analysis, we should only count ambiguous copattern
-- projection usages for the record they resolve to. Opening `Single` below
-- should still produce an unused import warning.

record Single (A : Set) : Set where
  field
    first : A

module AmbiguousPostfix where

  open Pair
  open Single

  swap : {A B : Set} → Pair A B → Pair B A
  swap p .first  = Pair.second p
  swap p .second = Pair.first p

module AmbiguousPrefix where

  open Pair
  open Single

  swap : {A B : Set} → Pair A B → Pair B A
  first  (swap p) = Pair.second p
  second (swap p) = Pair.first p
