{-# OPTIONS --no-qualified-instances #-}

module Issue8958Pragma where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

module Deferred where
  postulate D : Nat → Set

  instance postulate fixed : D zero
  {-# INCOHERENT fixed #-}

  mutual
    instance inferred : D _
    {-# INCOHERENT inferred #-}
    inferred = fixed

  mutual
    instance different : D _
    {-# INCOHERENT different #-}
    postulate value : D (suc zero)
    different = value

module PragmaOrder where
  mutual
    instance
      first : Bool
      first = true
      {-# INCOHERENT first #-}

      second : Bool
      second = false
      {-# INCOHERENT second #-}

module Specificity where
  postulate C : Set → Set → Set
  postulate Unavailable : Set

  Alias : Set → Set
  Alias A = A

  instance postulate
    left    : ∀ {A} {{_ : Unavailable}} → C Nat A
    right   : ∀ {A} → C A Nat
    strict  : C Nat Nat
    other   : ∀ {A} → C Nat A
    equal   : ∀ {B} → C (Alias Nat) B

  {-# INCOHERENT left right strict equal #-}

module IrrelevantArguments where
  data Tag : Set where
    erased : .Bool → Tag

  postulate E : Tag → Set
  instance postulate
    a : E (erased true)
    b : E (erased false)
  {-# INCOHERENT a b #-}

module ScopeAtPragma where
  postulate S : Set

  module Existing where
    instance postulate old : S
    {-# INCOHERENT old #-}

  mutual
    instance early : S
    {-# INCOHERENT early #-}
    open Existing
    early = old

-- An already active imported instance can conflict with a local pragma.
open import Issue7250.A using (Whatever; Whatever-generic)

instance postulate duplicate : ∀ {a} {A : Set a} → Whatever A
{-# INCOHERENT duplicate #-}
