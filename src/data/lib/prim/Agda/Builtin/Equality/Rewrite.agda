{-# OPTIONS --cubical-compatible --no-sized-types --no-guardedness --no-irrelevance --level-universe --no-eta-singleton #-}

module Agda.Builtin.Equality.Rewrite where

open import Agda.Builtin.Equality

{-# BUILTIN REWRITE _≡_ #-}

primitive primRewriteNoMatch : ∀ {a} {A : Set a} → A → A
