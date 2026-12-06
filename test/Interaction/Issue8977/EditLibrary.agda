{-# OPTIONS --allow-exec --cubical-compatible #-}

module EditLibrary where

open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Reflection
open import Agda.Builtin.Reflection.External
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit

-- Edit the flags before Agda starts on Target. Pin this module's own
-- cubical compatibility so that the edited flags only affect Target.
unquoteDecl =
  bindTC (execTC "bash" ("-c" ∷ "mv next-library Issue8977.agda-lib" ∷ []) "") λ where
    (zero  , _)       → returnTC tt
    (suc _ , _ , err) → typeError (strErr err ∷ [])
