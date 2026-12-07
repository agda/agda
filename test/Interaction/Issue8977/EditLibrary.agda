-- Fixture for issue #8977. Use reflection to replace the project library
-- file at a known point in the same Agda invocation that is reading it.
-- This module pins its own cubical compatibility so it can finish under
-- either version of the library file.
{-# OPTIONS --allow-exec --cubical-compatible #-}

module EditLibrary where

open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Reflection
open import Agda.Builtin.Reflection.External
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit

-- The driver prepares next-library and trusts Bash in a temporary config.
-- Rename the file before returning to the importer, so Target is checked
-- after the edit. Surface any failure to replace the file as an Agda error.
unquoteDecl =
  bindTC (execTC "bash" ("-c" ∷ "mv next-library Issue8977.agda-lib" ∷ []) "") λ where
    (zero  , _)       → returnTC tt
    (suc _ , _ , err) → typeError (strErr err ∷ [])
