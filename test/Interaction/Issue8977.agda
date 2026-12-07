-- Andreas, 2026-12-07, issue #8977:
-- When the project flags in the .agda-lib file change during building of the project,
-- Agda ran into an infinite loop retrying to build the same module over and over.

-- Entry point for the reproducer.
-- In sequential mode, Agda reads the project flags for this module before chasing its imports.

module Issue8977 where

-- The first import replaces the library file during type checking.
import EditLibrary

-- The second import inherits the project flags tries to validate the interface
-- against the project flags.
import Target
