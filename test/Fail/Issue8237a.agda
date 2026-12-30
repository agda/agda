-- jpyamamoto, 2026-12-23, issue #8237

-- Document that a hidden name cannot be used in the source of a renaming.

open import Agda.Builtin.Bool hiding (true) renaming (true to tt)

-- Expected error:
-- Repeated name in import directive: true
