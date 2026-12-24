-- jpyamamoto, 2026-12-23, issue #8237

-- Document that there cannot be repeated names in the source of renamings.

open import Agda.Builtin.Nat renaming (_+_ to _add_; _+_ to _sum_)

-- Expected error:
-- Repeated name in import directive: _+_
