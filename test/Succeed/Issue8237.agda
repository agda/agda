-- jpyamamoto, 2026-12-23, issue #8237 (previously issue #3331)

-- The source of a renaming can appear in the using list.

open import Agda.Builtin.Bool using (true) renaming (true to tt)
-- ^ This was previously an error, as documented below.

open import Agda.Builtin.Nat hiding (_-_) renaming (_+_ to _-_)

-- Andreas, 2018-10-29, issue #3331
-- Document that using and renaming lists cannot overlap.
-- Expected error:
-- Repeated name in import directive: true

-- The following conflict between `using` and `hiding` is now
-- just a warning.

open import Agda.Builtin.Bool using (false) hiding (false)

-- warning: -W[no]UselessHiding
-- Ignoring names in 'hiding' directive: false
-- when scope checking the declaration
--   open import Agda.Builtin.Bool using (false) hiding (false)
