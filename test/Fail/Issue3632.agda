-- 2026-12-31, issue #3632, fixed by @searchformyusername.
-- Better error for out-of-scope infix operator used prefix.

module Issue3632 where

module A where postulate _⇒_ : Set → Set → Set
module B where postulate _⇒_ : Set → Set → Set
postulate _<infix>_ : (Set → Set → Set) → Set → Set

test : Set → Set
test = A._⇒_ <infix>_

should-fail : Set → Set
should-fail = _⇒_ <infix>_

-- Old error: [NoParseForApplication]
-- Could not parse the application _⇒_ <infix>_
-- Operators used in the grammar:
--   <infix>_ (postfix operator section, level 20)
-- when scope checking _⇒_ <infix>_

-- Expected error: [NotInScope]
-- Not in scope:
--   _⇒_ at ...
--     (did you mean
--        'A._⇒_' or
--        'B._⇒_'?)
-- when scope checking _⇒_
