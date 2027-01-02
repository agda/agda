module Issue3135Pattern where

data D : Set where
  □ c : D
  _□  : D → D
  _∷_ : D → D → D

ok : D → D
ok ((y □) ∷ (_□ c)) = c
ok d                = d

h : D → D
h ((y □) ∷ (c □)) = c
h d               = d

-- Old error: [AmbiguousParseForLHS]
-- Don't know how to parse h ((y □) ∷ (c □)). Could mean any one of:
--   h (_∷_ (y □) (c □))
--   h (_∷_ (y □) (c □))

-- Expected error: [AmbiguousParseForLHS]
-- Don't know how to parse h ((y □) ∷ (c □)). Could mean any one of:
--   h ((y □) ∷ (c □))
--   h ((y □) ∷ (_□ c))
