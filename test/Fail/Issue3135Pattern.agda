module Issue3135Pattern where

data D : Set where
  □ c : D
  _□  : D → D
  ⟨_⟩ : D → D

ok : D → D
ok ⟨ _□ (□) ⟩ = c
ok d          = d

h : D → D
h ⟨ c □ ⟩ = c
h d       = d

-- Old error: [AmbiguousParseForLHS]
-- Don't know how to parse h ⟨ c □ ⟩. Could mean any one of:
--   h (⟨ (c □) ⟩)
--   h (⟨ (c □) ⟩)

-- Expected error: [AmbiguousParseForLHS]
-- Don't know how to parse h ⟨ c □ ⟩. Could mean any one of:
--   h (⟨ (c □) ⟩)
--   h (⟨ (_□ c) ⟩)
