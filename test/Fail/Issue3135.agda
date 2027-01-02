module Issue3135 where

postulate
  □   : Set
  _□  : Set → Set
  ⟨_⟩ : Set → Set

ok : Set
ok = ⟨ _□ (□) ⟩

G : Set
G = ⟨ ? □ ⟩

-- Old error: [AmbiguousParseForApplication]
-- Don't know how to parse ⟨ ? □ ⟩. Could mean any one of:
--   ⟨ (? □) ⟩
--   ⟨ (? □) ⟩

-- Expected error: [AmbiguousParseForApplication]
-- Don't know how to parse ⟨ ? □ ⟩. Could mean any one of:
--   ⟨ (? □) ⟩
--   ⟨ (_□ ?) ⟩
