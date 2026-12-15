-- Issue #8886: a warning that is turned off must not be reported
-- when the module is loaded from its interface file.

postulate _ : {A A : Set} → Set
