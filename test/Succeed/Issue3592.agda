-- Andreas, 2026-12-10, issue #3592, report and test by @nad
-- Regression in 2.4 in the positivity checker, fixed in 2.6.1.

module Issue3592 where

postulate
  auto : (A : Set) → A

data D : Set where
  d : D → D

mutual

  data P : D → Set where
    p : ∀ x → P (d x)

  f : ∀ x → P x → P x
  f .(d y) (p y) = auto (P (d y))

  g : ∀ x → P x
  g x = f x (auto (P x))

-- Should pass.
