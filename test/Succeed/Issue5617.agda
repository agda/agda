module Issue5617 where

-- Applying the module used to lose the warning on B.
open import Issue5617.Test1 Set

test : B → Set
test X = X

-- Previously only Test.C raised a warning. Both uses of C should warn.
record Test : Set1 where
  field A : Set

  C : Set
  C = A
  {-# WARNING_ON_USAGE C "Don't use C!" #-}

direct : Test → Set
direct t = Test.C t

opened : Test → Set
opened t = C
  where open Test t
