postulate
  A B : Set
  f : A → A
  b : B

test : A
test = {!f b!}

module M where
