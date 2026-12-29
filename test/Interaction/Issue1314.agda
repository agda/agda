postulate
  A : Set
  f : A → A
  a : A

test : A
test = {!f (f a)!}
