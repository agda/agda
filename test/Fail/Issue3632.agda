module Issue3632 where

module A where postulate _⇒_ : Set → Set → Set
module B where postulate _⇒_ : Set → Set → Set
postulate _<infix>_ : (Set → Set → Set) → Set → Set

g : Set → Set
g = _⇒_ <infix>_
