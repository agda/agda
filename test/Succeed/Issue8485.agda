-- Jozef, 2026-12-08, issue #8485
-- Anti-unification descended into blocked terms.

-- The instance argument of ι in `test` is not yet resolved when the type
-- of `lemma (ι n)` is compared with the type of `test`.  Conversion
-- postpones the comparison of the two `big` terms as a single constraint.
-- Anti-unification unfolded both terms and created a blocked term for each
-- of the 2^15 - 1 occurrences of `ι n`.

open import Agda.Builtin.Nat

record Canonical-Map (X Y : Set) : Set where
  field ι : X → Y
open Canonical-Map {{...}}

-- `emb n` is neutral for a variable `n`.
emb : Nat → Nat
emb zero    = zero
emb (suc n) = suc (emb n)

instance
  c : Canonical-Map Nat Nat
  c = record { ι = emb }

-- `f x a b` is stuck when `x` is stuck.
f : Nat → Nat → Nat → Nat
f zero    a b = a
f (suc x) a b = b

-- `big d x` unfolds to a term with 2^(d+1) - 1 occurrences of `x`.
big : Nat → Nat → Nat
big zero    x = x
big (suc d) x = f x (big d x) (big d x)

data Ok : Nat → Set where
  ok : (t : Nat) → Ok t

-- The first index of `R` is a dependent argument.
data R : (t : Nat) → Ok t → Set where
  r : (t : Nat) (o : Ok t) → R t o

lemma : (x : Nat) → R (big 14 x) (ok (big 14 x))
lemma x = r _ _

test : (n : Nat) → R (big 14 (ι n)) (ok (big 14 (ι n)))
test n = lemma (ι n)
