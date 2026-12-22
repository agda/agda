-- Issue #8931: the treeless simplifier rewrote toWord64 (a quot b) to
-- toWord64 a quot64 toWord64 b (and the same for rem), which changes the
-- result when an operand is 2^64 or more, and divides by zero when the
-- divisor is a multiple of 2^64.

{-# OPTIONS -v treeless.opt.final:20 -v 0 #-}

module Issue8931 where

open import Agda.Builtin.Equality
open import Agda.Builtin.IO
open import Agda.Builtin.Nat
open import Agda.Builtin.String
open import Agda.Builtin.Unit
open import Agda.Builtin.Word

postulate
  putStrLn : String → IO ⊤
  _>>_     : IO ⊤ → IO ⊤ → IO ⊤

{-# FOREIGN GHC import qualified Data.Text.IO #-}
{-# COMPILE GHC putStrLn = Data.Text.IO.putStrLn #-}
{-# COMPILE GHC _>>_ = (>>) #-}
{-# COMPILE JS putStrLn = function (x) { return function(cb) { process.stdout.write(x + "\n"); cb(0); }; } #-}
{-# COMPILE JS _>>_ = m1 => m2 => cb => m1(_ => m2(cb)) #-}

data ⊥ : Set where

NonZero : Nat → Set
NonZero zero    = ⊥
NonZero (suc _) = ⊤

_/_ : (a b : Nat) {{nz : NonZero b}} → Nat
a / suc b = div-helper 0 b a b

_%_ : (a b : Nat) {{nz : NonZero b}} → Nat
a % suc b = mod-helper 0 b a b

{-# INLINE _/_ #-}
{-# INLINE _%_ #-}

-- These compile to toWord64 (quot a b) and toWord64 (rem a b).
quotWord : (a b : Nat) {{nz : NonZero b}} → Word64
quotWord a b = primWord64FromNat (a / b)

remWord : (a b : Nat) {{nz : NonZero b}} → Word64
remWord a b = primWord64FromNat (a % b)

showWord : Word64 → String
showWord w = primShowNat (primWord64ToNat w)

2⁶⁴ : Nat
2⁶⁴ = 18446744073709551616

_ : quotWord 2⁶⁴ 2 ≡ primWord64FromNat 9223372036854775808
_ = refl

_ : quotWord (2⁶⁴ + 4) 2 ≡ primWord64FromNat 9223372036854775810
_ = refl

_ : quotWord 5 2⁶⁴ ≡ primWord64FromNat 0
_ = refl

_ : remWord (2⁶⁴ + 2) 2⁶⁴ ≡ primWord64FromNat 2
_ = refl

_ : remWord (2⁶⁴ + 5) 3 ≡ primWord64FromNat 0
_ = refl

main : IO ⊤
main = do
  putStrLn (showWord (quotWord 2⁶⁴ 2))
  putStrLn (showWord (quotWord (2⁶⁴ + 4) 2))
  putStrLn (showWord (quotWord 5 2⁶⁴))
  putStrLn (showWord (remWord (2⁶⁴ + 2) 2⁶⁴))
  putStrLn (showWord (remWord (2⁶⁴ + 5) 3))
