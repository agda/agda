-- Issue #8911: the JS bindings of primStringToList and primStringUncons
-- split strings into UTF-16 code units, so a character outside the BMP
-- became two Chars holding its surrogate halves. The type checker and the
-- GHC backend split by code point.

module Issue8911 where

open import Agda.Builtin.Char
open import Agda.Builtin.Equality
open import Agda.Builtin.IO
open import Agda.Builtin.List
open import Agda.Builtin.Maybe
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.String
open import Agda.Builtin.Unit

postulate
  putStrLn : String → IO ⊤
  _>>_     : IO ⊤ → IO ⊤ → IO ⊤

{-# FOREIGN GHC import qualified Data.Text.IO #-}
{-# COMPILE GHC putStrLn = Data.Text.IO.putStrLn #-}
{-# COMPILE GHC _>>_ = (>>) #-}
{-# COMPILE JS putStrLn = function (x) { return function(cb) { process.stdout.write(x + "\n"); cb(0); }; } #-}
{-# COMPILE JS _>>_ = m1 => m2 => cb => m1(_ => m2(cb)) #-}

-- An opaque identity, so the compiler can't evaluate the string
-- primitives on literals before the program runs.
postulate
  hide : String → String

{-# COMPILE GHC hide = id #-}
{-# COMPILE JS hide = x => x #-}

len : List Char → Nat
len []       = 0
len (_ ∷ xs) = suc (len xs)

codes : List Char → String
codes []       = ""
codes (c ∷ cs) = primStringAppend (primShowNat (primCharToNat c))
                   (primStringAppend ";" (codes cs))

-- The code point of the first Char, then the rest of the string
uncons : String → String
uncons s with primStringUncons s
... | just (c , rest) = primStringAppend (primShowNat (primCharToNat c))
                          (primStringAppend "|" rest)
... | nothing         = "nothing"

-- U+1F600 (outside the BMP), then 'a', then U+00E9
s : String
s = "😀aé"

_ : len (primStringToList s) ≡ 3
_ = refl

_ : uncons s ≡ "128512|aé"
_ = refl

_ : uncons "a😀" ≡ "97|😀"
_ = refl

_ : primStringFromList (primStringToList s) ≡ s
_ = refl

main : IO ⊤
main = do
  putStrLn (primShowNat (len (primStringToList (hide s))))
  putStrLn (codes (primStringToList (hide s)))
  putStrLn (uncons (hide s))
  putStrLn (uncons (hide "a😀"))
  putStrLn (uncons (hide "😀"))
  putStrLn (primStringFromList (primStringToList (hide s)))
