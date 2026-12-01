module Internal.Syntax.Parser.Helpers ( tests ) where

import Control.DeepSeq ( force )
import Data.Char ( chr )

import Agda.Syntax.Parser.Helpers ( mkValidName )
import Agda.Syntax.Position ( noRange )

import Internal.Helpers

-- | Evaluate the error message as well as the outer constructor. The
-- invalid-token diagnostic can contain a delayed internal error.
checkName :: String -> Maybe (Bool, Bool) -> Property
checkName input expected = counterexample ("Input: " ++ show input) $
  conjoin [check False (fst <$> expected), check True (snd <$> expected)]
  where
  check allowConstructor accepted =
    counterexample ("Allow constructor: " ++ show allowConstructor) $
      case force (mkValidName allowConstructor noRange input) of
        Left err ->
          counterexample err $ not (null err) .&&. accepted /= Just True
        Right name ->
          counterexample (show name) $ accepted /= Just False

identifier :: Gen String
identifier = (:) <$> elements "xyzαβ" <*> resize 6 (listOf $ elements "abc123′")

mixfix :: String -> Gen String
mixfix part = do
  other <- identifier
  elements ["_" ++ part, part ++ "_", other ++ "_" ++ part, part ++ "_" ++ other]

-- | Spellings for the token classes that can reach the rejection paths.
-- The fresh lexer state has no layout block and discards comments.
invalidParts :: [(String, [String])]
invalidParts =
  [ ("keyword", ["where", "do", "let", "∀"])
  , ("qualified", ["M.x", "M.do", "M.(|", "M.(|)", "M.⦇", "M.⦇⦈"])
  , ("literal", ["42", "-7", "1.5", "\"x\"", "'x'"])
  , ("symbol",
      [ ".", "..", "...", ";", "|", ":", "->", "→", "=", "\\", "λ", "?", "@"
      , "(", ")", "(|", "|)", "(|)", "⦇", "⦈", "⦇⦈"
      , "{{", "⦃", "⦄", "{", "}", "{-#", "-}", "{!x!}"
      ])
  , ("end of input", [" ", "\n", "-- comment", "{- comment -}"])
  , ("lexical error", ["\t", "\NUL", "{-", "{!"])
  ]

nameGenerators :: [(String, Gen (String, Maybe (Bool, Bool)))]
nameGenerators =
  [ ("plain identifier", (, Just (True, True)) <$> identifier)
  , ("mixfix name", (, Just (True, True)) <$> (identifier >>= mixfix))
  , ("adjacent holes", reject $ do
      x <- identifier
      y <- identifier
      pure (x ++ "__" ++ y))
  , ("bare constructor", pure ("constructor", Just (False, True)))
  , ("mixfix constructor", reject $ mixfix "constructor")
  , ("fuzz", (, Nothing) <$> resize 12 (listOf $ frequency
      [ (4, elements "x0_ .;{}\n\t\"λ⦄")
      , (1, chr <$> chooseInt (0, 0x10ffff))
      ]))
  ] ++
  [ (family, reject $ do
      part <- elements parts
      oneof [pure part, mixfix part])
  | (family, parts) <- invalidParts
  ]
  where
  reject = fmap (, Just (False, False))

prop_mkValidName :: Property
prop_mkValidName = checkCoverage $
  forAll (oneof [(family,) <$> gen | (family, gen) <- nameGenerators]) $
    \(family, (input, expected)) ->
      foldr (\(name, _) -> cover 4 (family == name) name)
        (checkName input expected) nameGenerators

tests :: TestTree
tests = testGroup "Internal.Syntax.Parser.Helpers"
  [ testProperty "mkValidName rejects invalid spellings" $ once $
      conjoin
        [ checkName input (Just (False, False))
        | input <- ["", "_", "_._"] ++ concatMap snd invalidParts
        ]
  , testProperty "mkValidName handles generated inputs" prop_mkValidName
  ]
