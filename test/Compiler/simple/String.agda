module String where

open import Common.IO
open import Common.List
open import Common.String
open import Common.Unit


testString : String
testString = "To boldly go where no man gone before"

printList : {A : Set} -> (A -> IO Unit) -> List A -> IO Unit
printList p [] = return unit
printList p (x ∷ xs) =
    p x ,,
    printList p xs

-- The JS test runner replaces backslashes with slashes in program output.
checkLiteral : String → String → IO Unit
checkLiteral actual expected = printBool (strEq actual expected) ,, putStrLn ""

main : IO Unit
main =
    putStrLn testString ,,
    printList printChar (stringToList testString) ,,
    putStrLn "" ,,
    putStrLn (fromList (stringToList testString)) ,,
    putStrLn (primShowString testString) ,,
    putStrLn (primShowChar 'a') ,,
    checkLiteral (primShowChar '\'') "'\\''" ,,
    checkLiteral (primShowString "\a\\u0007") "\"\\a\\\\u0007\"" ,,
    checkLiteral (primShowString "\8232\&7") "\"\\8232\\&7\"" ,,
    return unit
