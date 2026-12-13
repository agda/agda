-- | Smoke tests for the standalone Agda command-line executable.

module Main (main) where

import Data.Char (toUpper)
import Data.List (isInfixOf)
import System.Directory (createDirectory, findExecutable, makeAbsolute)
import System.Environment (getEnvironment, lookupEnv)
import System.Exit (ExitCode(..), die)
import System.FilePath ((</>))
import qualified System.FilePath.Windows as Windows
import System.Info (os)
import System.IO.Temp (withSystemTempDirectory)
import System.Process (CreateProcess(..), proc, readCreateProcessWithExitCode)
import Test.Tasty (defaultMain, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, assertEqual, testCase)

import Agda.Interaction.ExitCode (AgdaError(TCMError), agdaErrorToInt)
import Agda.VersionCommit (versionWithCommitInfo)

main :: IO ()
main = do

  -- Get the Agda executable from AGDA_BIN or search it on the PATH.
  agda <- makeAbsolute =<< do
    lookupEnv "AGDA_BIN" >>= \case
      Just path -> pure path
      Nothing -> findExecutable "agda" >>= \case
        Just path -> pure path
        Nothing -> die "Cannot find agda on PATH. Set AGDA_BIN to the Agda executable."

  defaultMain $ testGroup "agda-smoke"
    [ testCase "--numeric-version matches the Agda library" $ testVersion agda
    , testCase "Checks a module that imports a builtin" $ testBuiltinImport agda
    , testCase "Rejects an ill-typed module" $ testTypeError agda
    , testCase "Reports a missing input file (#9017)" $ testMissingFile agda
    ]

-- | Compare the CLI version with the value compiled into the Agda library,
-- including any commit or dirty suffix.
testVersion :: FilePath -> Assertion
testVersion agda = do
  let command = proc agda ["--numeric-version"]
  (status, out, err) <- readCreateProcessWithExitCode command ""
  let details = processDetails command status out err
  assertEqual details ExitSuccess status
  assertEqual details [versionWithCommitInfo] (words out)

-- | Check that the primitive library installed by @agda --setup@ can be
-- imported and that its natural number builtin is registered.
testBuiltinImport :: FilePath -> Assertion
testBuiltinImport agda = withAgdaDirectory agda \ directory command -> do
  writeFile (directory </> "Accept.agda") $ unlines
    [ "module Accept where"
    , "open import Agda.Builtin.Nat using (Nat)"
    , "value : Nat"
    , "value = 42"
    ]
  checkAgda (command ["--no-libraries", "Accept.agda"]) ExitSuccess []

-- | An ordinary type error should carry the expected diagnostic and status.
testTypeError :: FilePath -> Assertion
testTypeError agda = withAgdaDirectory agda \ directory command -> do
  writeFile (directory </> "Reject.agda") $ unlines
    [ "module Reject where"
    , "postulate"
    , "  A B : Set"
    , "  value : A"
    , "bad : B"
    , "bad = value"
    ]
  checkAgda (command ["--no-libraries", "Reject.agda"])
    typeCheckingError ["[UnequalTypes]"]

-- | A missing input file should be reported as an ordinary error.
testMissingFile :: FilePath -> Assertion
testMissingFile agda = withAgdaDirectory agda \ directory command -> do
  let filename = "non-existent-file.agda"
      path = directory </> filename
      -- The native Windows regression requires a rooted path with
      -- no drive letter. The child starts on the temporary drive.
      input
        | os == "mingw32" = '/' : map forwardSlash
            (dropWhile Windows.isPathSeparator (Windows.dropDrive path))
        | otherwise = path
  checkAgda (command [input]) typeCheckingError ["Cannot read file", filename]

-- | Agda's CLI exit status for a reported type-checking error.
typeCheckingError :: ExitCode
typeCheckingError = ExitFailure $ agdaErrorToInt TCMError

-- | Give one file test its own working directory, user configuration, and
-- Agda data files, including the primitive library.
withAgdaDirectory :: FilePath -> (FilePath -> ([String] -> CreateProcess) -> Assertion) -> Assertion
withAgdaDirectory agda test = withSystemTempDirectory "agda-smoke" $ \temporary -> do
  directory <- makeAbsolute temporary
  let configDir = directory </> "config"
      dataDir = directory </> "data"
      overrides = [("AGDA_DIR", configDir), ("Agda_datadir", dataDir)]
  createDirectory configDir
  createDirectory dataDir
  inherited <- getEnvironment
  let overridden (name, _) = map toUpper name `elem` ["AGDA_DIR", "AGDA_DATADIR"]
      command args = (proc agda args)
        { cwd = Just directory
        , env = Just $ overrides ++ filter (not . overridden) inherited
        }
  checkAgda (command ["--setup"]) ExitSuccess []
  test directory command

-- | Use the forward slash accepted by the native Agda CLI on Windows.
forwardSlash :: Char -> Char
forwardSlash '\\' = '/'
forwardSlash c = c

-- | Check the status and the expected diagnostic fragments.
checkAgda :: CreateProcess -> ExitCode -> [String] -> Assertion
checkAgda command expected fragments = do
  (status, out, err) <- readCreateProcessWithExitCode command ""
  let details = processDetails command status out err
  assertEqual details expected status
  mapM_ (\fragment ->
    assertBool ("Expected output containing " ++ show fragment ++ "\n" ++ details) $
      any (fragment `isInfixOf`) [out, err]) fragments

-- | Include both output streams when a CLI check fails.
processDetails :: CreateProcess -> ExitCode -> String -> String -> String
processDetails command status out err = unlines
  [ "Command: " ++ show (cmdspec command)
  , "Exit status: " ++ show status
  , "stdout:"
  , out
  , "stderr:"
  , err
  ]
