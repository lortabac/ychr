{-# LANGUAGE OverloadedStrings #-}

module YCHR.Runtime.LimitsTest (tests) where

import Control.Exception (try)
import Data.List (intercalate)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertBool, assertFailure, testCase, (@?=))
import YCHR.Embedded (stdlib)
import YCHR.Internal.Compile.Pipeline (CompiledProgram (..))
import YCHR.Internal.Runtime.Limits
  ( Limits (..),
    limitsEnabled,
    noLimits,
    renderLimitReport,
  )
import YCHR.Internal.Runtime.Search (defaultHostCallRegistry)
import YCHR.Internal.Types (Term)
import YCHR.Run
  ( Error (..),
    PreparedGoal (..),
    compileModules,
    prepareGoal,
    runGoalConstraint,
  )

tests :: TestTree
tests =
  testGroup
    "YCHR.Internal.Runtime.Limits"
    [ reportTests,
      flagTests,
      fireLimitTests,
      callLimitTests
    ]

-- ---------------------------------------------------------------------------
-- The report
-- ---------------------------------------------------------------------------

reportTests :: TestTree
reportTests =
  testGroup
    "renderLimitReport"
    [ testCase "headline, events and rule counts" $
        renderLimitReport
          "a limit"
          ["tell p(1)", "  fire r [c#0]"]
          [("r", 3), ("s", 1)]
          @?= joinLines
            [ "CHR runtime error: a limit",
              "last 2 events:",
              "  tell p(1)",
              "    fire r [c#0]",
              "fires by rule (most first):",
              "      3  r",
              "      1  s"
            ],
      testCase "a report with nothing to show is the headline alone" $
        renderLimitReport "a limit" [] []
          @?= "CHR runtime error: a limit",
      testCase "counts are right-aligned in a five-wide column" $
        renderLimitReport "a limit" [] [("r", 12)]
          @?= joinLines
            [ "CHR runtime error: a limit",
              "fires by rule (most first):",
              "     12  r"
            ],
      testCase "more rules than the report lists end with a count" $
        renderLimitReport
          "a limit"
          []
          [("r" <> T.pack (show n), 10 - n) | n <- [1 .. 7 :: Int]]
          @?= joinLines
            [ "CHR runtime error: a limit",
              "fires by rule (most first):",
              "      9  r1",
              "      8  r2",
              "      7  r3",
              "      6  r4",
              "      5  r5",
              "  ... 2 more"
            ]
    ]

-- | A report block as a single string, without a trailing newline: that
-- is what 'renderLimitReport' returns, because the diagnostics
-- renderer adds one.
joinLines :: [String] -> String
joinLines = intercalate "\n"

flagTests :: TestTree
flagTests =
  testGroup
    "limitsEnabled"
    [ testCase "no limits" $ limitsEnabled noLimits @?= False,
      testCase "a fire limit" $
        limitsEnabled noLimits {maxFires = Just 1} @?= True,
      testCase "a call limit of zero" $
        limitsEnabled noLimits {maxCalls = Just 0} @?= True
    ]

-- ---------------------------------------------------------------------------
-- End to end, through the interpreter
-- ---------------------------------------------------------------------------

-- | A propagation rule with no history to stop it: each fire tells a
-- constraint that is not the one it matched, so it fires for ever.
growSource :: Text
growSource =
  ":- module(grow).\n\
  \:- chr_constraint grow/1.\n\
  \grow @ grow(X) ==> grow(f(X)).\n"

-- | A recursive function that never bottoms out.
spinSource :: Text
spinSource =
  ":- module(spin).\n\
  \:- chr_constraint go/0.\n\
  \:- function spin(int) -> int.\n\
  \spin(N) -> spin(N + 1) + 0.\n\
  \run @ go <=> _ is spin(0).\n"

-- | @leq/2@ from the golden corpus: it terminates, so a limit above its
-- fires leaves it alone.
leqSource :: Text
leqSource =
  ":- module(order).\n\
  \:- chr_constraint leq/2.\n\
  \reflexivity @ leq(X, X) <=> true.\n\
  \antisymmetry @ leq(X, Y), leq(Y, X) <=> X = Y.\n\
  \idempotence @ leq(X, Y) \\ leq(X, Y) <=> true.\n\
  \transitivity @ leq(X, Y), leq(Y, Z) ==> leq(X, Z).\n"

compileSource :: Text -> IO CompiledProgram
compileSource src = case compileModules stdlib False [("limits.chr", src)] of
  Left err -> assertFailure ("compile failed: " ++ show err)
  Right (cp, _) -> pure cp

-- | Run one goal against a program under the given limits.
runUnder :: Limits -> CompiledProgram -> Text -> IO (Either Error (Map Text Term))
runUnder limits prog goalSrc = do
  prepared <- prepareGoal prog goalSrc
  try (runGoalConstraint limits prog defaultHostCallRegistry prepared.constraint)

-- | Assert the run stopped at a limit, and that the report says so and
-- carries each of @rows@ as a line of its own.
expectLimitReport :: [String] -> Either Error a -> IO ()
expectLimitReport rows outcome = case outcome of
  Left (RuntimeError msg _) ->
    mapM_ (assertLine msg) rows
  Left other -> assertFailure ("expected a runtime error, got " ++ show other)
  Right _ -> assertFailure "expected the limit to stop the run, got success"
  where
    assertLine msg row =
      assertBool
        ("no " ++ show row ++ " line in " ++ show msg)
        (row `elem` lines msg)

-- | Leading spaces of a report line.
indentOf :: String -> Int
indentOf = length . takeWhile (== ' ')

fireLimitTests :: TestTree
fireLimitTests =
  testGroup
    "fire limit"
    [ testCase "a looping propagation rule stops at --max-fires" $ do
        prog <- compileSource growSource
        expectLimitReport
          [ "CHR runtime error: rule fire limit reached (--max-fires 5)",
            -- The fire that goes over the limit is the one reported, so
            -- the rule shows one more than the limit.
            "      6  grow"
          ]
          =<< runUnder noLimits {maxFires = Just 5} prog "grow(0)",
      testCase "a long run keeps only the last events, dedented" $ do
        prog <- compileSource growSource
        outcome <- runUnder noLimits {maxFires = Just 5} prog "grow(0)"
        case outcome of
          Left (RuntimeError msg _) -> do
            assertBool ("no event cap in " ++ show msg) ("last 20 events:" `elem` lines msg)
            -- The kept events sit a dozen levels inside the run. Printed
            -- at their absolute depth they would be indented by twice
            -- that; relative to the shallowest they stay readable.
            let indents = map indentOf (lines msg)
            assertBool
              ("events are not dedented: " ++ show msg)
              (maximum indents <= 40)
          Left other -> assertFailure ("expected a runtime error, got " ++ show other)
          Right _ -> assertFailure "expected the limit to stop the run, got success",
      testCase "a limit above the program's fires changes nothing" $ do
        prog <- compileSource leqSource
        bindings <- runUnder noLimits {maxFires = Just 100} prog "leq(1, 2)"
        case bindings of
          Right bs -> assertBool "unexpected bindings" (Map.null bs)
          Left e -> assertFailure ("unexpected " ++ show e),
      testCase "a run with no limits is unchanged" $ do
        prog <- compileSource leqSource
        bindings <- runUnder noLimits prog "leq(1, 2)"
        case bindings of
          Right bs -> assertBool "unexpected bindings" (Map.null bs)
          Left e -> assertFailure ("unexpected " ++ show e)
    ]

callLimitTests :: TestTree
callLimitTests =
  testGroup
    "call limit"
    [ testCase "a recursive function stops at --max-calls" $ do
        prog <- compileSource spinSource
        expectLimitReport
          [ "CHR runtime error: function call limit reached (--max-calls 5)",
            "      1  run"
          ]
          =<< runUnder noLimits {maxCalls = Just 5} prog "go"
    ]
