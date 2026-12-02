{-# LANGUAGE OverloadedStrings #-}

module YCHR.RunTest (tests) where

import Control.Exception (SomeException, bracket, fromException, try)
import Data.Either (isLeft)
import Data.List (isInfixOf)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import System.Directory (getTemporaryDirectory, removeFile)
import System.IO (hClose, openTempFile)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertBool, assertFailure, testCase, (@?=))
import YCHR.DSL
  ( TypeExpr (..),
    declaring,
    equation,
    exporting,
    extendClassType,
    function,
    importing,
    module',
    var,
    withClassTypeExtensions,
    withEquations,
  )
import YCHR.Embedded (stdlib, typeCheckerProgram)
import YCHR.Internal.Collect (BareImportHint (..), CollectError (..))
import YCHR.Internal.Compile.Pipeline (CompiledProgram (..))
import YCHR.Internal.Diagnostic (Diagnostic (..))
import YCHR.Internal.Display (displayMsg)
import YCHR.Internal.Parsed (AnnP (..))
import YCHR.Internal.Rename (RenameError (..))
import YCHR.Internal.Resolve (ResolveError (..))
import YCHR.Internal.Runtime.Interpreter (HostCallFn (..), HostCallRegistry)
import YCHR.Internal.Runtime.Search (defaultHostCallRegistry)
import YCHR.Internal.Types
  ( Constraint (..),
    ConstraintType,
    Identifier (..),
    Name (..),
    QualifiedConstraint (..),
    QualifiedName (..),
    Term (..),
    lookupSymbol,
  )
import YCHR.Internal.VM qualified as VM
import YCHR.Run
  ( Error (..),
    GoalRejection (..),
    PreparedQuery (..),
    Value (..),
    Warning (..),
    compileFiles,
    compileModules,
    compileParsedModules,
    equal,
    newVar,
    prepareQuery,
    prepareQueryUnchecked,
    resolveQueryConstraint,
    runProgramWithGoal,
    runProgramWithGoalDSLWithWarnings,
    runProgramWithQuery,
    tellConstraint,
    toSessionInput,
    withCHR,
  )
import YCHR.TestHelpers (compileOrFail, countAliveByType, expectErrorContaining, leqSource)

-- | End-to-end 'YCHR.Run' tests: compiling and running surface programs and queries.
tests :: TestTree
tests =
  testGroup
    "YCHR.Run"
    [ leqTests,
      fibTests,
      visibilityTests,
      queryErrorTests,
      queryBodyTests,
      goalWarningTests,
      guardErrorTests,
      arityOverloadTests,
      uncheckedQueryTests,
      reservedModuleNameTests,
      unknownModuleImportTests,
      classTypeExtensionTests,
      fileReadTests,
      filesLibraryTests
    ]

-- | The constraint type of a declared constraint. Errors if absent.
lookupType :: CompiledProgram -> Identifier -> ConstraintType
lookupType prog ident =
  case lookupSymbol ident prog.symbolTable of
    Just ct -> ct
    Nothing -> error $ "constraint type not found: " ++ show ident

-- | The @leq@ handler needs no host calls.
leqHostCalls :: HostCallRegistry
leqHostCalls = Map.empty

leqTests :: TestTree
leqTests =
  testGroup
    "LEQ handler (from surface language)"
    [ testCase "reflexivity: leq(3, 3) fires, store empty" $ do
        prog <- compileOrFail [("order.chr", leqSource)]
        let leqType = lookupType prog (Identifier (Qualified "order" "leq") 2)
        n <- withCHR (toSessionInput prog) leqHostCalls $ do
          tellConstraint (Unqualified "leq") [VInt 3, VInt 3]
          countAliveByType leqType
        n @?= 0,
      testCase "no rule fires: leq(1, 2) stays" $ do
        prog <- compileOrFail [("order.chr", leqSource)]
        let leqType = lookupType prog (Identifier (Qualified "order" "leq") 2)
        n <- withCHR (toSessionInput prog) leqHostCalls $ do
          tellConstraint (Unqualified "leq") [VInt 1, VInt 2]
          countAliveByType leqType
        n @?= 1,
      testCase "antisymmetry: leq(X, Y), leq(Y, X) unifies X=Y, store empty" $ do
        prog <- compileOrFail [("order.chr", leqSource)]
        let leqType = lookupType prog (Identifier (Qualified "order" "leq") 2)
        (n, areEqual) <- withCHR (toSessionInput prog) leqHostCalls $ do
          x <- newVar
          y <- newVar
          tellConstraint (Unqualified "leq") [x, y]
          tellConstraint (Unqualified "leq") [y, x]
          n <- countAliveByType leqType
          eq <- equal x y
          pure (n, eq)
        n @?= 0
        assertBool "X and Y should be unified" areEqual,
      testCase "transitivity: leq(1,2), leq(2,3) produces leq(1,3)" $ do
        prog <- compileOrFail [("order.chr", leqSource)]
        let leqType = lookupType prog (Identifier (Qualified "order" "leq") 2)
        n <- withCHR (toSessionInput prog) leqHostCalls $ do
          tellConstraint (Unqualified "leq") [VInt 1, VInt 2]
          tellConstraint (Unqualified "leq") [VInt 2, VInt 3]
          countAliveByType leqType
        n @?= 3,
      testCase "idempotence: leq(1,2), leq(1,2) removes duplicate" $ do
        prog <- compileOrFail [("order.chr", leqSource)]
        let leqType = lookupType prog (Identifier (Qualified "order" "leq") 2)
        n <- withCHR (toSessionInput prog) leqHostCalls $ do
          tellConstraint (Unqualified "leq") [VInt 1, VInt 2]
          tellConstraint (Unqualified "leq") [VInt 1, VInt 2]
          countAliveByType leqType
        n @?= 1,
      testCase "full cycle: leq(a,b), leq(b,c), leq(c,a) — all removed, all unified" $ do
        prog <- compileOrFail [("order.chr", leqSource)]
        let leqType = lookupType prog (Identifier (Qualified "order" "leq") 2)
        (n, eqAB, eqBC) <- withCHR (toSessionInput prog) leqHostCalls $ do
          a <- newVar
          b <- newVar
          c <- newVar
          tellConstraint (Unqualified "leq") [a, b]
          tellConstraint (Unqualified "leq") [b, c]
          tellConstraint (Unqualified "leq") [c, a]
          n <- countAliveByType leqType
          eqAB <- equal a b
          eqBC <- equal b c
          pure (n, eqAB, eqBC)
        n @?= 0
        assertBool "a and b should be unified" eqAB
        assertBool "b and c should be unified" eqBC
    ]

-- ---------------------------------------------------------------------------
-- Fibonacci surface source
-- ---------------------------------------------------------------------------

-- | Fibonacci over host-call arithmetic.
fibSource :: Text
fibSource =
  ":- module(fib, [fib/2]).\n\
  \:- chr_constraint fib/2.\n\
  \\n\
  \base0 @ fib(0, R) <=> R = 0.\n\
  \base1 @ fib(1, R) <=> R = 1.\n\
  \rec @ fib(N, R) <=> N1 is host:'-'(N, 1), N2 is host:'-'(N, 2), \
  \fib(N1, R1), fib(N2, R2), Tmp is host:'+'(R1, R2), R = Tmp.\n"

-- | A binary host call over two integers.
intBinOp :: String -> (Integer -> Integer -> Integer) -> HostCallFn
intBinOp context op = HostCallFn $ \args -> case args of
  [VInt a, VInt b] -> pure (VInt (op a b))
  vals ->
    error $
      context ++ ": expected 2 Int arguments, got " ++ show (length vals)

-- | Integer @+@ and @-@ for 'fibSource'.
fibHostCalls :: HostCallRegistry
fibHostCalls =
  Map.fromList
    [ ( VM.Name "+",
        intBinOp "+" (+)
      ),
      ( VM.Name "-",
        intBinOp "-" (-)
      )
    ]

fibTests :: TestTree
fibTests =
  testGroup
    "Fibonacci (from surface language)"
    [ testCase "fib 10 = 55" $ do
        prog <- compileOrFail [("fib.chr", fibSource)]
        bindings <-
          runProgramWithGoal typeCheckerProgram prog fibHostCalls "fib:fib(10, R)"
        Map.lookup "R" bindings @?= Just (IntTerm 55)
    ]

-- ---------------------------------------------------------------------------
-- Query visibility
-- ---------------------------------------------------------------------------

-- | A module that exports nothing.
hiddenSource :: Text
hiddenSource =
  ":- module(secret, []).\n\
  \:- chr_constraint hidden/1.\n\
  \\n\
  \hidden(X) <=> true.\n"

-- | A module that exports @visible/1@ but not @internal/1@.
exportedSource :: Text
exportedSource =
  ":- module(pub, [visible/1]).\n\
  \:- chr_constraint visible/1.\n\
  \:- chr_constraint internal/1.\n\
  \\n\
  \visible(X) <=> true.\n\
  \internal(X) <=> true.\n"

-- | A macro that expands to two goals.
macroConjunctionSource :: Text
macroConjunctionSource =
  ":- module(mac, [macro(both/1)]).\n\
  \:- chr_constraint a/1.\n\
  \:- chr_constraint b/1.\n\
  \:- macro both(X) ---> [a(X), b(X)].\n"

-- | A macro that expands to one goal.
macroSingleGoalSource :: Text
macroSingleGoalSource =
  ":- module(mac1, [result/2, macro(single/2)]).\n\
  \:- chr_constraint result/2.\n\
  \:- macro single(X, R) ---> [result(X, R)].\n\
  \\n\
  \result(X, R) <=> R = X.\n"

-- | A macro that expands to no goals.
macroZeroGoalSource :: Text
macroZeroGoalSource =
  ":- module(mac0, [macro(nothing/0)]).\n\
  \:- macro nothing ---> [].\n"

-- | Head variables that are used, repeated, @_@ or underscore-prefixed
-- do not warn; @Unused@ does.
macroUnusedParamSource :: Text
macroUnusedParamSource =
  ":- module(macu, [macro(m/5), macro(n/1)]).\n\
  \:- chr_constraint a/1.\n\
  \:- macro m(X, Y, Y, _, _Z) ---> [a(X)].\n\
  \:- macro n(Unused) ---> [].\n"

-- | A macro that uses itself twice per clause and has no base clause:
-- each of its 2^10 leaves fails to match.
macroBranchErrorSource :: Text
macroBranchErrorSource =
  ":- module(branch).\n\
  \:- chr_constraint r/1.\n\
  \:- macro tree/1.\n\
  \tree(s(X)) ---> [tree(X), tree(X)].\n\
  \r(_) <=> tree(s(s(s(s(s(s(s(s(s(s(0))))))))))).\n"

-- | One of two modules exporting the same @foo/1@.
ambiguousSourceA :: Text
ambiguousSourceA =
  ":- module(modA, [foo/1]).\n\
  \:- chr_constraint foo/1.\n\
  \\n\
  \foo(X) <=> true.\n"

-- | The other module exporting @foo/1@.
ambiguousSourceB :: Text
ambiguousSourceB =
  ":- module(modB, [foo/1]).\n\
  \:- chr_constraint foo/1.\n\
  \\n\
  \foo(X) <=> true.\n"

visibilityTests :: TestTree
visibilityTests =
  testGroup
    "Query visibility"
    [ testCase "unqualified resolves to unique exported constraint" $ do
        cp <- compileOrFail [("pub.chr", exportedSource)]
        let q = Constraint (Unqualified "visible") [VarTerm "X"]
        case resolveQueryConstraint cp q of
          Right (QualifiedConstraint (QualifiedName "pub" "visible") _) -> pure ()
          other ->
            assertFailure $
              "Expected Right (Qualified pub visible), got: " ++ show other,
      testCase "unqualified hidden constraint fails" $ do
        cp <- compileOrFail [("secret.chr", hiddenSource)]
        let q = Constraint (Unqualified "hidden") [VarTerm "X"]
        assertBool
          "Should fail for hidden constraint"
          (isLeft (resolveQueryConstraint cp q)),
      testCase "qualified exported constraint succeeds" $ do
        cp <- compileOrFail [("pub.chr", exportedSource)]
        let q = Constraint (Qualified "pub" "visible") [VarTerm "X"]
        case resolveQueryConstraint cp q of
          Right _ -> pure ()
          Left err -> assertFailure $ "Should succeed: " ++ show err,
      testCase "qualified hidden constraint fails" $ do
        cp <- compileOrFail [("secret.chr", hiddenSource)]
        let q = Constraint (Qualified "secret" "hidden") [VarTerm "X"]
        assertBool
          "Should fail for hidden qualified constraint"
          ( isLeft
              (resolveQueryConstraint cp q)
          ),
      testCase "ambiguous name resolved with qualification" $ do
        cp <-
          compileOrFail
            [ ("a.chr", ambiguousSourceA),
              ("b.chr", ambiguousSourceB)
            ]
        let q = Constraint (Qualified "modA" "foo") [VarTerm "X"]
        case resolveQueryConstraint cp q of
          Right _ -> pure ()
          Left err -> assertFailure $ "Should succeed with qualification: " ++ show err
    ]

-- ---------------------------------------------------------------------------
-- Goal-argument warnings
-- ---------------------------------------------------------------------------

-- | This module and 'goalWarningHiddenSource' each declare a constraint
-- over a constructor type. @exported@ exports its type, so a host goal
-- naming @red@ canonicalizes and the rule fires; @hidden@ does not, so a
-- goal naming @dark@ warns and no rule matches. The pair is what makes
-- the warning worth surfacing: it is the only signal that an otherwise
-- successful run did nothing.
goalWarningSource :: Text
goalWarningSource =
  ":- module(exported, [paint/2, type(col/0)]).\n\
  \:- chr_type col ---> red ; green.\n\
  \:- chr_constraint paint(col, any).\n\
  \paint(red, R) <=> R = 1.\n"

-- | The @hidden@ module of 'goalWarningSource'.
goalWarningHiddenSource :: Text
goalWarningHiddenSource =
  ":- module(hidden, [shade/2]).\n\
  \:- chr_type tone ---> dark ; light.\n\
  \:- chr_constraint shade(tone, any).\n\
  \shade(dark, R) <=> R = 1.\n"

-- | @c(Ctor, R)@ with a bare (unqualified) constructor argument, the
-- shape a host builds.
ctorGoal :: Text -> Text -> Constraint
ctorGoal c ctor =
  Constraint (Unqualified c) [CompoundTerm (Unqualified ctor) [], VarTerm "R"]

-- | 'ctorGoal' for @paint@.
paintGoal :: Text -> Constraint
paintGoal = ctorGoal "paint"

goalWarningTests :: TestTree
goalWarningTests =
  testGroup
    "Goal-argument warnings"
    [ testCase "exported constructor: rule fires, no warnings" $ do
        cp <- compileOrFail [("exported.chr", goalWarningSource)]
        let q = paintGoal "red"
        (bindings, ws) <- runProgramWithGoalDSLWithWarnings cp Map.empty q
        Map.lookup "R" bindings @?= Just (IntTerm 1)
        assertBool ("expected no warnings, got: " ++ show (map displayMsg ws)) (null ws),
      testCase "non-exported constructor: YCHR-20101 and no match" $ do
        cp <- compileOrFail [("hidden.chr", goalWarningHiddenSource)]
        let q = ctorGoal "shade" "dark"
        (bindings, ws) <- runProgramWithGoalDSLWithWarnings cp Map.empty q
        Map.lookup "R" bindings @?= Just Wildcard
        assertBool
          ("expected a YCHR-20101 warning, got: " ++ show (map displayMsg ws))
          (any (("YCHR-20101" `isInfixOf`) . displayMsg) ws)
    ]

-- ---------------------------------------------------------------------------
-- Query-time error paths
-- ---------------------------------------------------------------------------
--
-- 'visibilityTests' above already covers the @Left@/@Right@ split for
-- 'resolveQueryConstraint'. The cases below pin the /rejection variant/
-- for each failure mode (since the user-visible rendering is built by
-- the 'Display' instance on @GoalNotAConstraint@), plus one end-to-end
-- check on the displayed message.

-- | The rejection, or a test failure on success.
leftRejection :: Either GoalRejection b -> IO GoalRejection
leftRejection (Left r) = pure r
leftRejection (Right _) = assertFailure "expected Left, got Right"

queryErrorTests :: TestTree
queryErrorTests =
  testGroup
    "Query errors"
    [ testCase "unknown unqualified constraint → NoSuchConstraint" $ do
        cp <- compileOrFail [("pub.chr", exportedSource)]
        let q = Constraint (Unqualified "nope") [VarTerm "X"]
        r <- leftRejection (resolveQueryConstraint cp q)
        case r of
          NoSuchConstraint -> pure ()
          other -> assertFailure $ "expected NoSuchConstraint, got: " ++ show other,
      testCase "unknown qualified constraint → ConstraintNotExported" $ do
        cp <- compileOrFail [("pub.chr", exportedSource)]
        let q = Constraint (Qualified "pub" "internal") [VarTerm "X"]
        r <- leftRejection (resolveQueryConstraint cp q)
        case r of
          ConstraintNotExported (QualifiedName "pub" "internal") -> pure ()
          other ->
            assertFailure $
              "expected ConstraintNotExported pub:internal, got: " ++ show other,
      testCase "ambiguous unqualified → AmbiguousConstraint lists modules" $ do
        cp <-
          compileOrFail
            [ ("a.chr", ambiguousSourceA),
              ("b.chr", ambiguousSourceB)
            ]
        let q = Constraint (Unqualified "foo") [VarTerm "X"]
        r <- leftRejection (resolveQueryConstraint cp q)
        case r of
          AmbiguousConstraint ms -> do
            assertBool ("expected 'modA' in: " ++ show ms) ("modA" `elem` ms)
            assertBool ("expected 'modB' in: " ++ show ms) ("modB" `elem` ms)
          other -> assertFailure $ "expected AmbiguousConstraint, got: " ++ show other,
      testCase "runProgramWithGoal: wrong-arity constructor throws TypeErrors" $ do
        -- Goals are checked exactly like rule bodies (spec §Type
        -- Checking Procedure): a known constructor at the wrong arity
        -- is the YCHR-60008 type error, not a silent fall-through to
        -- `any`. It must not slip past goal-time checking.
        cp <-
          compileOrFail
            [ ( "opt.chr",
                ":- module(opt, [out/1, type(option/1)]).\n\
                \:- chr_type option(A) ---> none ; some(A).\n\
                \:- chr_constraint out(any).\n"
              )
            ]
        outcome <-
          try @SomeException
            (runProgramWithGoal typeCheckerProgram cp Map.empty "opt:out(some(1, 2))")
        case outcome of
          Left exc -> case fromException exc :: Maybe Error of
            Just err@(TypeErrors _) ->
              assertBool
                ("expected 'YCHR-60008' in: " ++ displayMsg err)
                ("YCHR-60008" `isInfixOf` displayMsg err)
            Just other ->
              assertFailure $
                "expected TypeErrors, got Error:\n" ++ displayMsg other
            Nothing ->
              assertFailure $
                "expected Error, got non-Error exception: " ++ show exc
          Right _ -> assertFailure "expected TypeErrors, got success",
      testCase "runProgramWithGoal: malformed goal throws ParseError" $ do
        cp <- compileOrFail [("pub.chr", exportedSource)]
        outcome <-
          try @SomeException
            ( runProgramWithGoal
                typeCheckerProgram
                cp
                Map.empty
                "this is not a valid goal"
            )
        case outcome of
          Left exc -> case fromException exc :: Maybe Error of
            Just (ParseError _ _) -> pure ()
            Just other ->
              assertFailure $
                "expected ParseError, got Error:\n" ++ displayMsg other
            Nothing ->
              assertFailure $
                "expected ParseError, got non-Error exception: " ++ show exc
          Right _ -> assertFailure "expected exception, got success",
      testCase "runProgramWithGoal: undeclared constraint → GoalNotAConstraint" $ do
        cp <- compileOrFail [("pub.chr", exportedSource)]
        outcome <-
          try @SomeException
            (runProgramWithGoal typeCheckerProgram cp Map.empty "nope(X)")
        case outcome of
          Left exc -> case fromException exc :: Maybe Error of
            Just (GoalNotAConstraint _ NoSuchConstraint) -> pure ()
            Just other ->
              assertFailure $
                "expected GoalNotAConstraint NoSuchConstraint, got Error:\n"
                  ++ displayMsg other
            Nothing ->
              assertFailure $
                "expected Error, got non-Error exception: " ++ show exc
          Right _ ->
            assertFailure "expected an exception for unknown constraint",
      testCase "runProgramWithGoal: macro expanding to a conjunction is rejected" $ do
        cp <- compileOrFail [("mac.chr", macroConjunctionSource)]
        outcome <-
          try @SomeException
            (runProgramWithGoal typeCheckerProgram cp Map.empty "both(5)")
        case outcome of
          Left exc -> case fromException exc :: Maybe Error of
            Just (GoalNotAConstraint _ MacroNotSingleGoal) -> pure ()
            Just other ->
              assertFailure $
                "expected GoalNotAConstraint MacroNotSingleGoal, got Error:\n"
                  ++ displayMsg other
            Nothing ->
              assertFailure $
                "expected Error, got non-Error exception: " ++ show exc
          Right _ ->
            assertFailure
              "expected an exception for a macro goal expanding to several goals",
      testCase "runProgramWithGoal: macro expanding to no goals is rejected" $ do
        cp <- compileOrFail [("mac0.chr", macroZeroGoalSource)]
        outcome <-
          try @SomeException
            (runProgramWithGoal typeCheckerProgram cp Map.empty "nothing")
        case outcome of
          Left exc -> case fromException exc :: Maybe Error of
            Just (GoalNotAConstraint _ MacroNotSingleGoal) -> pure ()
            Just other ->
              assertFailure $
                "expected GoalNotAConstraint MacroNotSingleGoal, got Error:\n"
                  ++ displayMsg other
            Nothing ->
              assertFailure $
                "expected Error, got non-Error exception: " ++ show exc
          Right _ ->
            assertFailure "expected an exception for a macro goal expanding to no goals",
      testCase "runProgramWithQuery: macro expanding to no goals succeeds" $ do
        cp <- compileOrFail [("mac0.chr", macroZeroGoalSource)]
        bindings <- runProgramWithQuery typeCheckerProgram cp Map.empty "nothing."
        bindings @?= Map.empty,
      testCase "a branching recursive macro reports a nested error once" $
        case compileModules stdlib False [("branch.chr", macroBranchErrorSource)] of
          Left (RenameErrors errs) -> length errs @?= 1
          Left other ->
            assertFailure ("expected rename errors, got: " ++ displayMsg other)
          Right _ -> assertFailure "expected a NoMatchingMacroClause error",
      testCase "UnusedMacroParameter: only for a used-once, non-underscore variable" $
        case compileModules stdlib False [("macu.chr", macroUnusedParamSource)] of
          Left err -> assertFailure (show err)
          Right (_, ws) -> do
            let msgs = map displayMsg ws
                unused = filter ("YCHR-20105" `isInfixOf`) msgs
            assertBool
              ("expected exactly one YCHR-20105 warning, got: " ++ show msgs)
              (length unused == 1)
            assertBool
              ("expected the warning to name 'Unused', got: " ++ show unused)
              (all ("'Unused'" `isInfixOf`) unused),
      testCase "runProgramWithGoal: macro expanding to exactly one goal runs normally" $ do
        cp <- compileOrFail [("mac1.chr", macroSingleGoalSource)]
        bindings <- runProgramWithGoal typeCheckerProgram cp Map.empty "single(11, R)"
        Map.lookup "R" bindings @?= Just (IntTerm 11),
      testCase "runProgramWithQuery: one variable scope across the whole query" $ do
        -- The goals of a query share their variable slots (spec §Type
        -- Checking Procedure), so a name two goals mention has one
        -- type. Neither goal below is wrong on its own; together they
        -- demand `int` and `bool` of the same slot. Give each goal its
        -- own scope and this query type-checks.
        cp <-
          compileOrFail
            [ ( "two.chr",
                ":- module(two, [ci/1, cb/1]).\n\
                \:- chr_constraint ci(int).\n\
                \:- chr_constraint cb(bool).\n\
                \\n\
                \ki @ ci(_) <=> true.\n\
                \kb @ cb(_) <=> true.\n"
              )
            ]
        outcome <-
          try @SomeException
            (runProgramWithQuery typeCheckerProgram cp Map.empty "two:ci(X), two:cb(X).")
        case outcome of
          Left exc -> case fromException exc :: Maybe Error of
            Just err@(TypeErrors _) ->
              assertBool
                ("expected 'YCHR-60001' in: " ++ displayMsg err)
                ("YCHR-60001" `isInfixOf` displayMsg err)
            Just other ->
              assertFailure $
                "expected TypeErrors, got Error:\n" ++ displayMsg other
            Nothing ->
              assertFailure $
                "expected Error, got non-Error exception: " ++ show exc
          Right _ -> assertFailure "expected TypeErrors, got success",
      testCase "runProgramWithQuery: parse error in one goal aborts the whole query" $ do
        cp <- compileOrFail [("pub.chr", exportedSource)]
        outcome <-
          try @SomeException
            (runProgramWithQuery typeCheckerProgram cp Map.empty "visible(X), !!bogus!!.")
        case outcome of
          Left exc -> case fromException exc :: Maybe Error of
            Just (ParseError _ _) -> pure ()
            Just other ->
              assertFailure $
                "expected ParseError, got Error:\n" ++ displayMsg other
            Nothing ->
              assertFailure $
                "expected ParseError, got non-Error exception: " ++ show exc
          Right _ -> assertFailure "expected exception, got success"
    ]

-- ---------------------------------------------------------------------------
-- Arity overloading
-- ---------------------------------------------------------------------------

-- | Two constraints that share a name: @foo/1@ and @foo/2@.
arityOverloadSource :: Text
arityOverloadSource =
  ":- module(m, [foo/1, foo/2]).\n\
  \:- chr_constraint foo/1, foo/2.\n\
  \\n\
  \foo(X) <=> X = one.\n\
  \foo(X, Y) <=> X = two, Y = args.\n"

arityOverloadTests :: TestTree
arityOverloadTests =
  testGroup
    "Arity overloading"
    [ testCase "foo/1 and foo/2 are distinct constraints" $ do
        prog <- compileOrFail [("m.chr", arityOverloadSource)]
        bindings1 <- runProgramWithGoal typeCheckerProgram prog Map.empty "m:foo(R)"
        Map.lookup "R" bindings1 @?= Just (CompoundTerm (Unqualified "one") []),
      testCase "foo/2 fires its own rule" $ do
        prog <- compileOrFail [("m.chr", arityOverloadSource)]
        bindings2 <- runProgramWithGoal typeCheckerProgram prog Map.empty "m:foo(R1, R2)"
        Map.lookup "R1" bindings2 @?= Just (CompoundTerm (Unqualified "two") [])
        Map.lookup "R2" bindings2 @?= Just (CompoundTerm (Unqualified "args") [])
    ]

-- ---------------------------------------------------------------------------
-- Multi-goal query body forms
-- ---------------------------------------------------------------------------
--
-- Most existing 'RunTest' cases exercise queries shaped like a single
-- @tell@ — they hit 'D.BodyTell' and the simple expression shapes inside
-- it, but leave the other 'executeBodyGoal' arms in 'YCHR.Run' (BodyTrue,
-- BodyUnify standalone, BodyHostStmt, BodyCall, BodyApply) and the
-- 'evalNestedExpr' shapes for ApplyExpr / FunRefExpr untouched. The cases
-- below pin each of those arms through the public 'runProgramWithQuery'
-- entry point, and pin the user-visible error messages for the runtime
-- unification-failure and unknown-host-function paths.
--
-- All cases assert on the final bindings or on the thrown exception —
-- no store/history introspection.

-- | A constraint and a function for the query-body cases.
qbodySource :: Text
qbodySource =
  ":- module(qbody, [keep/1, fun triple/1]).\n\
  \:- chr_constraint keep/1.\n\
  \:- function triple/1.\n\
  \triple(X) -> host:'*'(X, 3).\n\
  \keep(_) <=> true.\n"

-- | Integer @+@ and @*@.
qbodyHostCalls :: HostCallRegistry
qbodyHostCalls =
  Map.fromList
    [ ( VM.Name "+",
        intBinOp "+" (+)
      ),
      ( VM.Name "*",
        intBinOp "*" (*)
      )
    ]

queryBodyTests :: TestTree
queryBodyTests =
  testGroup
    "Query body forms"
    [ testCase "BodyTrue: 'true, R = 1' binds R" $ do
        prog <- compileOrFail [("qbody.chr", qbodySource)]
        bindings <-
          runProgramWithQuery typeCheckerProgram prog qbodyHostCalls "true, R = 1."
        Map.lookup "R" bindings @?= Just (IntTerm 1),
      testCase "BodyUnify chain: X = 1, Y = X, R = Y" $ do
        prog <- compileOrFail [("qbody.chr", qbodySource)]
        bindings <-
          runProgramWithQuery
            typeCheckerProgram
            prog
            qbodyHostCalls
            "X = 1, Y = X, R = Y."
        Map.lookup "R" bindings @?= Just (IntTerm 1),
      testCase "BodyUnify failure: 1 = 2 raises 'unification failure'" $ do
        prog <- compileOrFail [("qbody.chr", qbodySource)]
        expectErrorContaining "unification failure" $
          runProgramWithQuery typeCheckerProgram prog qbodyHostCalls "1 = 2.",
      testCase "BodyIs re-bind with matching value succeeds" $ do
        prog <- compileOrFail [("qbody.chr", qbodySource)]
        bindings <-
          runProgramWithQuery
            typeCheckerProgram
            prog
            qbodyHostCalls
            "R is 1, R is 1."
        Map.lookup "R" bindings @?= Just (IntTerm 1),
      testCase "BodyIs re-bind with conflicting value raises 'unification failure'" $ do
        prog <- compileOrFail [("qbody.chr", qbodySource)]
        expectErrorContaining "unification failure" $
          runProgramWithQuery typeCheckerProgram prog qbodyHostCalls "R is 1, R is 2.",
      testCase "BodyHostStmt: host:'+'(1, 2) as statement runs and is discarded" $ do
        prog <- compileOrFail [("qbody.chr", qbodySource)]
        bindings <-
          runProgramWithQuery
            typeCheckerProgram
            prog
            qbodyHostCalls
            "host:'+'(1, 2), R = ok."
        Map.lookup "R" bindings @?= Just (CompoundTerm (Unqualified "ok") []),
      testCase "BodyCall: triple(5) as statement runs and is discarded" $ do
        prog <- compileOrFail [("qbody.chr", qbodySource)]
        bindings <-
          runProgramWithQuery
            typeCheckerProgram
            prog
            qbodyHostCalls
            "triple(5), R = ok."
        Map.lookup "R" bindings @?= Just (CompoundTerm (Unqualified "ok") []),
      testCase "BodyApply: '$call'(F, X) as statement runs and is discarded" $ do
        prog <- compileOrFail [("qbody.chr", qbodySource)]
        bindings <-
          runProgramWithQuery
            typeCheckerProgram
            prog
            qbodyHostCalls
            "F = fun(X) -> X end, '$call'(F, 1), R = ok."
        Map.lookup "R" bindings @?= Just (CompoundTerm (Unqualified "ok") []),
      testCase "ApplyExpr in is: R is '$call'(fun triple/1, 4)" $ do
        prog <- compileOrFail [("qbody.chr", qbodySource)]
        bindings <-
          runProgramWithQuery
            typeCheckerProgram
            prog
            qbodyHostCalls
            "R is '$call'(fun triple/1, 4)."
        Map.lookup "R" bindings @?= Just (IntTerm 12),
      testCase "unknown host function raises 'Unknown host function'" $ do
        prog <- compileOrFail [("qbody.chr", qbodySource)]
        expectErrorContaining "Unknown host function" $
          runProgramWithQuery typeCheckerProgram prog qbodyHostCalls "R is host:nope(1).",
      testCase "BodyUnify with FloatExpr RHS binds R to FloatTerm" $ do
        prog <- compileOrFail [("qbody.chr", qbodySource)]
        bindings <- runProgramWithQuery typeCheckerProgram prog qbodyHostCalls "R = 1.5."
        Map.lookup "R" bindings @?= Just (FloatTerm 1.5),
      testCase "BodyUnify with TextExpr RHS binds R to TextTerm" $ do
        prog <- compileOrFail [("qbody.chr", qbodySource)]
        bindings <-
          runProgramWithQuery typeCheckerProgram prog qbodyHostCalls "R = \"hello\"."
        Map.lookup "R" bindings @?= Just (TextTerm "hello")
    ]

-- ---------------------------------------------------------------------------
-- Guard runtime errors
-- ---------------------------------------------------------------------------
--
-- A guard expression that evaluates to a non-boolean is a runtime error. It
-- must render as a user-facing YCHR-60001 anchored at the rule's source
-- location (like other runtime errors), without leaking the internal VM
-- construct 'BFromVal'. The rule frame must be live during guard evaluation
-- for that source location to resolve.

-- | A rule whose guard returns an integer.
guardNonBoolSource :: Text
guardNonBoolSource =
  ":- module(guardbug, [p/1]).\n\
  \:- chr_constraint p/1, q/0.\n\
  \:- function add1/1.\n\
  \add1(X) -> host:'+'(X, 1).\n\
  \p(X) <=> add1(X) | q.\n"

guardErrorTests :: TestTree
guardErrorTests =
  testGroup
    "Guard runtime errors"
    [ testCase "guard evaluating to a non-boolean renders a located YCHR-60001" $ do
        prog <- compileOrFail [("guardbug.chr", guardNonBoolSource)]
        outcome <-
          try @SomeException
            (runProgramWithGoal typeCheckerProgram prog fibHostCalls "guardbug:p(1)")
        case outcome of
          Right _ -> assertFailure "expected a runtime error, got bindings"
          Left exc -> case fromException exc :: Maybe Error of
            Nothing -> assertFailure ("expected a YCHR Error, got: " ++ show exc)
            Just err -> do
              let rendered = displayMsg err
              assertBool ("expected YCHR-60001 in: " ++ rendered) $
                "YCHR-60001" `isInfixOf` rendered
              assertBool ("expected guard message in: " ++ rendered) $
                "guard did not evaluate to a boolean" `isInfixOf` rendered
              assertBool ("expected rule source location in: " ++ rendered) $
                "guardbug.chr:5:" `isInfixOf` rendered
              assertBool ("internal name BFromVal must not leak in: " ++ rendered) $
                not ("BFromVal" `isInfixOf` rendered)
    ]

-- ---------------------------------------------------------------------------
-- Unchecked query preparation
-- ---------------------------------------------------------------------------

-- | A program whose declaration accepts a 'color' argument, so a goal
-- passing an 'int' is a goal-level type error (YCHR-60001) but a
-- perfectly ordinary runtime constraint. 'prepareQuery' and
-- 'prepareQueryUnchecked' must disagree about it.
uncheckedQuerySource :: Text
uncheckedQuerySource =
  ":- module(unchecked, [paint/1, type(color/0)]).\n\
  \:- chr_type color ---> red ; green ; blue.\n\
  \:- chr_constraint paint(color).\n\
  \paint_rule @ paint(_) <=> true.\n"

uncheckedQueryTests :: TestTree
uncheckedQueryTests =
  testGroup
    "Unchecked query preparation"
    [ testCase "prepareQueryUnchecked prepares a goal prepareQuery rejects" $ do
        cp <- compileOrFail [("unchecked.chr", uncheckedQuerySource)]
        checked <-
          try @SomeException (prepareQuery typeCheckerProgram cp "unchecked:paint(42)")
        case checked of
          Right _ -> assertFailure "expected prepareQuery to reject the goal"
          Left exc -> case fromException exc :: Maybe Error of
            Just (TypeErrors _) -> pure ()
            Just other ->
              assertFailure $ "expected TypeErrors, got Error:\n" ++ displayMsg other
            Nothing ->
              assertFailure $ "expected Error, got non-Error exception: " ++ show exc
        unchecked <- try @SomeException (prepareQueryUnchecked cp "unchecked:paint(42)")
        case unchecked of
          Left exc ->
            assertFailure $
              "expected prepareQueryUnchecked to prepare the goal, got: " ++ show exc
          Right prepared -> do
            assertBool
              "expected the query to be prepared"
              (not (null prepared.liftedGoals))
            assertBool "expected no type-check warnings" $
              null [() | TypeCheckWarnings _ <- prepared.warnings]
    ]

-- | A user module named @prelude@ or @host@ is YCHR-16019, also on the
-- DSL path. An ordinary name still compiles.
reservedModuleNameTests :: TestTree
reservedModuleNameTests =
  testGroup
    "Reserved module names"
    [ testCase "a user module named prelude is rejected as ReservedModuleName" $
        case compileParsedModules stdlib True [module' "prelude"] of
          Left (ResolveErrors [Diagnostic _ (AnnP (ReservedModuleName "prelude") _ _) _]) ->
            pure ()
          Left other ->
            assertFailure $ "expected ReservedModuleName, got: " ++ displayMsg other
          Right _ -> assertFailure "expected compilation to fail for a module named prelude",
      testCase "a user module named host is rejected as ReservedModuleName" $
        case compileParsedModules stdlib True [module' "host"] of
          Left (ResolveErrors [Diagnostic _ (AnnP (ReservedModuleName "host") _ _) _]) ->
            pure ()
          Left other ->
            assertFailure $ "expected ReservedModuleName, got: " ++ displayMsg other
          Right _ -> assertFailure "expected compilation to fail for a module named host",
      testCase "an ordinary module name still compiles" $
        case compileParsedModules stdlib True [module' "ordinary"] of
          Right _ -> pure ()
          Left err -> assertFailure $ "expected success, got: " ++ displayMsg err
    ]

-- | A DSL @extend_class_type@ goes through the same checks as the parsed
-- directive.
classTypeExtensionTests :: TestTree
classTypeExtensionTests =
  testGroup
    "DSL class-type extensions"
    [ -- The parsed directive also reports YCHR-16013 here (a closed
      -- function is not a class), so only look for 16005.
      testCase "extending a closed function is ExtendsClosedFunction" $
        case compileParsedModules stdlib True [oc, ext "cl"] of
          Left (ResolveErrors es)
            | or [True | Diagnostic _ (AnnP (ExtendsClosedFunction _) _ _) _ <- es] ->
                pure ()
          Left other ->
            assertFailure $ "expected ExtendsClosedFunction, got: " ++ displayMsg other
          Right _ -> assertFailure "expected compilation to fail",
      testCase "extending an unknown name is UnknownName" $
        case compileParsedModules stdlib True [oc, ext "nosuch"] of
          Left (RenameErrors [Diagnostic _ (AnnP (UnknownName "nosuch" 1) _ _) _]) ->
            pure ()
          Left other ->
            assertFailure $ "expected UnknownName, got: " ++ displayMsg other
          Right _ -> assertFailure "expected compilation to fail"
    ]
  where
    intT = TypeCon (Unqualified "int") []
    strT = TypeCon (Unqualified "string") []
    oc =
      module' "oc"
        `exporting` [function "cl" 1]
        `declaring` [function "cl" 1]
        `withEquations` [equation "cl" [var "X"] [] (var "X")]
    ext target =
      module' "ext"
        `importing` ["oc"]
        `withClassTypeExtensions` [extendClassType target [strT] intT]

-- | A bare @use_module(M)@ naming anything but a supplied module or
-- @prelude@ is 'UnknownModuleImport' (YCHR-10005), on both
-- 'compileModules' (so the REPL and CLI see it) and 'compileParsedModules'
-- (the DSL path).
unknownModuleImportTests :: TestTree
unknownModuleImportTests =
  testGroup
    "Unknown module imports"
    [ testCase "bare use_module of a bundled library is rejected (REPL/CLI path)" $
        expectUnknownModuleImport
          "lists"
          BundledLibraryName
          (compileModules stdlib True [("m.chr", ":- module(m).\n:- use_module(lists).\n")]),
      testCase "DSL importing of a bundled library is rejected" $
        expectUnknownModuleImport
          "lists"
          BundledLibraryName
          (compileParsedModules stdlib True [module' "m" `importing` ["lists"]]),
      testCase "DSL importing of an unknown name is rejected" $
        expectUnknownModuleImport
          "nosuch"
          NoBareImportHint
          (compileParsedModules stdlib True [module' "m" `importing` ["nosuch"]]),
      testCase "DSL importing of a supplied module compiles" $
        case compileParsedModules stdlib True [module' "a", module' "b" `importing` ["a"]] of
          Right _ -> pure ()
          Left err -> assertFailure $ "expected success, got: " ++ displayMsg err,
      -- A module named "host" is both a reserved name (YCHR-16019) and,
      -- with this bad import, a candidate for YCHR-10005. Both entry
      -- points must agree on which fires first.
      testCase "a reserved module name with a bad import is ReservedModuleName (text path)" $
        case compileModules
          stdlib
          True
          [("m.chr", ":- module(host).\n:- use_module(nosuch).\n")] of
          Left (ResolveErrors [Diagnostic _ (AnnP (ReservedModuleName "host") _ _) _]) ->
            pure ()
          Left other ->
            assertFailure $ "expected ReservedModuleName, got: " ++ displayMsg other
          Right _ -> assertFailure "expected compilation to fail",
      testCase "a reserved module name with a bad import is ReservedModuleName (DSL path)" $
        case compileParsedModules stdlib True [(module' "host") `importing` ["nosuch"]] of
          Left (ResolveErrors [Diagnostic _ (AnnP (ReservedModuleName "host") _ _) _]) ->
            pure ()
          Left other ->
            assertFailure $ "expected ReservedModuleName, got: " ++ displayMsg other
          Right _ -> assertFailure "expected compilation to fail"
    ]
  where
    expectUnknownModuleImport name hint result = case result of
      Left (CollectErrors [Diagnostic _ (AnnP (UnknownModuleImport n h) _ _) _])
        | n == name && h == hint ->
            pure ()
      Left other ->
        assertFailure $ "expected UnknownModuleImport, got: " ++ displayMsg other
      Right _ -> assertFailure "expected compilation to fail"

-- | 'compileFiles' reports a missing or unreadable input file as a
-- 'FileReadError' (YCHR-50005).
fileReadTests :: TestTree
fileReadTests =
  testGroup
    "missing input file"
    [ testCase "a missing file is reported, not thrown" $ do
        result <- compileFiles stdlib False ["test/does-not-exist.chr"]
        case result of
          Left (FileReadError path _) -> path @?= "test/does-not-exist.chr"
          Left other -> assertFailure $ "expected FileReadError, got: " ++ displayMsg other
          Right _ -> assertFailure "expected compilation to fail",
      testCase "the error displays YCHR-50005" $ do
        result <- compileFiles stdlib False ["test/does-not-exist.chr"]
        case result of
          Left err ->
            assertBool
              ("expected YCHR-50005 in: " ++ displayMsg err)
              ("YCHR-50005" `isInfixOf` displayMsg err)
          Right _ -> assertFailure "expected compilation to fail",
      testCase "a directory given as input is also a FileReadError" $ do
        result <- compileFiles stdlib False ["test"]
        assertBool "expected compilation to fail" (isLeft result)
    ]

-- ---------------------------------------------------------------------------
-- library(files)
-- ---------------------------------------------------------------------------

-- | Writes then reads a scratch file. Reading alone is a golden test
-- (@test\/golden\/files@); writing needs a path outside the tree.
filesSource :: Text
filesSource =
  ":- module(ft, [round_trip/3]).\n\
  \:- use_module(library(files)).\n\
  \:- chr_constraint round_trip/3.\n\
  \round_trip(P, S, R) <=>\n\
  \    write_file(P, \"old contents, longer\"),\n\
  \    write_file(P, S),\n\
  \    R is read_file(P).\n"

filesLibraryTests :: TestTree
filesLibraryTests =
  testGroup
    "library(files)"
    [ testCase "write_file then read_file gives the string back" $
        roundTrip "héllo\nwörld\n",
      testCase "an empty string round-trips" $
        roundTrip ""
    ]
  where
    roundTrip contents = withScratchFile $ \path -> do
      prog <- compileOrFail [("ft.chr", filesSource)]
      let goal =
            "ft:round_trip(\""
              <> T.pack path
              <> "\", \""
              <> T.replace "\n" "\\n" contents
              <> "\", R)"
      bindings <-
        runProgramWithGoal typeCheckerProgram prog defaultHostCallRegistry goal
      Map.lookup "R" bindings @?= Just (TextTerm contents)
    withScratchFile =
      bracket
        ( do
            dir <- getTemporaryDirectory
            (path, h) <- openTempFile dir "ychr-files.txt"
            hClose h
            pure path
        )
        removeFile
