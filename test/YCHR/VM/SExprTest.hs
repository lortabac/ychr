{-# LANGUAGE OverloadedStrings #-}

-- | Tests for the VM's s-expression format ("YCHR.Internal.VM.SExpr").
module YCHR.VM.SExprTest (tests) where

import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Hedgehog (Gen, Property, annotate, forAll, property, (===))
import Hedgehog.Gen qualified as Gen
import Hedgehog.Range qualified as Range
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertBool, testCase, (@?=))
import Test.Tasty.Hedgehog (testProperty)
import YCHR.Internal.Loc (SourceLoc (..))
import YCHR.Internal.SExpr (SExpr (..), parseSExpr, printSExpr)
import YCHR.Internal.Types qualified as Types
import YCHR.Internal.VM
import YCHR.Internal.VM.SExpr (VMProgram (..), deserialize, serialize, vmVersion)
import YCHR.TestHelpers (emptyProgram, funRefKey, histIds, mkProc)

-- | Round-trip tests for the VM's S-expression serializer over 'VMProgram'.
tests :: TestTree
tests =
  testGroup
    "VM.SExpr"
    [ testGroup "roundtrip" roundtripTests,
      testGroup "format" formatTests,
      testGroup "version" versionTests,
      testGroup "declared counts" countTests,
      testGroup "non-negative slots" nonNegativeSlotTests,
      testGroup
        "generated roundtrip"
        [testProperty "Stmt" prop_stmtRoundtrip]
    ]

-- ---------------------------------------------------------------------------
-- Roundtrip: serialize then deserialize = identity
-- ---------------------------------------------------------------------------

roundtripTests :: [TestTree]
roundtripTests =
  [ testCase "empty program" $ roundtrip emptyProgram,
    testCase "single empty procedure" $
      roundtrip
        ( emptyProgram
            { typeNames = [Types.Unqualified "foo"],
              procedures = [mkProc "foo" [] []]
            }
        ),
    testCase "procedure with params" $
      roundtrip
        ( emptyProgram
            { typeNames = [Types.Unqualified "leq"],
              procedures = [mkProc "tell_leq2" ["X", "Y"] []]
            }
        ),
    testCase "let-val statement" $
      roundtrip (mkProg [LetVal "x" (Lit (IntLit 42))]),
    testCase "let-id statement" $
      roundtrip
        ( mkProg
            [LetId "id" (CreateConstraint (ConstraintType 0) [Lit (IntLit 1)])]
        ),
    testCase "assign-val statement" $
      roundtrip (mkProg [AssignVal "x" (Lit (BoolLit True))]),
    testCase "assign-id statement" $
      roundtrip (mkProg [AssignId "id" (IdVar "other")]),
    testCase "if statement" $
      roundtrip
        ( mkProg
            [ If
                (BFromVal (Var "x"))
                [Return (Lit (BoolLit True))]
                [ Return
                    ( Lit
                        ( BoolLit
                            False
                        )
                    )
                ]
            ]
        ),
    testCase "foreach statement" $
      roundtrip
        ( mkProg
            [ Foreach
                "L1"
                (ConstraintType 0)
                "susp"
                [ IndexCondition (ArgIndex 0) (Var "x"),
                  IndexCondition (ArgIndex 1) (Lit (IntLit 3))
                ]
                [ExprStmt (FieldType (IdVar "susp"))]
            ]
        ),
    testCase "foreach with empty conditions" $
      roundtrip
        ( mkProg
            [ Foreach
                "L2"
                (ConstraintType 1)
                "s"
                []
                [ExprStmt (FieldType (IdVar "s"))]
            ]
        ),
    testCase "continue and break" $
      roundtrip (mkProg [Continue "L1", Break "L2"]),
    testCase "store and kill" $
      roundtrip (mkProg [Store (IdVar "id"), Kill (IdVar "id")]),
    testCase "add-history" $
      roundtrip (mkProg [AddHistory (RuleId 0) (histIds [IdVar "id1", IdVar "id2"])]),
    testCase "trace-fire" $
      roundtrip (mkProg [TraceFire (RuleId 2) [IdVar "id", IdVar "pid"]]),
    testCase "trace-guard" $
      roundtrip (mkProg [TraceGuard]),
    -- The occurrence kind carries the rule's source location, so the
    -- tracer can report where a firing is.
    testCase "occurrence proc kind with a source location" $
      roundtrip
        ( emptyProgram
            { typeNames = [Types.Unqualified "leq"],
              ruleNames = ["transitivity"],
              procedures =
                [ (mkProc "occurrence_leq2_1" ["id"] [])
                    { procKind =
                        PKOccurrence
                          (ConstraintType 0)
                          1
                          (RuleId 0)
                          "transitivity"
                          (SourceLoc "order.chr" 7 3)
                    }
                ]
            }
        ),
    testCase "drain-reactivation-queue" $
      roundtrip
        ( mkProg
            [ DrainReactivationQueue
                "rs"
                [ExprStmt (CallExpr "reactivate_dispatch" [AId (IdVar "rs")])]
            ]
        ),
    testCase "push-frame with spaces, commas and parentheses" $
      roundtrip
        ( mkProg
            [ PushFrame
                ( StackFrame
                    "rule reflexivity"
                    (SourceLoc "mymodule.chr" 4 15)
                    "leq(X, X)"
                )
            ]
        ),
    -- The quoted fields are escaped on the way out and unescaped on the
    -- way back in, so a quote or backslash inside a label, file or
    -- source fragment survives the round-trip.
    testCase "push-frame with quotes and backslashes" $
      roundtrip
        ( mkProg
            [ PushFrame
                ( StackFrame
                    "rule \"q\""
                    (SourceLoc "a\\b.chr" 1 2)
                    "f(\"x\", \\)"
                )
            ]
        ),
    testCase "infinite float literals" $
      roundtrip
        ( mkProg
            [ LetVal "a" (Lit (FloatLit (1 / 0))),
              LetVal "b" (Lit (FloatLit (-1 / 0)))
            ]
        ),
    testCase "NaN float survives print/parse" $
      case parseSExpr (printSExpr (SFloat (0 / 0))) of
        Right (SFloat x) -> assertBool "expected NaN" (isNaN x)
        other -> assertBool ("unexpected: " <> show other) False,
    testCase "negative zero survives print/parse" $
      case parseSExpr (printSExpr (SFloat (-0.0))) of
        Right (SFloat x) -> assertBool "expected -0.0" (isNegativeZero x)
        other -> assertBool ("unexpected: " <> show other) False,
    testCase "special floats print in Scheme spelling" $
      map (printSExpr . SFloat) [0 / 0, 1 / 0, -1 / 0]
        @?= ["+nan.0", "+inf.0", "-inf.0"],
    testCase "-inf as an atom prefix stays an atom" $
      parseSExpr "-inf.0x" @?= Right (SAtom "-inf.0x"),
    testCase "all expression types" $
      roundtrip
        ( mkProg
            [ LetVal "a" (Var "x"),
              LetVal "b" (Lit (IntLit 42)),
              LetVal "b2" (Lit (FloatLit 3.14)),
              LetVal "c" (Lit (AtomLit "foo")),
              LetVal "d" (Lit (TextLit "hello world")),
              LetVal "e" (Lit (BoolLit True)),
              LetVal "f" (Lit (BoolLit False)),
              LetVal "h" (CallExpr "proc" [AVal (Var "a"), AVal (Var "b")]),
              LetVal "i" (HostCall "+" [Var "a", Var "b"]),
              LetVal "j" (EvalDeep (Var "expr")),
              LetVal "k" (EvalIs (Var "expr")),
              LetVal "l" (ApplyClosure (Var "f") [Var "a", Var "b"]),
              LetVal "n" NewVar,
              LetVal "o" (MakeTerm "f" [Var "a", Var "b"]),
              LetVal "q" (GetArg (Var "x") 0),
              LetId "r" (CreateConstraint (ConstraintType 0) [Var "a"]),
              LetId "y" (IdVar "s"),
              LetVal "z" (FieldArg (IdVar "s") (ArgIndex 0)),
              LetVal "z2" (FieldType (IdVar "s")),
              -- Boolean-position expressions exercised through If/BoolExprStmt.
              If (BLit True) [] [],
              If (BNot (BLit False)) [] [],
              If (BAnd (BLit True) (BLit False)) [] [],
              If (BOr (BLit True) (BLit False)) [] [],
              If (BMatchTerm (Var "x") "f" 2) [] [],
              If (BEqual (Var "a") (Var "b")) [] [],
              If (BIdEqual (IdVar "id1") (IdVar "id2")) [] [],
              If (BAlive (IdVar "id")) [] [],
              If (BIsConstraintType (IdVar "s") (ConstraintType 1)) [] [],
              If (BNotInHistory (RuleId 0) (histIds [IdVar "id1", IdVar "id2"])) [] [],
              BoolExprStmt (BUnify (Var "a") (Var "b")),
              If (BFromVal (Var "a")) [] [],
              If (BEvalDeep (BLit True)) [] [],
              If (BSoftGuard (BFromVal (Var "a"))) [] []
            ]
        ),
    testCase "call-expr with zero args" $
      roundtrip (mkProg [ExprStmt (CallExpr "noop" [])]),
    testCase "make-term with zero args" $
      roundtrip (mkProg [LetVal "x" (MakeTerm "nil" [])]),
    testCase "negative integer" $
      roundtrip (mkProg [LetVal "x" (Lit (IntLit (-5)))]),
    testCase "string with special characters" $
      roundtrip (mkProg [LetVal "x" (Lit (TextLit "hello\nworld\t\"quoted\""))]),
    testCase "multi-procedure program" $
      roundtrip
        ( emptyProgram
            { typeNames = [Types.Unqualified "a", Types.Unqualified "b"],
              procedures =
                [ mkProc
                    "tell_a1"
                    ["X"]
                    [ LetId
                        "id"
                        ( CreateConstraint
                            (ConstraintType 0)
                            [ Var
                                "X"
                            ]
                        ),
                      Store (IdVar "id"),
                      ExprStmt (CallExpr "activate_a1" [AId (IdVar "id")])
                    ],
                  mkProc
                    "activate_a1"
                    ["susp"]
                    [ LetId "id" (IdVar "susp"),
                      LetVal "X" (FieldArg (IdVar "susp") (ArgIndex 0)),
                      Return (Lit (BoolLit False))
                    ],
                  mkProc
                    "reactivate_dispatch"
                    ["susp"]
                    [ If
                        ( BIsConstraintType
                            (IdVar "susp")
                            (ConstraintType 0)
                        )
                        [ExprStmt (CallExpr "activate_a1" [AId (IdVar "susp")])]
                        []
                    ]
                ],
              inertTypes = [ConstraintType 1]
            }
        )
  ]

-- | Assert that serializing then deserializing produces the original value.
roundtrip :: Program -> IO ()
roundtrip prog = do
  let vmp = mkVMProg prog
      text = serialize vmp
  assertContains text ("(vm-program (version " <> T.pack (show vmVersion) <> ") ")
  case deserialize text of
    Left e ->
      assertBool
        ( "deserialization failed: "
            <> T.unpack e
            <> "\n\nserialized:\n"
            <> T.unpack text
        )
        False
    Right vmp' -> vmp' @?= vmp

-- ---------------------------------------------------------------------------
-- Format: check that serialized output looks right
-- ---------------------------------------------------------------------------

formatTests :: [TestTree]
formatTests =
  [ testCase "version header serialization" $
      assertContains
        (serializeProg (mkProg []))
        ( "(vm-program (version 4) (program 0 (type-names) 0 (rule-names) "
            <> "(evaluables) (callables) (tellables) (tellables-unqualified) "
            <> "(inert-types) "
        ),
    testCase "var serialization" $
      assertContains
        (serializeProg (mkProg [ExprStmt (Var "x")]))
        ( "(program 0 (type-names) 0 (rule-names) (evaluables) (callables) "
            <> "(tellables) (tellables-unqualified) (inert-types) "
            <> "(procedure \"p\" () (reactivate-dispatch) "
            <> "(expr-stmt (var \"x\"))))"
        ),
    testCase "callables entry serialization" $
      assertContains
        ( serializeProg
            ( mkProgWithCallables
                [Callable (funRefKey "prelude:double" 1) "func_prelude__double1"]
            )
        )
        "(callables (\"/\" \"prelude:double\" 1 \"func_prelude__double1\"))",
    testCase "tellables entry serialization" $
      assertContains
        ( serializeProg
            ( emptyProgram
                { procedures = [mkProc "p" [] []],
                  tellables =
                    [ Tellable
                        (TellableKey {scope = Just "m", functor = "m__c", arity = 2})
                        "tell_m__c2"
                    ]
                }
            )
        )
        "(tellables (\"m\" \"m__c\" 2 \"tell_m__c2\"))",
    testCase "tellables-unqualified entry serialization" $
      assertContains
        ( serializeProg
            ( emptyProgram
                { procedures = [mkProc "p" [] []],
                  tellablesUnqualified =
                    ( Map.fromList
                        [ ( TellableKey {scope = Nothing, functor = "c", arity = 2},
                            UniqueTell "tell_m__c2"
                          )
                        ]
                    )
                }
            )
        )
        "(tellables-unqualified (any \"c\" 2 \"tell_m__c2\"))",
    testCase "an ambiguous tellables-unqualified pair writes one field per candidate" $
      assertContains
        ( serializeProg
            ( emptyProgram
                { procedures = [mkProc "p" [] []],
                  tellablesUnqualified =
                    ( Map.fromList
                        [ ( TellableKey {scope = Nothing, functor = "c", arity = 2},
                            AmbiguousTell
                              [ Types.QualifiedName "m" "c",
                                Types.QualifiedName "n" "c"
                              ]
                          )
                        ]
                    )
                }
            )
        )
        ( "(tellables-unqualified (any \"c\" 2 "
            <> "\"tell_m__c2\" \"tell_n__c2\"))"
        ),
    testCase "tellables entry roundtrip" $
      roundtrip
        ( emptyProgram
            { procedures = [mkProc "p" [] [TellTerm "m" (Var "g") [Var "a"]]],
              tellables =
                [ Tellable
                    (TellableKey {scope = Just "m", functor = "c", arity = 2})
                    "tell_m__c2"
                ]
            }
        ),
    testCase "tellables-unqualified entry roundtrip" $
      roundtrip
        ( emptyProgram
            { procedures = [mkProc "p" [] [TellTerm "m" (Var "g") [Var "a"]]],
              tellablesUnqualified =
                ( Map.fromList
                    [ ( TellableKey {scope = Nothing, functor = "c", arity = 2},
                        AmbiguousTell
                          [ Types.QualifiedName "m" "c",
                            Types.QualifiedName "n" "c"
                          ]
                      )
                    ]
                )
            }
        ),
    testCase "tell-term serialization" $
      assertContains
        (serializeProg (mkProg [TellTerm "m" (Var "g") [Var "a"]]))
        "(tell-term \"m\" (var \"g\") (var \"a\"))",
    testCase "apply-closure serialization" $
      assertContains
        (serializeProg (mkProg [ExprStmt (ApplyClosure (Var "f") [Var "a"])]))
        "(apply-closure (var \"f\") (var \"a\"))",
    testCase "literals inline without wrapper" $ do
      assertContains (serializeProg (mkProg [LetVal "x" (Lit (BoolLit True))])) "true"
      assertContains (serializeProg (mkProg [LetVal "x" (Lit (BoolLit False))])) "false"
      assertContains (serializeProg (mkProg [LetVal "x" (Lit (IntLit 7))])) "(int 7)"
      assertContains
        (serializeProg (mkProg [LetVal "x" (Lit (AtomLit "foo"))]))
        "(atom \"foo\")",
    testCase "new-var is a bare atom" $
      assertContains (serializeProg (mkProg [LetVal "x" NewVar])) "new-var",
    testCase "push-frame quotes its string fields" $
      assertContains
        ( serializeProg
            ( mkProg
                [ PushFrame
                    ( StackFrame
                        "rule reflexivity"
                        (SourceLoc "mymodule.chr" 4 15)
                        "leq(X, X)"
                    )
                ]
            )
        )
        "(push-frame \"rule reflexivity\" 4 15 \"mymodule.chr\" \"leq(X, X)\")",
    testCase "exports and symbol table roundtrip" $
      let vmp =
            VMProgram
              { program =
                  emptyProgram
                    { typeNames = [Types.Qualified "M" "leq", Types.Unqualified "gcd"]
                    },
                exportedSet =
                  Set.fromList
                    [ Types.QualifiedIdentifier "M" "leq" 2,
                      Types.QualifiedIdentifier "M" "gcd" 1
                    ],
                symbolTable =
                  Types.mkSymbolTable
                    [ ( Types.Identifier
                          ( Types.Qualified
                              "M"
                              "leq"
                          )
                          2,
                        Types.ConstraintType 0
                      ),
                      ( Types.Identifier (Types.Unqualified "gcd") 1,
                        Types.ConstraintType 1
                      )
                    ]
              }
          text = serialize vmp
       in case deserialize text of
            Left e -> assertBool ("deserialization failed: " <> T.unpack e) False
            Right vmp' -> vmp' @?= vmp
  ]

-- | Serialize a program with empty exports and symbol table.
serializeProg :: Program -> Text
serializeProg = serialize . mkVMProg

-- | The @(version N)@ header gates deserialization: this binary writes
-- and accepts only version 4, and a unit with no header is version 0.
versionTests :: [TestTree]
versionTests =
  [ testCase "a version-4 program without the optional tables loads" $
      case deserialize versionedProgramText of
        Left e -> assertBool ("deserialization failed: " <> T.unpack e) False
        Right vmp' -> vmp' @?= mkVMProg (mkProg [ExprStmt (Var "x")]),
    testCase "an explicit empty callables entry reads the same" $
      case deserialize
        (T.replace "(evaluables)" "(evaluables) (callables)" versionedProgramText) of
        Left e -> assertBool ("deserialization failed: " <> T.unpack e) False
        Right vmp' -> vmp' @?= mkVMProg (mkProg [ExprStmt (Var "x")]),
    testCase "an explicit empty tellables entry reads the same" $
      case deserialize
        ( T.replace
            "(evaluables)"
            "(evaluables) (callables) (tellables)"
            versionedProgramText
        ) of
        Left e -> assertBool ("deserialization failed: " <> T.unpack e) False
        Right vmp' -> vmp' @?= mkVMProg (mkProg [ExprStmt (Var "x")]),
    testCase "a version-less program is rejected as version 0" $
      assertRejected versionlessProgramText "version 0",
    testCase "a version-2 program is rejected" $
      assertRejected
        (T.replace "(version 4)" "(version 2)" versionedProgramText)
        "version 2",
    testCase "an explicit version 0 is rejected" $
      assertRejected
        (T.replace "(version 4)" "(version 0)" versionedProgramText)
        "version 0",
    testCase "a newer version is rejected" $
      assertRejected
        (T.replace "(version 4)" "(version 5)" versionedProgramText)
        "version 5",
    testCase "the version is checked before the program body" $
      assertRejected
        "(vm-program (version 5) (bogus) (exports) (symbol-table))"
        "version 5",
    testCase "a supported version with a malformed body is a shape error" $
      assertRejected
        "(vm-program (version 4) (bogus) (exports) (symbol-table))"
        "expected (program ...)",
    testCase "a negative version is rejected" $
      assertRejected
        (T.replace "(version 4)" "(version -1)" versionedProgramText)
        "invalid VM version",
    testCase "a malformed version is rejected" $
      assertRejected
        (T.replace "(version 4)" "(version \"one\")" versionedProgramText)
        "expected (version N)",
    testCase "a version header with no argument is rejected" $
      assertRejected
        (T.replace "(version 4)" "(version)" versionedProgramText)
        "expected (version N)",
    testCase "a misplaced version header is rejected" $
      assertRejected
        ( "(vm-program (program 0 (type-names) 0 (rule-names) (evaluables))"
            <> " (version 4) (exports) (symbol-table))"
        )
        "must be the first child",
    testCase "a duplicate version header is rejected" $
      assertRejected
        (T.replace "(version 4)" "(version 4) (version 4)" versionedProgramText)
        "duplicate (version N) header"
  ]

-- | A minimal version-4 unit with one procedure.
versionedProgramText :: Text
versionedProgramText =
  "(vm-program (version 4) (program 0 (type-names) 0 (rule-names) (evaluables) "
    <> "(procedure \"p\" () (reactivate-dispatch) "
    <> "(expr-stmt (var \"x\")))) (exports) (symbol-table))"

-- | 'versionedProgramText' without its version header.
versionlessProgramText :: Text
versionlessProgramText =
  "(vm-program (program 0 (type-names) 0 (rule-names) (evaluables) "
    <> "(procedure \"p\" () (reactivate-dispatch) "
    <> "(expr-stmt (var \"x\")))) (exports) (symbol-table))"

-- ---------------------------------------------------------------------------
-- Declared counts
-- ---------------------------------------------------------------------------

-- | The two integers in the @(program N ...)@ header are redundant with
-- the name lists that follow them: the reader must hold each against its
-- list's length rather than trust either side alone. A unit whose
-- declared count disagrees with its list is malformed and is rejected
-- with the mismatch named.
countTests :: [TestTree]
countTests =
  [ testCase "a declared type count that disagrees with (type-names) is rejected" $
      assertRejected
        ( T.replace
            "(program 0 (type-names)"
            "(program 1 (type-names)"
            versionedProgramText
        )
        "declared type count 1 does not match the 0 entries in (type-names)",
    testCase "a declared rule count that disagrees with (rule-names) is rejected" $
      assertRejected
        (T.replace "0 (rule-names)" "1 (rule-names)" versionedProgramText)
        "declared rule count 1 does not match the 0 entries in (rule-names)",
    -- The matching direction: a consistent header still loads. The
    -- roundtrip tests cover this for non-empty lists; this pins the
    -- empty-list header the format tests assert on.
    testCase "matching zero counts still load" $
      case deserialize versionedProgramText of
        Left e -> assertBool ("deserialization failed: " <> T.unpack e) False
        Right vmp' -> vmp' @?= mkVMProg (mkProg [ExprStmt (Var "x")])
  ]

-- ---------------------------------------------------------------------------
-- Non-negative slots
-- ---------------------------------------------------------------------------

-- | The @Word@ slots of the IR (@GetArg@ index, @FieldArg@'s
-- @ArgIndex@, @BMatchTerm@ arity, and the @Foreach@ condition index).
-- A bare @fromInteger@ would wrap a negative input to a large positive
-- one, so the reader must reject each of them by name.
nonNegativeSlotTests :: [TestTree]
nonNegativeSlotTests =
  [ testCase "a negative get-arg index is rejected" $
      assertRejected
        (programWithStmt "(expr-stmt (get-arg (var \"x\") -1))")
        "get-arg index must be non-negative",
    testCase "a negative field-arg index is rejected" $
      assertRejected
        (programWithStmt "(expr-stmt (field-arg (id-var \"s\") -1))")
        "field-arg index must be non-negative",
    testCase "a negative match arity is rejected" $
      assertRejected
        (programWithStmt "(bool-expr-stmt (bmatch-term (var \"x\") \"f\" -1))")
        "match arity must be non-negative",
    testCase "a negative foreach condition index is rejected" $
      assertRejected
        (programWithStmt "(foreach \"L\" 0 \"s\" ((-1 (int 0))) ())")
        "foreach condition index must be non-negative",
    testCase "an index beyond a machine word is rejected" $
      assertRejected
        (programWithStmt "(expr-stmt (get-arg (var \"x\") 99999999999999999999999))")
        "get-arg index does not fit in a machine word"
  ]

-- | The versioned skeleton with a single statement spliced into
-- procedure @p@'s body.
programWithStmt :: Text -> Text
programWithStmt stmt =
  "(vm-program (version 4) (program 0 (type-names) 0 (rule-names) (evaluables) "
    <> "(procedure \"p\" () (reactivate-dispatch) "
    <> stmt
    <> ")) (exports) (symbol-table))"

-- ---------------------------------------------------------------------------
-- Generated roundtrip
-- ---------------------------------------------------------------------------

-- | Serialize then deserialize a generated 'Stmt'. The hand-written
-- cases above pin one constructor at a time; this property draws a whole
-- statement from a generator that reaches every constructor of 'Stmt'
-- and of every value it nests ('ValExpr', 'IdExpr', 'BoolExpr',
-- 'CallArg', 'Literal', 'StackFrame', 'HistoryIds' and the supporting
-- newtypes), so an encoder or decoder case that is missing or
-- asymmetric fails here rather than during review.
--
-- The generated text fields span the codec's escaping — lowercase
-- letters and digits plus @_@, @.@, @-@, space, quote, backslash,
-- newline and tab — and the double literals stay finite because the
-- printer appends @.0@ to a 'show' with no decimal point and re-parses
-- with 'readMaybe', which NaN and infinities do not survive.
prop_stmtRoundtrip :: Property
prop_stmtRoundtrip = property $ do
  stmt <- forAll genStmt
  let vmp = mkVMProg (mkProg [stmt])
  annotate (T.unpack (serialize vmp))
  deserialize (serialize vmp) === Right vmp

-- | Text for a name, label, atom or source fragment, over the alphabet
-- the string codec has to escape or pass through. Short lengths keep
-- the string content from crowding out the structural cases.
genCodecText :: Gen Text
genCodecText =
  T.pack
    <$> Gen.list
      (Range.linear 0 6)
      ( Gen.choice
          [ Gen.lower,
            Gen.digit,
            Gen.element ['_', '.', '-', ' ', '"', '\\', '\n', '\t']
          ]
      )

-- | A name, possibly with characters that need escaping.
genName :: Gen Name
genName = Name <$> genCodecText

-- | A loop label.
genLabel :: Gen Label
genLabel = Label <$> genCodecText

-- | A rule id, negative ones included.
genRuleId :: Gen RuleId
genRuleId = RuleId <$> Gen.int (Range.linear (-3) 5)

-- | A small constraint type.
genConstraintType :: Gen ConstraintType
genConstraintType = ConstraintType <$> Gen.int (Range.linear 0 4)

-- | An argument index.
genArgIndex :: Gen ArgIndex
genArgIndex = ArgIndex <$> genWord

-- | A non-negative slot, as stored by 'GetArg', 'FieldArg' and
-- 'BMatchTerm'.
genWord :: Gen Word
genWord = Gen.word (Range.linear 0 5)

-- | A propagation-history tuple, built through the compiler's own
-- 'mkHistoryIds' path (here the module's 'histIds' helper) so the
-- generated value carries canonical head-position order.
genHistoryIds :: Gen HistoryIds
genHistoryIds = histIds <$> Gen.list (Range.linear 0 3) genIdExpr

-- | Any literal.
genLiteral :: Gen Literal
genLiteral =
  Gen.choice
    [ IntLit <$> Gen.integral (Range.linear (-1000) 1000),
      FloatLit <$> Gen.double (Range.linearFrac (-1e6) 1e6),
      AtomLit <$> genCodecText,
      TextLit <$> genCodecText,
      BoolLit <$> Gen.bool
    ]

-- | A stack frame with arbitrary text fields.
genStackFrame :: Gen StackFrame
genStackFrame = do
  label <- genCodecText
  file <- genCodecText
  line <- Gen.int (Range.linear 1 10000)
  col <- Gen.int (Range.linear 1 200)
  code <- genCodecText
  pure (StackFrame label (SourceLoc (T.unpack file) line col) code)

-- | Every 'ValExpr' constructor. The recursive cases go through
-- 'Gen.recursive', so nesting is depth-bounded, and 'Gen.small' keeps
-- each nested subterm cheaper than the term that carries it.
genValExpr :: Gen ValExpr
genValExpr =
  Gen.recursive
    Gen.choice
    [ Var <$> genName,
      Lit <$> genLiteral,
      pure NewVar
    ]
    [ CallExpr <$> genName <*> Gen.list (Range.linear 0 3) genCallArg,
      HostCall <$> genName <*> Gen.list (Range.linear 0 3) (Gen.small genValExpr),
      EvalDeep <$> Gen.small genValExpr,
      EvalIs <$> Gen.small genValExpr,
      ApplyClosure
        <$> Gen.small genValExpr
        <*> Gen.list (Range.linear 0 3) (Gen.small genValExpr),
      MakeTerm
        <$> genName
        <*> Gen.list (Range.linear 0 3) (Gen.small genValExpr),
      GetArg <$> Gen.small genValExpr <*> genWord,
      FieldArg <$> Gen.small genIdExpr <*> genArgIndex,
      FieldType <$> Gen.small genIdExpr
    ]

-- | Every 'IdExpr' constructor.
genIdExpr :: Gen IdExpr
genIdExpr =
  Gen.recursive
    Gen.choice
    [IdVar <$> genName]
    [ CreateConstraint
        <$> genConstraintType
        <*> Gen.list (Range.linear 0 3) (Gen.small genValExpr)
    ]

-- | Every 'BoolExpr' constructor.
genBoolExpr :: Gen BoolExpr
genBoolExpr =
  Gen.recursive
    Gen.choice
    [BLit <$> Gen.bool]
    [ BNot <$> Gen.small genBoolExpr,
      BAnd <$> Gen.small genBoolExpr <*> Gen.small genBoolExpr,
      BOr <$> Gen.small genBoolExpr <*> Gen.small genBoolExpr,
      BMatchTerm <$> Gen.small genValExpr <*> genName <*> genWord,
      BEqual <$> Gen.small genValExpr <*> Gen.small genValExpr,
      BIdEqual <$> Gen.small genIdExpr <*> Gen.small genIdExpr,
      BAlive <$> Gen.small genIdExpr,
      BIsConstraintType <$> Gen.small genIdExpr <*> genConstraintType,
      BNotInHistory <$> genRuleId <*> genHistoryIds,
      BUnify <$> Gen.small genValExpr <*> Gen.small genValExpr,
      BFromVal <$> Gen.small genValExpr,
      BEvalDeep <$> Gen.small genBoolExpr,
      BSoftGuard <$> Gen.small genBoolExpr
    ]

-- | A value or id call argument.
genCallArg :: Gen CallArg
genCallArg =
  Gen.choice
    [ AVal <$> Gen.small genValExpr,
      AId <$> Gen.small genIdExpr
    ]

-- | Every 'Stmt' constructor. 'If', 'Foreach' and
-- 'DrainReactivationQueue' are the recursive cases and nest only
-- through 'Gen.recursive'; their bodies are short so a statement stays
-- a readable counterexample when the property fails.
genStmt :: Gen Stmt
genStmt =
  Gen.recursive
    Gen.choice
    [ LetVal <$> genName <*> Gen.small genValExpr,
      LetId <$> genName <*> Gen.small genIdExpr,
      AssignVal <$> genName <*> Gen.small genValExpr,
      AssignId <$> genName <*> Gen.small genIdExpr,
      Continue <$> genLabel,
      Break <$> genLabel,
      Return <$> Gen.small genValExpr,
      ExprStmt <$> Gen.small genValExpr,
      BoolExprStmt <$> Gen.small genBoolExpr,
      Store <$> Gen.small genIdExpr,
      Kill <$> Gen.small genIdExpr,
      AddHistory <$> genRuleId <*> genHistoryIds,
      TellTerm
        <$> genCodecText
        <*> Gen.small genValExpr
        <*> Gen.list (Range.linear 0 3) (Gen.small genValExpr),
      PushFrame <$> genStackFrame,
      TraceFire
        <$> genRuleId
        <*> Gen.list (Range.linear 0 3) (Gen.small genIdExpr),
      pure TraceGuard
    ]
    [ If
        <$> Gen.small genBoolExpr
        <*> Gen.list (Range.linear 0 3) (Gen.small genStmt)
        <*> Gen.list (Range.linear 0 3) (Gen.small genStmt),
      Foreach
        <$> genLabel
        <*> genConstraintType
        <*> genName
        <*> Gen.list
          (Range.linear 0 3)
          (IndexCondition <$> genArgIndex <*> Gen.small genValExpr)
        <*> Gen.list (Range.linear 0 3) (Gen.small genStmt),
      DrainReactivationQueue
        <$> genName
        <*> Gen.list (Range.linear 0 3) (Gen.small genStmt)
    ]

-- ---------------------------------------------------------------------------
-- Helpers
-- ---------------------------------------------------------------------------

-- | Build a minimal program with one procedure containing the given body.
mkProg :: [Stmt] -> Program
mkProg body = emptyProgram {procedures = [mkProc "p" [] body]}

-- | 'mkProg' with a non-empty callables table.
mkProgWithCallables :: [Callable] -> Program
mkProgWithCallables callables =
  emptyProgram {procedures = [mkProc "p" [] []], callables = callables}

-- | Wrap a Program into a VMProgram with empty metadata.
mkVMProg :: Program -> VMProgram
mkVMProg prog =
  VMProgram
    { program = prog,
      exportedSet = Set.empty,
      symbolTable = Types.mkSymbolTable []
    }

-- | Assert that the first text contains the second.
assertContains :: Text -> Text -> IO ()
assertContains haystack needle =
  assertBool
    ("expected " <> show needle <> " in:\n" <> T.unpack haystack)
    (needle `T.isInfixOf` haystack)

-- | Assert that deserialization fails with a message mentioning the
-- given fragment.
assertRejected :: Text -> Text -> IO ()
assertRejected text fragment =
  case deserialize text of
    Left e ->
      assertBool
        ("expected an error mentioning " <> show fragment <> ", got: " <> T.unpack e)
        (fragment `T.isInfixOf` e)
    Right _ ->
      assertBool ("expected deserialization to fail:\n" <> T.unpack text) False
