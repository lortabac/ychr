-- | CHR Virtual Machine — type definitions.
--
-- This module defines the abstract VM that serves as the intermediate
-- representation for the CHR compiler. The VM is a small imperative
-- language with domain-specific instructions for CHR constraint store
-- operations, logical variables, term manipulation, and propagation
-- history management.
--
-- Architecture:
--
--   CHR source (Prolog-compatible syntax)
--     → CHR compiler (Haskell)
--       → VM program (this representation)
--         → Backend: JavaScript code + JS runtime
--         → Backend: Scheme code + Scheme runtime
--         → Backend: Haskell interpreter + Haskell runtime
--
-- Design principles:
--
--   1. The VM instruction set is the complete interface between the
--      compiler and the runtime. The compiler never emits calls to
--      runtime functions by name.
--
--   2. CallExpr is used exclusively for calling compiler-generated
--      procedures (occurrence procedures, activate, tell, etc.).
--
--   3. HostCall is used for calling host language functions (arithmetic,
--      user-written guards and body expressions, etc.).
--
--   4. Logical variables and algebraic terms are opaque values from the
--      VM's perspective. The runtime provides NewVar, Unify, Equal,
--      MakeTerm, MatchTerm, and GetArg as primitives.
--
--   5. Recursion optimizations (trampolining, explicit stack) are the
--      responsibility of each backend, not the VM.
--
--   6. Expressions are split by the kind of value they produce:
--      'ValExpr' produces an ordinary 'Value' (the unification domain),
--      'IdExpr' produces a constraint identifier, and 'BoolExpr'
--      produces a boolean. Constraint identifiers cannot flow into
--      unification or term construction; the operands of conditionals
--      and short-circuiting operators are statically booleans. The
--      bridge from 'ValExpr' to 'BoolExpr' is the explicit 'BFromVal'
--      constructor, which carries a runtime check at the boundary.
module YCHR.Internal.VM.Types
  ( -- * Program structure
    Program (..),
    Procedure (..),
    ProcKind (..),
    Evaluable (..),
    EvaluableKey (..),
    Callable (..),
    CallableKey (..),
    Tellable (..),
    TellableKey (..),
    TellableResolution (..),
    funRefFunctor,
    lambdaClosureFunctor,

    -- * Statements
    Stmt (..),
    IndexCondition (..),

    -- * Expressions
    ValExpr (..),
    IdExpr (..),
    BoolExpr (..),
    CallArg (..),

    -- * Runtime call stack frames
    StackFrame (..),

    -- * Supporting types
    ConstraintType (..),
    RuleId (..),
    HistoryIds,
    mkHistoryIds,
    historyIdsList,
    historyIdsFromSerialized,
    Literal (..),
    ArgIndex (..),
    Name (..),
    Label (..),
  )
where

import Data.List (sortOn)
import Data.Map.Strict (Map)
import Data.String (IsString (..))
import Data.Text (Text)
import Data.Text qualified as T
import YCHR.Internal.Loc (SourceLoc)
import YCHR.Internal.Types (ConstraintType (..), RuleId (..))
import YCHR.Internal.Types qualified as Types

-- | A runtime call stack frame.
--
-- Emitted by the compiler at rule fire and function entry points.
-- The interpreter maintains a stack of these for error reporting.
data StackFrame = StackFrame
  { -- | Human-readable label (e.g. @"rule transitivity"@ or @"function factorial\/1"@).
    label :: Text,
    -- | Source file location.
    sourceLoc :: SourceLoc,
    -- | Pretty-printed source code (from the parsed expression).
    sourceCode :: Text
  }
  deriving (Show, Eq)

-- | A VM program is a collection of named procedures.
--
-- The program header carries no standalone type or rule counts: the
-- number of distinct constraint types is @length typeNames@ and the
-- number of rules is @length ruleNames@, derived from those lists at
-- every use site. Storing a count beside its list would let the two
-- drift; deriving it makes that state unrepresentable.
data Program = Program
  { -- | Source names of constraint types, indexed by the 'ConstraintType'
    -- integer. @typeNames !! i@ is the structured source name of the
    -- type with index @i@. Used by runtime introspection (e.g.
    -- @print_store@) and preserved across VM serialization. Its length
    -- is the program's constraint-type count.
    typeNames :: ![Types.Name],
    -- | Display names of rules, indexed by the 'RuleId' integer.
    -- @ruleNames !! i@ is the source name (or synthetic @__rule_N@
    -- fallback for anonymous rules) of the rule with id @i@. Used
    -- by runtime introspection and preserved across VM serialization.
    -- Its length is the program's rule count.
    ruleNames :: ![Text],
    -- | The procedures that make up the program.
    procedures :: [Procedure],
    -- | Dispatch table for the @is@ deep-evaluator. Maps a
    -- @(functor, arity)@ key (as found on a @VTerm@) to the
    -- mangled procedure name in 'procedures'. One entry per
    -- user-defined function. Used by the runtime to call into
    -- user-defined functions when @is@ walks a dereferenced
    -- compound term.
    --
    -- Host calls are not listed here. A @host:@ term in data
    -- position carries @host__F@ as its functor, so the runtime
    -- decodes that functor to the bare name @F@ and consults its
    -- host-call registry — the same two-tier lookup a declared
    -- function takes first. See 'deepEvalValue' \/
    -- 'callByKey' in @YCHR.Internal.Runtime.Interpreter@ and
    -- @deep-eval-value@ in @scheme\/ychr\/runtime.sls@.
    evaluables :: ![Evaluable],
    -- | Dispatch table for the @'$call'@ closure-apply construct. Maps
    -- a closure's 'CallableKey' (the shape of the closure value itself:
    -- its functor, its identity field, and its declared arity) to the
    -- mangled name of the procedure that implements it in
    -- 'procedures'. One entry per user-defined function — every
    -- function reference a program can build — plus one per lifted
    -- lambda. Consulted by 'ApplyClosure'.
    callables :: ![Callable],
    -- | Dispatch table for the dynamic @tell\/N@ construct 'TellTerm'.
    -- Maps a 'TellableKey' — the calling module, a goal term's functor
    -- and the arity it is told at — to the mangled name of that
    -- constraint's @tell_c@ procedure. Holds entries only for the
    -- modules that contain a 'TellTerm', so a program that never
    -- tells dynamically carries an empty table.
    tellables :: ![Tellable],
    -- | The second tier of the dynamic @tell\/N@ dispatch: the program's
    -- constraints keyed by a bare functor, with no module scope and the
    -- told arity on the key itself. Consulted only when the scoped
    -- lookup misses, the goal's functor is unqualified, and the tell was
    -- written in the prelude, so a goal told by a prelude rule whose own
    -- module cannot name it — @tell_list\/N@ is why the tier exists —
    -- still resolves against the program's constraints as a whole.
    -- Derived from the bare keys the scoped table already resolves, so
    -- it holds exactly what some module could name.
    --
    -- The key is the functor *spelling*, of which a non-ASCII name has
    -- two: 'vmName'-encoded on a compound term, raw on an atom, the same
    -- pair 'buildTellables' registers. Both are present, so a goal
    -- resolves whichever shape it has.
    tellablesUnqualified :: !(Map TellableKey TellableResolution),
    -- | The constraint types that are /inert/: types whose
    -- activation runs no occurrence procedure, because the type has
    -- no occurrences at all or only passive ones. Reactivating such
    -- a constraint can do nothing but re-store it, and @Store@ is
    -- idempotent, so a runtime may skip registering these
    -- suspensions as observers of the variables in their arguments.
    -- This is the trivial instance of the paper's /Delay Avoidance/
    -- optimization. Backends are free to ignore the field: honoring
    -- it changes no result, only the reactivation traffic.
    inertTypes :: ![ConstraintType]
  }
  deriving (Show, Eq)

-- | One entry of 'Program.evaluables'.
data Evaluable = Evaluable
  { key :: !EvaluableKey,
    -- | The procedure that implements the function.
    procName :: !Name
  }
  deriving (Show, Eq)

-- | Dispatch key for the @is@ deep-evaluator. Parallel in structure
-- to 'YCHR.Internal.Types.Identifier', but carries the VM-encoded form of the
-- functor (the same text stored on @VTerm@ values), so dispatch is
-- a direct map lookup with no need to invert
-- 'YCHR.Internal.Compile.Names.encodeText'.
data EvaluableKey = EvaluableKey
  { -- | The VM-encoded functor.
    functor :: !Name,
    -- | The function's arity.
    arity :: !Int
  }
  deriving (Show, Eq, Ord)

-- | One entry of 'Program.callables'.
data Callable = Callable
  { key :: !CallableKey,
    -- | The procedure that implements the function or lambda.
    procName :: !Name
  }
  deriving (Show, Eq)

-- | Dispatch key for the @'$call'@ closure-apply construct: the key
-- derived from the shape of a closure value applied at a given arity.
--
-- A closure value is a compound term whose functor says which kind of
-- callable it is and whose first field is an atom identifying the
-- function or lambda:
--
--   * @'\/'(Identity, Arity)@ — a function reference @fun name\/arity@.
--     The identity is the flattened source name (@module:name@); the
--     declared arity is the second field, and the closure records it
--     because one identity can name several functions of different
--     arities (@call\/2@ and @call\/3@).
--
--   * @__closure(Identity, SourceForm, Capture…)@ — a lifted lambda.
--     The identity is the lifted function's VM name. The closure does
--     not record the arity its source lambda declared, so the arity it
--     is applied at is used instead; the table only holds an entry at
--     the declared arity, so any other arity misses.
--
-- The functor is part of the key so that an ordinary data term whose
-- first argument happens to be a function name (e.g. @pair(double, 1)@)
-- is not mistaken for a callable.
data CallableKey = CallableKey
  { -- | The closure term's functor: 'funRefFunctor' or
    -- 'lambdaClosureFunctor'.
    functor :: !Name,
    -- | The closure's identity field (argument 0).
    identity :: !Name,
    -- | The arity the callable was declared at, as described above.
    arity :: !Int
  }
  deriving (Show, Eq, Ord)

-- | One entry of 'Program.tellables'.
data Tellable = Tellable
  { key :: !TellableKey,
    -- | The constraint's @tell_c@ procedure.
    procName :: !Name
  }
  deriving (Show, Eq)

-- | Dispatch key for the dynamic @tell\/N@ construct 'TellTerm'.
--
-- The functor is the VM-encoded text found on a @VTerm@ or @VAtom@ —
-- the bare name for an unqualified reference (present only when exactly
-- one visible constraint has that name and arity), the mangled
-- @module__name@ for a qualified one — and the arity is the goal term's
-- own argument count plus the arguments 'TellTerm' appends.
--
-- The scope decides which constraints the term may name, by the same
-- visibility rules as a constraint written in that module's source.
-- That is the first tier, and its keys always carry a module. A key
-- with no scope is the second tier: a runtime consults it only after
-- the scoped lookup misses, so a goal a rule cannot name where it is
-- written — a prelude rule's dynamic tell — still resolves against the
-- program.
data TellableKey = TellableKey
  { -- | The module the rule body containing the tell was written in,
    -- or 'Nothing' for the origin-less tier.
    scope :: !(Maybe Text),
    -- | The goal's VM-encoded functor.
    functor :: !Name,
    -- | The total arity, appended arguments included.
    arity :: !Int
  }
  deriving (Show, Eq, Ord)

-- | What 'Program.tellablesUnqualified' knows about one
-- @(functor, arity)@ pair.
--
-- A pair one constraint provides is 'UniqueTell'. A pair several
-- provide is ambiguous, and 'AmbiguousTell' keeps the candidates
-- instead of resolving them by map order; the compiler emits one entry
-- per constraint, so this is the collision case, not the common one.
data TellableResolution
  = -- | Exactly one constraint provides it: its tell procedure.
    UniqueTell !Name
  | -- | Several do. Carries their qualified names, for the error.
    AmbiguousTell ![Types.QualifiedName]
  deriving (Show, Eq)

-- | The functor of a function-reference closure term, @fun name\/arity@.
funRefFunctor :: Name
funRefFunctor = Name (T.pack "/")

-- | The functor of a lifted-lambda closure term, as built by
-- 'YCHR.Internal.Desugar.liftExpr'.
lambdaClosureFunctor :: Name
lambdaClosureFunctor = Name (T.pack "__closure")

-- | A named procedure with parameters and a body.
--
-- The compiler generates procedures for:
--   * @tell_c@: adding a constraint from host language or rule bodies
--   * @activate_c@: trying all occurrences for a constraint
--   * @occurrence_c_j@: checking one occurrence of a constraint
--   * @reactivate_dispatch@: dispatching reactivation by constraint type
--
-- Note: @reactivate_all@ (paper §5.1–5.2) is not generated.  YCHR
-- implements the /Selective Constraint Reactivation/ optimization
-- (paper §5.3, observer pattern): 'Store' registers constraints as
-- observers of their arguments, 'BUnify' populates the reactivation
-- queue for affected constraints, and 'DrainReactivationQueue'
-- processes only those constraints.
data Procedure = Procedure
  { -- | Procedure name
    name :: Name,
    -- | Parameter names
    params :: [Name],
    -- | Body statements
    body :: [Stmt],
    -- | Structural classification of the procedure, set by the compiler
    -- when it builds the procedure. The interpreter reads it to label
    -- trace events without re-parsing the mangled name. Backends that
    -- don't trace ignore it.
    procKind :: !ProcKind
  }
  deriving (Show, Eq)

-- | Structural classification of a generated 'Procedure'.
--
-- Used by the interpreter's tracer (`:trace` in the REPL) to label
-- events with their ωr role without parsing the procedure's mangled
-- name. Each constructor carries the source-level data the tracer
-- needs to render readable output.
--
-- Lifted lambdas use 'PKFunction' with a name beginning with
-- @__lambda_@; the trace formatter recognises the prefix and renders
-- them as @lambda#N@.
data ProcKind
  = -- | @tell_c@: entry point for adding a constraint.
    PKTell !ConstraintType
  | -- | @activate_c@: try all occurrences for a constraint.
    PKActivate !ConstraintType
  | -- | @occurrence_c_j@: the @j@-th occurrence of constraint @c@,
    -- belonging to the rule identified by 'RuleId'. The display name
    -- is carried alongside so the tracer can label events without a
    -- second lookup into 'Program.ruleNames', and the source location
    -- of the rule's head so the tracer can report where it is.
    PKOccurrence !ConstraintType !Int !RuleId !Text !SourceLoc
  | -- | @reactivate_dispatch@: route a reactivated constraint to its
    -- @activate_c@.
    PKReactivateDispatch
  | -- | A user-defined function or lifted lambda. Carries the source
    -- qualified name and arity.
    PKFunction !Types.QualifiedName !Int
  deriving (Show, Eq)

-- | Statements (imperative, side-effecting).
data Stmt
  = -- General control flow

    -- | Bind a local variable to the result of a value expression.
    LetVal Name ValExpr
  | -- | Bind a local variable to the result of an id expression.
    LetId Name IdExpr
  | -- | Mutate an existing value-bound variable.
    AssignVal Name ValExpr
  | -- | Mutate an existing id-bound variable.
    AssignId Name IdExpr
  | -- | Conditional: condition, then-branch, else-branch.
    If BoolExpr [Stmt] [Stmt]
  | -- | Labeled loop over constraint store.
    --
    -- @Foreach label constraintType suspVar indexConditions body@
    --
    -- Iterates over all stored constraints of the given type that
    -- satisfy the index conditions. Each 'IndexCondition' requires
    -- that its argument of the constraint is 'BEqual' to its value.
    --
    -- The current constraint suspension is bound to @suspVar@ in each
    -- iteration; reference it via 'IdVar' inside the body, and use
    -- 'FieldArg'/'FieldType' to access its fields.
    --
    -- The iterator must satisfy the robustness, correctness,
    -- completeness, and weak termination properties as specified
    -- in the CHR compilation literature.
    Foreach Label ConstraintType Name [IndexCondition] [Stmt]
  | -- | Jump to the next iteration of the labeled 'Foreach' loop.
    Continue Label
  | -- | Exit the labeled 'Foreach' loop.
    Break Label
  | -- | Return a value from the current procedure.
    Return ValExpr
  | -- | Evaluate a value expression for its side effects, discard the result.
    ExprStmt ValExpr
  | -- | Evaluate a boolean expression for its side effects, discard the result.
    BoolExprStmt BoolExpr
  | -- Constraint store operations

    -- | Add a constraint suspension to the constraint store.
    -- The argument is a constraint identifier (as returned
    -- by 'CreateConstraint'). This also registers the constraint
    -- as an observer of its arguments for reactivation purposes.
    Store IdExpr
  | -- | Remove a constraint from the constraint store and mark it
    -- as no longer alive.
    Kill IdExpr
  | -- Propagation history

    -- | Record that a rule has fired with the given combination
    -- of constraint identifiers, to prevent redundant re-firing
    -- of propagation rules.
    AddHistory RuleId HistoryIds
  | -- Reactivation

    -- | Process all constraints pending reactivation.
    --
    -- @DrainReactivationQueue suspVar body@
    --
    -- Iterates over the reactivation queue (populated as a side
    -- effect of 'BUnify'), binding each pending constraint suspension
    -- to @suspVar@ (referenced via 'IdVar') and executing @body@.
    -- The body typically dispatches to the appropriate @activate_c@
    -- procedure based on constraint type.
    DrainReactivationQueue Name [Stmt]
  | -- Dynamic tells

    -- | Tell a constraint chosen at run time: the whole of a dynamic
    -- @tell(G, A1, …, Ak)@.
    --
    -- @TellTerm scope goal extraArgs@
    --
    -- The goal is dereferenced; an atom names a constraint with no
    -- arguments of its own, a compound one whose arguments are the
    -- compound's. The extra arguments are appended, and the
    -- 'TellableKey' of the calling module, the functor and the total
    -- arity is resolved through the program's 'tellables' table to the
    -- constraint's tell procedure, which is called with the arguments.
    -- On a miss, an unqualified functor told in the prelude is retried
    -- through 'tellablesUnqualified', so a goal named by the caller of a
    -- prelude rule still resolves. An unbound goal is an instantiation
    -- error; any other goal, or one whose key is in no table, is a
    -- general runtime error.
    TellTerm Text ValExpr [ValExpr]
  | -- Call stack frames

    -- | Push a frame onto the runtime call stack.
    -- Emitted by the compiler at rule fire and function entry points.
    -- The interpreter automatically pops frames when a procedure
    -- returns (save\/restore around 'callProc').
    PushFrame StackFrame
  | -- Trace markers

    -- | A rule is firing on these head constraints.
    --
    -- Only the tracer reads it: it changes nothing, and a backend that
    -- does not trace compiles it away. Every rule's firing block starts
    -- with one, so a plain simplification or simpagation is as visible
    -- as a propagation rule, which would otherwise be the only kind to
    -- report a firing (through its 'AddHistory').
    TraceFire RuleId [IdExpr]
  | -- | A rule occurrence's guard was decided false.
    --
    -- Emitted in the else branch of the guard, so this too only
    -- reports. The guard is the user's and the aggregates; the head
    -- equalities HNF made are tested outside it, with no marker. The
    -- tracer tells a plain failure from a soft one (an unbound
    -- operand, which 'BSoftGuard' turns into @false@) itself,
    -- so the statement carries no payload. That flag is interpreter
    -- state, so the pairing is the compiler's to keep: exactly one
    -- 'TraceGuard' in the else branch of every guard 'If' it builds,
    -- and a program built by hand or decoded from the s-expression
    -- format has to keep it too.
    TraceGuard
  deriving (Show, Eq)

-- | Value-producing expressions: everything that evaluates to an
-- ordinary 'Value' from the unification domain.
data ValExpr
  = -- | Reference to a value-bound variable (local or parameter).
    Var Name
  | -- | A literal value.
    Lit Literal
  | -- | Call a compiler-generated procedure and return its result.
    CallExpr Name [CallArg]
  | -- | Call a host language function. Used for arithmetic operators,
    -- comparisons, and user-written expressions in guards and bodies.
    -- Host functions return values; they cannot return constraint
    -- identifiers.
    HostCall Name [ValExpr]
  | -- | Switch evaluation into deep deref-aware mode for the nested
    -- expression: 'Var' references are dereferenced (following binding
    -- chains) before use, and this mode propagates recursively into
    -- sub-expressions ('CallExpr', 'MakeTerm', etc.). Used for guard
    -- expressions and the non-'Var' right-hand sides of @is@.
    EvalDeep ValExpr
  | -- | Apply a first-class callable (a function reference or a lifted
    -- lambda closure) to arguments: @ApplyClosure closure args@.
    --
    -- The runtime resolves the closure through the program's
    -- 'Program'.'callables' table — one map lookup keyed by the
    -- closure's 'CallableKey' — and calls the procedure it maps to
    -- with any captured values the closure carries, followed by the
    -- arguments. @'$call'(F, A1, …, An)@ compiles to exactly this
    -- lookup and call.
    --
    -- An unbound closure is an instantiation error (so a rule guard
    -- soft-fails and retries after reactivation), and any other value
    -- — or a closure applied at an arity other than the one it was
    -- declared at — is a general @call: no matching closure@ error.
    ApplyClosure ValExpr [ValExpr]
  | -- | The @is@-with-variable-RHS case: evaluate the nested expression
    -- in deep-deref mode and then walk the resulting 'Value' with
    -- 'deepEvalValue' — call every compound whose @(functor, arity)@
    -- names a declared evaluable, and every atom whose text names one at
    -- arity 0 (a zero-arity compound is an atom at run time), rebuild
    -- every other compound. Emitted only for an @is@ (in a rule body or
    -- a function body) whose right-hand side is syntactically a
    -- variable; this is the marker that makes the walker fire for
    -- @R is X@ without affecting guards or other 'EvalDeep' use sites.
    -- See the "Variable RHS in @is@" subsection of the type-system
    -- reference.
    EvalIs ValExpr
  | -- Logical variables

    -- | Create a fresh unbound logical variable.
    NewVar
  | -- Term operations

    -- | Construct a compound term: @MakeTerm functor args@.
    MakeTerm Name [ValExpr]
  | -- | Extract an argument from a compound term by index (0-based).
    GetArg ValExpr Word
  | -- Suspension field access

    -- | Extract a constraint argument from a suspension by index.
    FieldArg IdExpr ArgIndex
  | -- | Extract the constraint type tag from a suspension.
    FieldType IdExpr
  deriving (Show, Eq)

-- | Boolean-producing expressions. Operands of 'If', 'BNot', 'BAnd',
-- and 'BOr' are statically booleans, so the interpreter never has to
-- runtime-check the shape of a boolean condition. The 'BFromVal'
-- constructor is the explicit bridge for a 'ValExpr' (typically a
-- user-defined function call or an arbitrary host call) used in
-- boolean position; it carries a runtime shape check at evaluation.
data BoolExpr
  = -- | Boolean literal.
    BLit Bool
  | -- | Logical negation.
    BNot BoolExpr
  | -- | Logical conjunction (short-circuiting).
    BAnd BoolExpr BoolExpr
  | -- | Logical disjunction (short-circuiting).
    BOr BoolExpr BoolExpr
  | -- | Check whether a value is a compound term with the given
    -- functor and arity: @BMatchTerm expr functor arity@.
    BMatchTerm ValExpr Name Word
  | -- | Check equality of two terms (ask semantics). No mutation.
    -- Uses Prolog @==@ semantics: two distinct unbound variables
    -- are not equal.
    BEqual ValExpr ValExpr
  | -- | Compare two constraint identifiers for equality.
    BIdEqual IdExpr IdExpr
  | -- | Check whether a constraint (identified by its constraint
    -- identifier) is still alive in the constraint store.
    BAlive IdExpr
  | -- | Check whether a constraint suspension has the given type.
    -- Used for dispatching in the reactivation procedure.
    BIsConstraintType IdExpr ConstraintType
  | -- | Check that a rule has not previously fired with the given
    -- combination of constraint identifiers.
    BNotInHistory RuleId HistoryIds
  | -- | Unify two terms (tell semantics). Returns a boolean indicating
    -- success. May mutate logical variables as a side effect. On
    -- success, also pushes affected constraints onto the reactivation
    -- queue (see 'DrainReactivationQueue').
    BUnify ValExpr ValExpr
  | -- | Bridge from 'ValExpr' to 'BoolExpr'. Used for value expressions
    -- whose result the compiler cannot statically prove is a boolean
    -- (e.g. user-defined function calls in guards, host calls whose
    -- return kind isn't recorded). Runtime-checks that the wrapped
    -- value evaluates to 'VBool'.
    BFromVal ValExpr
  | -- | Switch evaluation into deep deref-aware mode for the nested
    -- boolean expression. Mirrors 'EvalDeep' for 'BoolExpr': any
    -- 'ValExpr' or 'IdExpr' payloads inside the nested expression
    -- are evaluated in deep-deref mode.
    BEvalDeep BoolExpr
  | -- | Evaluate the nested boolean expression under a soft-failure
    -- boundary: an /instantiation/ error raised inside it (a
    -- computation demanded the value of an unbound logical variable)
    -- yields 'False' instead of aborting. Every other runtime error,
    -- and all control flow, propagates unchanged.
    --
    -- Emitted around rule-occurrence guard residuals, so that a guard
    -- that cannot yet be decided simply does not fire the rule; when
    -- the offending variable is later bound, constraint reactivation
    -- retries the occurrence.
    BSoftGuard BoolExpr
  deriving (Show, Eq)

-- | Constraint-identifier-producing expressions.
--
-- Constraint identifiers are produced in only two ways: by
-- 'CreateConstraint', or by referencing an id-bound variable
-- ('IdVar' — populated by the parameter list, 'Foreach',
-- 'DrainReactivationQueue', or a 'LetId' binding).
data IdExpr
  = -- | Reference to an id-bound variable (local or parameter).
    IdVar Name
  | -- | Create a new constraint suspension with the given type and
    -- arguments. Returns a constraint identifier. The constraint
    -- is not yet stored; use 'Store' to add it to the constraint store.
    CreateConstraint ConstraintType [ValExpr]
  deriving (Show, Eq)

-- | Procedure-call argument. Procedures may take a heterogeneous
-- mix of value and id parameters; this wrapper makes the kind
-- explicit at every call site.
data CallArg
  = AVal ValExpr
  | AId IdExpr
  deriving (Show, Eq)

-- | Literal values.
data Literal
  = -- | Integer literal. Arbitrary precision; the runtime carries
    -- 'Integer' end to end so user programs cannot silently overflow.
    IntLit Integer
  | -- | Floating-point literal.
    FloatLit Double
  | -- | Atom literal (symbolic constant).
    AtomLit Text
  | -- | Text (string) literal.
    TextLit Text
  | -- | Boolean literal.
    BoolLit Bool
  deriving (Show, Eq)

-- | Zero-based index into a constraint's argument list.
--
-- The field is a 'Word' so that a negative index is unrepresentable.
-- Producers enumerate argument positions, so every constructed value
-- is necessarily non-negative.
newtype ArgIndex = ArgIndex Word
  deriving (Show, Eq)

-- | The constraint identifiers a propagation-history entry is keyed
-- on, in canonical order.
--
-- This is a /head-position-indexed tuple/, not a set. For
-- @leq(X,Y), leq(Y,Z) ==> leq(X,Z)@ the matches @(c1,c2)@ and
-- @(c2,c1)@ are distinct firings and both must happen, so collapsing
-- the two into one key would silently suppress a firing. What must be
-- canonical is something weaker: every occurrence procedure of the
-- same rule has to spell the same match with the ids in the same
-- order — head position 0 first, then 1, and so on — or the same
-- match reached from a different active occurrence would key to a
-- different entry and the rule would fire twice.
--
-- 'mkHistoryIds' is the only ordinary way to make one, and it
-- establishes the order from the caller's position keys; consumers
-- read the tuple back with 'historyIdsList'.
newtype HistoryIds = HistoryIds [IdExpr]
  deriving (Show, Eq)

-- | Build a 'HistoryIds' from position-tagged constraint identifiers.
-- The compiler passes head positions as the keys; the result is
-- ordered by them.
mkHistoryIds :: (Ord k) => [(k, IdExpr)] -> HistoryIds
mkHistoryIds = HistoryIds . map snd . sortOn fst

-- | The constraint identifiers, in canonical head-position order.
historyIdsList :: HistoryIds -> [IdExpr]
historyIdsList (HistoryIds ids) = ids

-- | Rebuild a 'HistoryIds' from an already-canonical list.
--
-- This is the deserialization trust boundary and its only intended
-- caller is "YCHR.Internal.VM.SExpr": a VM program read back from its
-- S-expression form was written by a compiler that had already
-- ordered the tuple, and the head positions the order came from are
-- not part of the serialized form. Use 'mkHistoryIds' to build a
-- fresh tuple.
historyIdsFromSerialized :: [IdExpr] -> HistoryIds
historyIdsFromSerialized = HistoryIds

-- | One index condition of a 'Foreach': argument @argIndex@ of the
-- constraint must be 'BEqual' to @expectedValue@.
data IndexCondition = IndexCondition
  { argIndex :: !ArgIndex,
    expectedValue :: !ValExpr
  }
  deriving (Show, Eq)

-- | Variable or procedure name.
newtype Name = Name {unName :: Text}
  deriving (Show, Eq, Ord)

instance IsString Name where fromString = Name . T.pack

-- | Label for 'Foreach' loops, used with 'Continue' and 'Break'.
newtype Label = Label {unLabel :: Text}
  deriving (Show, Eq, Ord)

instance IsString Label where fromString = Label . T.pack
