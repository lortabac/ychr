{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Haskell interpreter for CHR VM programs.
--
-- Executes VM programs directly using the 'Chr' runtime monad. The
-- 'Chr' monad reads a 'SessionEnv' that bundles the constraint store,
-- propagation history, reactivation queue, unification-variable
-- counter, interpreter call stack, the procedure map and the host-call
-- registry. Per-procedure-call local variables ('Env') live in a
-- mutable cell array threaded through 'InterpM', a flat newtype over
-- @Env -> Chr@ (see its own note for why it is not a 'ReaderT'): the
-- array is mutable, so state changes survive the exception-driven
-- catches that remain ('BSoftGuard') and no enclosing 'IORef' is
-- needed.
--
-- Non-local control flow ('Return', labelled 'Continue', 'Break') is
-- implemented /without/ exceptions: statement execution returns an
-- explicit 'Signal', 'execStmts' short-circuits on a non-'SFall'
-- signal, 'execForeach' consumes the labels it owns, and 'callProc'
-- consumes 'SRet'. Only genuine errors ('RuntimeErrorThrown') and
-- asynchronous exceptions still unwind through 'IO'.
module YCHR.Internal.Runtime.Interpreter
  ( -- * Public API
    interpret,
    HostCallFn (..),
    HostCallRegistry,
    baseHostCallRegistry,

    -- * Deep-eval walker (shared with the query-time evaluator)
    deepEvalValue,

    -- * Closure application (shared with the query-time driver)
    applyClosure,

    -- * Tracing helpers (shared with the query-time driver)
    emitTrace,
    snapshotValue,
    snapshotValues,
    constraintTypeLabel,
    lookupRuleName,

    -- * Internal (for testing)
    callProc,
    bindParams,
    unit,
  )
where

import Control.Exception
  ( SomeException,
    bracket,
    displayException,
    throwIO,
    try,
  )
import Control.Monad (unless, void, when)
import Control.Monad.IO.Class (MonadIO (liftIO))
import Control.Monad.Trans.Reader (ask)
import Data.Array (bounds, inRange, (!))
-- The environment's cell reads and writes. They are the class's
-- `unsafe` operations because the index is in range by construction
-- (see 'Env'), and `Data.Array.Base` is where both the GHC `array` and
-- `array-mhs` expose them: `Data.Array.IO` re-exports only the
-- bounds-checking `readArray`/`writeArray`.
import Data.Array.Base (unsafeRead, unsafeWrite)
import Data.Array.IO (IOArray, newArray)
import Data.Foldable (toList)
import Data.IORef
  ( atomicModifyIORef',
    modifyIORef',
    readIORef,
    writeIORef,
  )
import Data.IntMap.Strict qualified as IntMap
import Data.IntSet (IntSet)
import Data.IntSet qualified as IntSet
import Data.List.NonEmpty (NonEmpty (..))
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import YCHR.Internal.Interpreter.Slots
  ( CallTarget (..),
    ProcIx (..),
    SIndexCondition (..),
    Slot,
    SlotBoolExpr (..),
    SlotCallArg (..),
    SlotIdExpr (..),
    SlotProc (..),
    SlotStmt (..),
    SlotValExpr (..),
  )
import YCHR.Internal.Loc (SourceLoc)
import YCHR.Internal.Meta
  ( FunRefLookup (..),
    decodeMangled,
    decodeName,
    flatToName,
    lookupFunRef,
    valueToTerm,
  )
import YCHR.Internal.Pretty (prettyTerm)
import YCHR.Internal.Runtime.Error
  ( RuntimeErrorKind (..),
    RuntimeErrorThrown (..),
    closureNoMatchError,
    closureUnboundError,
    instantiationErrorS,
    isControlException,
    runtimeError',
    runtimeErrorS,
    tellAmbiguousError,
    tellNotAGoalError,
    tellNotVisibleError,
    tellUnboundError,
  )
import YCHR.Internal.Runtime.History (addHistory, notInHistory)
import YCHR.Internal.Runtime.Monad
  ( Chr,
    HostCallFn (..),
    HostCallRegistry,
    SessionEnv (..),
    initSessionEnv,
    programSessionConfig,
    runChr,
  )
import YCHR.Internal.Runtime.Monad qualified as Config (SessionConfig (..))
import YCHR.Internal.Runtime.Reactivation (drainQueue, enqueueObservers)
import YCHR.Internal.Runtime.Registry
  ( baseHostCallRegistry,
    isListFunctor,
    isVar,
    unit,
  )
import YCHR.Internal.Runtime.Store
  ( IndexProbe (..),
    Suspension (..),
    aliveConstraint,
    candidateSuspensionsAmong,
    createConstraint,
    getConstraintArg,
    getConstraintType,
    getStoreSnapshot,
    idEqual,
    indexedPositionsFor,
    isConstraintType,
    isSuspAlive,
    killConstraint,
    lookupSusp,
    storeConstraint,
    suspArg,
  )
import YCHR.Internal.Runtime.Trace (OccCtx (..), TraceEvent (..))
import YCHR.Internal.Runtime.Types (CallVal (..), SuspensionId, Value (..))
import YCHR.Internal.Runtime.Var
  ( deref,
    equal,
    getArg,
    groundKey,
    makeTerm,
    matchTerm,
    newVar,
    unify,
  )
import YCHR.Internal.Types (Term (..))
import YCHR.Internal.Types qualified as Types
import YCHR.Internal.VM

-- ---------------------------------------------------------------------------
-- Types
-- ---------------------------------------------------------------------------

-- | One local slot's contents: a value, a constraint id, or nothing.
--
-- A call's environment is one cell per slot rather than a value map and
-- an id map, because the slot phase
-- ("YCHR.Internal.Interpreter.Slots") numbers both kinds from one
-- per-procedure counter and the VM IR guarantees a local is bound in
-- only one of the two ways. 'CellEmpty' is a slot nothing has written
-- yet, which is what a reference whose name no binder in scope covers
-- reads: that is how the interpreter keeps its "unbound variable"
-- runtime error rather than failing in the phase.
data Cell
  = CellEmpty
  | CellValue !Value
  | CellId !SuspensionId

-- | A procedure call's local environment: one mutable cell per slot,
-- sized by 'SlotProc.slotProcSlots' and written in place, so a binding
-- neither rebuilds a map nor allocates a new environment.
--
-- The array is shared by everything that runs in the call — a nested
-- 'execStmts', the body a loop runs per candidate, and the
-- 'catchInstantiation' boundary behind 'BSoftGuard' — so a write made
-- before a guard failure is visible afterwards.
type Env = IOArray Int Cell

-- | Allocate a call's environment. Slot @i@ is drawn from
-- @0 .. slotProcSlots - 1@, so that range is the whole array; a
-- procedure with no slots gets one cell that nothing reads, because
-- MicroHs's array allocator takes a zero size through an unsigned
-- @size - 1@, which is not worth relying on.
newEnv :: Int -> IO Env
newEnv slots = newArray (0, max 1 slots - 1) CellEmpty

-- | How a statement (or a statement list) finished.
--
-- 'SFall' means "fell through to the next statement"; the other three
-- are the VM's non-local jumps. They are returned, not thrown:
-- 'execStmts' stops at the first non-'SFall' signal and hands it
-- outwards, 'execForeach' consumes the 'SCont' / 'SBrk' carrying its
-- own label, and 'callProc' consumes 'SRet'. A signal that reaches
-- 'callProc' without an owner is a compiler bug and becomes a runtime
-- error.
data Signal
  = SFall
  | SRet !Value
  | SCont !Label
  | SBrk !Label

-- | The interpreter's local stack: the call's 'Env' array threaded above
-- 'Chr'. The array is mutable, so the state changes made before a
-- 'BSoftGuard' failure survive the catch and a soft-failed guard keeps
-- whatever bindings it made before failing.
--
-- A flat @newtype@ over @Env -> Chr@ rather than a 'ReaderT', and
-- deliberately so. MicroHs ignores @{-\# INLINE \#-}@ and does not
-- unbox, so a class-method @ask@ stays a dictionary selection and a
-- call: a micro-benchmark of this module's statement shape — five cell
-- reads, three writes and a trace-flag read per statement, through a
-- 'ReaderT' versus through a plain function argument — costs 412
-- reductions per statement against 267, for an identical program. The
-- instances below are the whole 'ReaderT' surface this module uses.
newtype InterpM a = InterpM (Env -> Chr a)

instance Functor InterpM where
  fmap f (InterpM m) = InterpM (\env -> fmap f (m env))

instance Applicative InterpM where
  pure x = InterpM (\_ -> pure x)
  InterpM f <*> InterpM x = InterpM (\env -> f env <*> x env)

instance Monad InterpM where
  InterpM m >>= k = InterpM (\env -> m env >>= \a -> runInterpM (k a) env)

instance MonadIO InterpM where
  liftIO io = InterpM (\_ -> liftIO io)

-- | Run an 'InterpM' action against a call's environment.
runInterpM :: InterpM a -> Env -> Chr a
runInterpM (InterpM m) env = m env

-- | The local 'Env' an 'InterpM' action runs against. Thanks to the flat
-- representation this is the environment itself rather than a
-- 'Reader' lookup: a helper that needs the environment pays a function
-- application rather than a dictionary selection.
interpEnv :: InterpM Env
interpEnv = InterpM (\env -> pure env)

-- ---------------------------------------------------------------------------
-- Lifting
-- ---------------------------------------------------------------------------

-- | Run a 'Chr' action in 'InterpM'. The single lift this stack needs;
-- named so call sites read as "do this in the session".
liftChr :: Chr a -> InterpM a
liftChr action = InterpM (\_ -> action)

-- ---------------------------------------------------------------------------
-- Public API
-- ---------------------------------------------------------------------------

-- | Interpret a VM program by calling a named procedure with the given
-- value arguments. Builds a fresh 'SessionEnv' for the program and
-- runs the call inside it.
--
-- The program is lowered into the interpreter's slot phase here. Entry
-- points that go through 'YCHR.Internal.Runtime.Session.withCHR' lower
-- once per compiled program instead ('CompiledProgram.slotProgram');
-- this one lowers per call, which is what the test-facing signature
-- buys and what a hand-built 'Program' in a test expects.
interpret :: Program -> HostCallRegistry -> Name -> [Value] -> IO Value
interpret prog hostCalls entryName args = do
  -- 'Config.' picks the 'SessionConfig' field over the 'SessionEnv' one.
  env <- initSessionEnv (programSessionConfig prog) {Config.hostCalls = hostCalls}
  runChr (callProc entryName (map CVal args)) env

-- ---------------------------------------------------------------------------
-- Env helpers
-- ---------------------------------------------------------------------------

-- | Read the cell a slot holds. The index is in range by construction:
-- the array was sized by 'SlotProc.slotProcSlots' and the slot came out
-- of the same walk ("YCHR.Internal.Interpreter.Slots").
readCell :: Slot -> InterpM Cell
readCell slot = do
  cells <- interpEnv
  liftIO (unsafeRead cells slot)

-- | Write a slot's cell in place.
writeCell :: Slot -> Cell -> InterpM ()
writeCell slot cell = do
  cells <- interpEnv
  liftIO (unsafeWrite cells slot cell)

-- | Run @action@ against a call's environment. The environment is
-- already a mutable array built for this call ('newEnv'), so nothing
-- has to be allocated here.
withFreshEnv :: Env -> InterpM a -> Chr a
withFreshEnv env action = runInterpM action env

-- ---------------------------------------------------------------------------
-- Session helpers
-- ---------------------------------------------------------------------------

lookupProc :: Name -> Chr (Maybe SlotProc)
lookupProc name = do
  SessionEnv {procMap} <- ask
  pm <- liftIO (readIORef procMap)
  pure (Map.lookup name pm)

lookupHostCall :: Name -> Chr (Maybe HostCallFn)
lookupHostCall name = do
  SessionEnv {hostCalls} <- ask
  pure (Map.lookup name hostCalls)

-- | Push a frame onto the session call stack. Deliberately does /not/
-- truncate: see 'maxCallStackDepth', which is applied where the stack
-- is read instead.
pushFrame :: StackFrame -> Chr ()
pushFrame frame = do
  SessionEnv {callStack} <- ask
  liftIO $ modifyIORef' callStack (frame :)

-- | Save the call stack, run @action@, and restore the saved frames
-- on the normal exit path.
--
-- The restore is /not/ exception-safe, on purpose: a @bracket@ here
-- costs a mask plus a handler frame on every single procedure call,
-- which is the interpreter's hottest path. What matters instead is
-- that every place which catches a 'RuntimeErrorThrown' and keeps
-- using the same 'SessionEnv' restores the stack itself:
--
--   * 'catchInstantiation' (backing 'BSoftGuard') snapshots and
--     restores around its own @try@. This is the only catch that
--     genuinely resumes execution in the same session, so it is the
--     only one where the restore is load-bearing.
--   * @YCHR.Run.convertRuntimeErrorChr@ restores at the query
--     boundary, as defence in depth — see its own note.
--   * @YCHR.Internal.Runtime.Search.hostRunChrSession@ needs
--     nothing: the forked session has its own @callStack@ ref.
--
-- Everywhere else a caught runtime error ends the session outright.
-- An asynchronous exception may leave frames behind, but the
-- computation it interrupts is dying anyway.
withSavedCallStack :: Chr a -> Chr a
withSavedCallStack action = do
  SessionEnv {callStack} <- ask
  saved <- liftIO (readIORef callStack)
  r <- action
  liftIO (writeIORef callStack saved)
  pure r

{- Note [Soft guard catch safety]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'catchInstantiation' turns an instantiation failure raised anywhere
inside a rule-occurrence guard into 'False'. Swallowing an exception is
only sound because of four properties of that position:

  * Guard residuals do not tell (see dev-docs/INVARIANTS.md §4). No
    'BUnify', 'Store', 'Kill' or 'AddHistory' is reachable from a
    guard — not directly, and not through a called function, whose
    body has no tell forms either. So a guard abandoned half-way
    leaves the store, the propagation history and the reactivation
    queue exactly as it found them. There is nothing to undo.

    This covers the runtime's own bookkeeping, which is what the catch
    depends on. It does not cover a 'HostCall' in the guard: a host
    function gets the session and can bind shared logical-variable
    cells, and the search entry points do, to their goal's variables.
    But such a binding survives a guard that merely evaluates to
    'False' just the same, so the catch adds no exposure that guard
    failure did not already have.

  * The call stack is restored. 'withSavedCallStack' only restores on
    the normal exit path, so 'catchInstantiation' snapshots and
    restores the stack around its own @try@; the frames pushed by a
    guard call that threw are gone by the time the handler returns.

  * The propagation history is untouched. 'AddHistory' is emitted
    inside the fire block, after the guard, so a soft-failed guard
    leaves nothing that would block the retry after reactivation.

  * It writes exactly one thing of its own: 'traceGuardDelayed', so the
    tracer can report the decision as delayed rather than rejected. The
    compiler puts a single 'TraceGuard' in the same guard's else
    branch, and that statement reads the flag and clears it in one
    step. The read sits inside 'emitTrace', though, so it does not
    happen while tracing is off: an untraced soft failure leaves the
    flag set until the next traced guard, which is why every site that
    installs a handler clears it first (see 'withTraceHandler'). With
    that reset the flag describes one decision and outlives nothing.

'run_chr_session' keeps its own, wider boundary: it runs an isolated
sub-session and maps every failure to 'False', rolling the sub-session
back as it does. That is unrelated to this catch and unaffected by it.
-}

-- | Evaluate a boolean action under a soft-failure boundary: an
-- 'InstantiationError' becomes 'False' and every other runtime error
-- propagates. Backs the 'BSoftGuard' VM form; see
-- @Note [Soft guard catch safety]@ for why the catch is sound.
--
-- Uses 'try' at the 'IO' layer so state changes made before the throw
-- survive the catch. The call stack is snapshotted and restored here,
-- because this is the one catch that resumes in the same session and
-- 'withSavedCallStack' does not restore on the exceptional path.
catchInstantiation :: Chr Bool -> Chr Bool
catchInstantiation m = do
  env <- ask
  saved <- liftIO (readIORef env.callStack)
  r <- liftIO (try (runChr m env))
  case r of
    Right b -> pure b
    Left e@(RuntimeErrorThrown kind _ _)
      | kind == InstantiationError -> do
          liftIO $ do
            writeIORef env.callStack saved
            -- For the tracer: this guard is delayed, not rejected. The
            -- 'TraceGuard' that follows the enclosing 'If' reads and
            -- clears it.
            writeIORef env.traceGuardDelayed True
          pure False
      | otherwise -> liftIO (throwIO e)

-- ---------------------------------------------------------------------------
-- Tracing helpers
-- ---------------------------------------------------------------------------

-- | Emit a 'TraceEvent' if a handler is installed. The event is built
-- lazily — when tracing is off, the action passed in is not run, so
-- callers can place expensive snapshotValues (e.g. 'valueToTerm' walks)
-- inside it without paying the cost when tracing is disabled.
emitTrace :: Chr TraceEvent -> Chr ()
emitTrace mkEv = do
  env <- ask
  mh <- liftIO (readIORef env.traceHandler)
  case mh of
    Nothing -> pure ()
    Just h -> do
      ev <- mkEv
      depth <- liftIO (readIORef env.traceDepth)
      liftIO (h depth ev)
{-# INLINE emitTrace #-}

-- | Run @action@ at depth @depth + 1@, restoring the previous depth
-- on the way out (including on exception — 'RuntimeErrorThrown' still
-- unwinds through here, and a soft guard may resume afterwards). The
-- bracket costs nothing when tracing is off, which is the only case
-- that matters for throughput: the whole function is a no-op then.
withTraceDepth :: Chr a -> Chr a
withTraceDepth action = do
  env <- ask
  mh <- liftIO (readIORef env.traceHandler)
  case mh of
    Nothing -> action
    Just _ -> do
      let depthRef = env.traceDepth
      liftIO $
        bracket
          (atomicModifyIORef' depthRef (\d -> (d + 1, ())))
          (\() -> atomicModifyIORef' depthRef (\d -> (d - 1, ())))
          (\() -> runChr action env)

-- | Snapshot a 'Value' as a 'Term' for inclusion in a trace event.
-- Wraps 'valueToTerm' with an empty alias map — trace events do not
-- need the per-query alias-class machinery; raw variable names are
-- fine for inspection.
snapshotValue :: Value -> Chr Term
snapshotValue = valueToTerm Map.empty

-- | 'snapshotValue' over a list of values, in order.
snapshotValues :: [Value] -> Chr [Term]
snapshotValues = traverse snapshotValue

-- | The occurrence procedure being executed, for labelling an event
-- with the rule it happened under. 'Nothing' outside one, and when
-- nothing is tracing (the stack is only maintained while a handler is
-- installed).
currentOccurrence :: Chr (Maybe OccCtx)
currentOccurrence = do
  env <- ask
  ctxs <- liftIO (readIORef env.traceOccurrences)
  pure (case ctxs of c : _ -> Just c; [] -> Nothing)

-- | The context of an occurrence procedure called with @args@. The
-- arity is the active constraint's, read from its suspension: a goal
-- occurrence takes one parameter more than the constraint has
-- arguments, so the parameter count is not it.
occurrenceCtx :: ConstraintType -> Int -> Text -> SourceLoc -> [CallVal] -> Chr OccCtx
occurrenceCtx ct n rule loc args = do
  ctName <- constraintTypeLabel ct
  arity <- case args of
    CId sid : _ -> (\susp -> length susp.args) <$> lookupSusp sid
    _ -> pure (max 0 (length args - 1))
  pure (OccCtx rule ctName arity n loc)

-- | Run @action@ as the given occurrence. A no-op when nothing is
-- tracing, so an untraced run pays one 'IORef' read here and nothing
-- else.
withOccurrence :: Chr OccCtx -> Chr a -> Chr a
withOccurrence mkCtx action = do
  env <- ask
  mh <- liftIO (readIORef env.traceHandler)
  case mh of
    Nothing -> action
    Just _ -> do
      ctx <- mkCtx
      let ref = env.traceOccurrences
      liftIO $
        bracket
          (atomicModifyIORef' ref (\cs -> (ctx : cs, ())))
          (\() -> atomicModifyIORef' ref (\cs -> (drop 1 cs, ())))
          (\() -> runChr action env)

-- | Look up a rule's display name from the session-cached
-- 'ruleNames' table. Falls back to @__rule_N@ on miss.
lookupRuleName :: SessionEnv -> RuleId -> Text
lookupRuleName env (RuleId i) =
  case IntMap.lookup i env.ruleNames of
    Just n -> n
    Nothing -> T.pack ("__rule_" ++ show i)

-- ---------------------------------------------------------------------------
-- Core interpreter
-- ---------------------------------------------------------------------------

-- | Call a procedure by name. Creates a fresh local 'Env' with
-- parameter bindings, executes the body, and consumes its 'SRet'
-- signal. Default return: 'VBool False'. Emits trace events at entry
-- (and on return for user functions / lambdas) when tracing is on; uses
-- the procedure's 'procKind' tag to label the event and decide whether
-- to bump the trace indentation.
--
-- This is the entry point for a name that arrives from outside the
-- compiled code — a query's @tell_\<c\>@, reactivation dispatch,
-- @'$call'@ and @is@ dispatch, the interpreter's own 'interpret'
-- entry — and for a hand-built 'Program' whose call target nothing
-- declares. A call inside compiled code carries a resolved 'ProcIx'
-- and goes through 'callProcAt' instead.
callProc :: Name -> [CallVal] -> Chr Value
callProc name args = do
  mproc <- lookupProc name
  case mproc of
    Nothing -> runtimeError' "callProc: unknown procedure " name.unName
    Just proc -> callProcEntry proc args

-- | Call the procedure a resolved call target points at. The index is
-- read off the session's 'procEntries' array, which is the table of the
-- same 'SlotProgram' the AST was lowered from, so a miss is a stale
-- index rather than a program error — the reportable "unknown
-- procedure" path is 'callProc', which a hand-built 'Program' still
-- reaches. The bounds check is what keeps that miss report: the array
-- read itself would be an uninformative out-of-range error.
callProcAt :: ProcIx -> [CallVal] -> Chr Value
callProcAt (ProcIx ix) args = do
  SessionEnv {procEntries} <- ask
  if inRange (bounds procEntries) ix
    then callProcEntry (procEntries ! ix) args
    else error ("callProcAt: stale procedure index " ++ show ix)

-- | The body of a procedure call, shared by the two entry points above:
-- bind the parameters, emit the entry-time event, run the body inside a
-- saved call stack and at the depth its kind asks for, consume the
-- 'SRet' it ends in, and emit the return event.
callProcEntry :: SlotProc -> [CallVal] -> Chr Value
callProcEntry proc args = do
  bound <-
    liftIO $
      bindParams
        proc.slotProcName
        proc.slotProcArity
        proc.slotProcSlots
        args
  env <- case bound of
    Right e -> pure e
    Left msg -> runtimeErrorS msg
  traceEntry proc args
  let runBody = withSavedCallStack $ do
        sig <- withFreshEnv env (execStmts proc.slotProcBody)
        case sig of
          SFall -> pure (VBool False)
          SRet v -> pure v
          _ -> uncaughtSignal "callProc" sig
      -- The occurrence's own context is what labels every event of the
      -- body with its rule, so it is installed around the body and only
      -- for occurrences. A body that tells, activates and runs another
      -- occurrence nests over this one and pops back onto it.
      runKind = case proc.slotProcKind of
        PKOccurrence ct n _ rule loc ->
          withOccurrence (occurrenceCtx ct n rule loc args) runBody
        _ -> runBody
  result <-
    if bumpDepthFor proc.slotProcKind
      then withTraceDepth runKind
      else runKind
  traceExit proc.slotProcKind result
  pure result

-- | Call a slot-phase call target: by the resolved index when the
-- lowering knew the callee, by name otherwise.
callTarget :: CallTarget -> [CallVal] -> Chr Value
callTarget (ProcIndex ix) args = callProcAt ix args
callTarget (ProcName name) args = callProc name args

-- | Report a jump signal that reached a boundary with no owner: a
-- 'Continue' or 'Break' whose label names no enclosing 'Foreach' in
-- the same procedure, or any jump out of a 'DrainReactivationQueue'
-- body. The compiler never emits either, so this is a compiler bug
-- surfaced as a runtime error.
--
-- The 'SFall' arm exists only to keep the match total: both callers
-- handle 'SFall' before delegating here.
uncaughtSignal :: String -> Signal -> Chr a
uncaughtSignal ctx = \case
  SFall -> runtimeErrorS (ctx ++ ": uncaught fall-through")
  SRet _ -> runtimeErrorS (ctx ++ ": uncaught Return")
  SCont l -> runtimeError' (ctx ++ ": uncaught Continue ") l.unLabel
  SBrk l -> runtimeError' (ctx ++ ": uncaught Break ") l.unLabel

-- | Should entering a procedure of this kind increase trace
-- indentation? Tells, activates, occurrences, reactivate-dispatch,
-- and user functions/lambdas do.
bumpDepthFor :: ProcKind -> Bool
bumpDepthFor PKTell {} = True
bumpDepthFor PKActivate {} = True
bumpDepthFor PKOccurrence {} = True
bumpDepthFor PKReactivateDispatch = True
bumpDepthFor PKFunction {} = True

-- | Emit the entry-time event for a procedure call, if tracing is on.
-- Reactivation events are emitted at the per-suspension boundary
-- inside 'DrainReactivationQueue' (where the constraint id is in
-- hand), not here.
traceEntry :: SlotProc -> [CallVal] -> Chr ()
traceEntry proc args = case proc.slotProcKind of
  PKTell ct -> emitTrace $ do
    ctName <- constraintTypeLabel ct
    ts <- snapshotValues [v | CVal v <- args]
    pure (TETell ctName ts)
  PKActivate _ -> emitTrace $ do
    let sid = activateSuspensionId args
    susp <- lookupSusp sid
    ctName <- constraintTypeLabel susp.suspType
    ts <- snapshotValues susp.args
    pure (TEActivate ctName sid ts)
  PKOccurrence ct n _ rule loc ->
    emitTrace (TETryOccurrence <$> occurrenceCtx ct n rule loc args)
  PKReactivateDispatch -> pure ()
  PKFunction qn _ -> emitTrace $ do
    let fname = Types.flattenName (Types.qualifiedToName qn)
    ts <- snapshotValues [v | CVal v <- args]
    pure (TECallFunction fname ts)

-- | Emit a 'TEReturn' event for procedures whose return value is
-- user-meaningful: user functions and lambdas. The framework
-- procedures (tell / activate / occurrence) return a boolean control
-- flag that has no surface meaning; the depth dedent alone makes
-- their completion visible.
traceExit :: ProcKind -> Value -> Chr ()
traceExit (PKFunction _ _) v = emitTrace $ do
  t <- snapshotValue v
  pure (TEReturn t)
traceExit _ _ = pure ()

-- | Render a 'ConstraintType' as its source name using the session's
-- 'storeTypeNames' table. Falls back to @c#type_N@ when the type is
-- unknown (which should never happen for compiler-generated code).
constraintTypeLabel :: ConstraintType -> Chr Text
constraintTypeLabel ct = do
  env <- ask
  let i = ct.unConstraintType
  case IntMap.lookup i env.storeTypeNames of
    Just name -> pure (Types.flattenName name)
    Nothing -> pure (T.pack ("c#type_" ++ show i))

-- | Pull the leading suspension id out of an activate / occurrence /
-- reactivate-dispatch procedure's argument list. The compiler always
-- emits the id as the first parameter.
activateSuspensionId :: [CallVal] -> SuspensionId
activateSuspensionId (CId s : _) = s
activateSuspensionId _ = error "activateSuspensionId: expected leading id argument"

-- | Bind procedure arguments into the environment slot they were
-- declared at, based on the runtime tag of each argument. Parameters
-- occupy slots @0 .. arity - 1@ in declaration order
-- ("YCHR.Internal.Interpreter.Slots"), so this is a single walk of the
-- argument list with no name lookup and no rebalancing. The counts are
-- the callee's, since the slot phase carries an arity and a slot count
-- rather than a parameter-name list: @slots@ sizes the environment and
-- @arity@ is what the arguments are checked against.
--
-- The arity check runs before the environment is written, so a call
-- whose argument count disagrees with the callee can never write past
-- the array, and the array is sized to cover the parameters because
-- every 'SlotProc' is built by the phase, which starts the slot counter
-- at the arity: 'SlotProc' is exported without its constructor, so a
-- record whose count is below its arity cannot be built. A mismatch is
-- a runtime error, not a partial environment.
bindParams :: Name -> Int -> Int -> [CallVal] -> IO (Either String Env)
bindParams pname arity slots args
  | arity /= length args =
      pure . Left $
        "bindParams: arity mismatch in "
          ++ T.unpack pname.unName
          ++ ": "
          ++ show arity
          ++ " params, "
          ++ show (length args)
          ++ " args"
  | otherwise = do
      env <- newEnv slots
      mapM_ (\(slot, arg) -> unsafeWrite env slot (cellOf arg)) (zip [0 ..] args)
      pure (Right env)
  where
    cellOf (CVal v) = CellValue v
    cellOf (CId s) = CellId s

-- | Execute a list of statements sequentially, stopping at the first
-- statement that signals a non-local jump and handing that signal to
-- the caller.
execStmts :: [SlotStmt] -> InterpM Signal
execStmts [] = pure SFall
execStmts (s : rest) = do
  sig <- execStmt s
  case sig of
    SFall -> execStmts rest
    _ -> pure sig

-- | Execute a single statement. Mutates the local 'Env' for binders,
-- returns the 'Signal' produced by control-flow stmts, and routes
-- store / history / reactivation effects through 'Chr'.
execStmt :: SlotStmt -> InterpM Signal
execStmt (SLetVal slot expr) = do
  v <- evalValExpr expr
  writeCell slot (CellValue v)
  pure SFall
execStmt (SLetId slot expr) = do
  s <- evalIdExpr expr
  writeCell slot (CellId s)
  pure SFall
execStmt (SAssignVal slot expr) = do
  v <- evalValExpr expr
  writeCell slot (CellValue v)
  pure SFall
execStmt (SAssignId slot expr) = do
  s <- evalIdExpr expr
  writeCell slot (CellId s)
  pure SFall
execStmt (SIf cond thenBranch elseBranch) = do
  b <- evalBoolExpr cond
  if b then execStmts thenBranch else execStmts elseBranch
execStmt (SForeach lbl cType suspSlot conditions body) = do
  susps <- foreachCandidates cType conditions
  execForeach lbl suspSlot conditions body susps
execStmt (SContinue lbl) = pure (SCont lbl)
execStmt (SBreak lbl) = pure (SBrk lbl)
execStmt (SReturn expr) = SRet <$> evalValExpr expr
execStmt (SExprStmt expr) = do
  _ <- evalValExpr expr
  pure SFall
execStmt (SBoolExprStmt expr) = do
  _ <- evalBoolExpr expr
  pure SFall
execStmt (SStore expr) = do
  sid <- evalIdExpr expr
  liftChr $ do
    didStore <- storeConstraint sid
    -- 'Store' is idempotent and, under Late Storage, reachable more
    -- than once for the same suspension; only the one that took
    -- effect is a trace event.
    when didStore $ emitTrace $ do
      susp <- lookupSusp sid
      ctName <- constraintTypeLabel susp.suspType
      ts <- snapshotValues susp.args
      ctx <- currentOccurrence
      pure (TEStore ctx sid ctName ts)
  pure SFall
execStmt (SKill expr) = do
  sid <- evalIdExpr expr
  liftChr $ do
    wasAlive <- killConstraint sid
    -- 'Kill' is idempotent too: the compiler can emit two for the same
    -- suspension, and only the one that took effect is an event.
    when wasAlive $ emitTrace $ do
      -- The suspension outlives its death in the id map, so the event
      -- can still say what it was that went away.
      susp <- lookupSusp sid
      ctName <- constraintTypeLabel susp.suspType
      ts <- snapshotValues susp.args
      ctx <- currentOccurrence
      pure (TEKill ctx sid ctName ts)
  pure SFall
execStmt (SAddHistory ruleId exprs) = do
  sids <- traverse evalIdExpr exprs
  liftChr (addHistory ruleId sids)
  pure SFall
execStmt (STraceFire ruleId exprs) = do
  cells <- interpEnv
  liftChr $ emitTrace $ do
    -- Reading the ids is inside the thunk, so a run without a handler
    -- does not read them at all.
    sids <- runInterpM (traverse evalIdExpr exprs) cells
    env <- ask
    ctx <- currentOccurrence
    pure (TEFire (lookupRuleName env ruleId) ctx sids)
  pure SFall
execStmt STraceGuard = do
  liftChr $ emitTrace $ do
    env <- ask
    -- Read and clear: the flag only ever describes the decision that
    -- led to this statement (see 'catchInstantiation').
    delayed <- liftIO (atomicModifyIORef' env.traceGuardDelayed (\b -> (False, b)))
    ctx <- currentOccurrence
    pure (if delayed then TEGuardDelayed ctx else TEGuardFailed ctx)
  pure SFall
execStmt (SDrainReactivationQueue suspSlot body) = do
  cells <- interpEnv
  liftChr $
    drainQueue $ \sid -> do
      alive <- aliveConstraint sid
      if alive
        then do
          emitTrace $ do
            susp <- lookupSusp sid
            ctName <- constraintTypeLabel susp.suspType
            ts <- snapshotValues susp.args
            pure (TEReactivate sid ctName ts)
          liftIO (unsafeWrite cells suspSlot (CellId sid))
          -- The compiler fixes this body to a single dispatch call
          -- ('ExprStmt'), which cannot jump; anything else would have
          -- no owner here, since the drain is not a labelled loop and
          -- 'drainQueue' has no way to return a value.
          sig <- runInterpM (execStmts body) cells
          case sig of
            SFall -> pure ()
            _ -> uncaughtSignal "DrainReactivationQueue" sig
        else pure ()
  pure SFall
execStmt (STellTerm sc goal extras) = do
  goal' <- evalValExpr goal
  extras' <- traverse evalValExpr extras
  liftChr (tellTerm sc goal' extras')
  pure SFall
execStmt (SPushFrame frame) = do
  liftChr (pushFrame frame)
  pure SFall

-- ---------------------------------------------------------------------------
-- Foreach implementation
-- ---------------------------------------------------------------------------

-- | The candidate suspension list for a 'Foreach' loop.
--
-- The default is the whole type bucket. When the loop's index
-- conditions can drive a store index, the list narrows to what the
-- most selective of them could select: the bucket for its value plus
-- its position's non-ground fallback set. See
-- "YCHR.Internal.Runtime.Index" for why the narrowed list is still a
-- superset of the matches; 'driverKeys' holds the two guards that keep
-- the narrowing invisible to a program's behaviour.
foreachCandidates :: ConstraintType -> [SIndexCondition] -> InterpM [Suspension]
foreachCandidates cType conditions = do
  mIndexed <- liftChr (indexedPositionsFor cType)
  case mIndexed of
    Nothing -> liftChr (toList <$> getStoreSnapshot cType)
    Just indexed -> do
      probes <- driverKeys indexed conditions
      case probes of
        [] -> liftChr (toList <$> getStoreSnapshot cType)
        p : ps -> liftChr (candidateSuspensionsAmong cType (p :| ps))

-- | Every index condition that can drive the store index, in order.
-- 'candidateSuspensionsAmong' drives from the one with the fewest
-- candidates.
--
-- Two guards make the narrowing both sound and unobservable. The
-- condition's value must be /non-raising/ by construction
-- ('nonRaising'), so moving its evaluation to loop entry cannot fail
-- where evaluating it per candidate would have succeeded — today a loop
-- with no candidates evaluates no condition at all. And the value must
-- dereference to a fully ground term, because only a ground value's key
-- is stable for the loop's duration. Anything else — including a
-- compound term holding an unbound variable — is skipped and left to
-- the per-candidate check.
driverKeys :: IntSet -> [SIndexCondition] -> InterpM [IndexProbe]
driverKeys _ [] = pure []
driverKeys indexed (SIndexCondition (ArgIndex pos) expr : rest)
  | nonRaising expr,
    -- 'pos' is bounded by the constraint arity, so the conversion is safe.
    IntSet.member (fromIntegral pos) indexed = do
      value <- evalValExpr expr
      mkey <- liftChr (groundKey value)
      more <- driverKeys indexed rest
      pure $ case mkey of
        Just key -> IndexProbe (fromIntegral pos) key : more
        Nothing -> more
  | otherwise = driverKeys indexed rest

-- | Whether evaluating an expression is total.
--
-- A store index is consulted once, before the loop body runs, so a
-- condition it drives must not be able to raise: an index-driven lookup
-- that evaluated one eagerly could turn a working query into an
-- instantiation error that a per-candidate check, having no candidate
-- to check, would never have raised. The constructors below are what
-- the compiler emits for a guard's expected value — a head variable, a
-- literal, or a compound built from them. Everything else (a host call,
-- a user function, @is@, a field or term accessor) is left to the
-- per-candidate check.
--
-- The set is deliberately narrow, and it is the compiler's business to
-- keep it so: 'classifyEqual' only lifts the operands of a @GuardEqual@
-- that HNF produced, which are a head variable or a literal, so a
-- condition this accepts is a variable read or a term construction and
-- nothing else. A future compiler that lifted an allocating or
-- effectful expression here would make the loop-entry evaluation pay
-- something the per-candidate one only paid when a candidate existed.
--
-- The counterpart over the VM expression type, for code generators, is
-- 'YCHR.Internal.VM.Index.nonRaising'; keep the two in step. Like it,
-- this gives every constructor an arm and no catch-all, so a constructor
-- added to the slot AST fails to compile here rather than being
-- silently classified.
nonRaising :: SlotValExpr -> Bool
nonRaising (SVar _ _) = True
nonRaising (SLit _) = True
nonRaising SNewVar = True
nonRaising (SMakeTerm _ args) = all nonRaising args
nonRaising (SCallExpr _ _) = False
nonRaising (SHostCall _ _) = False
nonRaising (SEvalDeep _) = False
nonRaising (SApplyClosure _ _) = False
nonRaising (SEvalIs _) = False
nonRaising (SGetArg _ _) = False
nonRaising (SFieldArg _ _) = False
nonRaising (SFieldType _) = False

-- | Iterate the body of a 'Foreach' over a snapshot of candidate
-- suspensions. Dead suspensions and suspensions failing the index
-- conditions are skipped without entering the body. An 'SCont' /
-- 'SBrk' carrying /this/ loop's label is consumed here; every other
-- signal (a foreign label, an 'SRet') is handed further out.
execForeach ::
  Label ->
  Slot ->
  [SIndexCondition] ->
  [SlotStmt] ->
  [Suspension] ->
  InterpM Signal
execForeach _ _ _ _ [] = pure SFall
execForeach lbl suspSlot conditions body (susp : rest) = do
  alive <- liftChr (isSuspAlive susp)
  if not alive
    then execForeach lbl suspSlot conditions body rest
    else do
      ok <- checkConditions susp conditions
      if not ok
        then execForeach lbl suspSlot conditions body rest
        else do
          liftChr $ emitTrace $ do
            ctName <- constraintTypeLabel susp.suspType
            ts <- snapshotValues susp.args
            ctx <- currentOccurrence
            pure (TEPartner ctx ctName susp.suspId ts)
          writeCell suspSlot (CellId susp.suspId)
          cells <- interpEnv
          sig <- liftChr (withTraceDepth (runInterpM (execStmts body) cells))
          case sig of
            SFall -> execForeach lbl suspSlot conditions body rest
            SCont l
              | l == lbl -> execForeach lbl suspSlot conditions body rest
            SBrk l
              | l == lbl -> pure SFall
            _ -> pure sig

checkConditions :: Suspension -> [SIndexCondition] -> InterpM Bool
checkConditions _ [] = pure True
checkConditions susp (SIndexCondition (ArgIndex i) expr : rest) = do
  v <- evalValExpr expr
  -- Store's argument accessor takes an 'Int'; 'i' is non-negative.
  let argVal = suspArg susp (fromIntegral i)
  eq <- liftChr (equal v argVal)
  if eq
    then checkConditions susp rest
    else pure False

-- ---------------------------------------------------------------------------
-- Value-expression evaluator (normal mode)
-- ---------------------------------------------------------------------------

-- | Evaluate a 'SlotValExpr' in normal (non-deep) mode. Variable
-- references return whatever value is currently bound; chains are not
-- followed. 'SEvalDeep' delegates to 'evalValExprDeep'.
evalValExpr :: SlotValExpr -> InterpM Value
evalValExpr (SVar slot name) = do
  cell <- readCell slot
  case cell of
    CellValue v -> pure v
    _ -> liftChr (runtimeError' "evalValExpr: unbound variable " name.unName)
evalValExpr (SLit (IntLit n)) = pure (VInt n)
evalValExpr (SLit (FloatLit n)) = pure (VFloat n)
evalValExpr (SLit (AtomLit s)) = pure (VAtom s)
evalValExpr (SLit (TextLit s)) = pure (VText s)
evalValExpr (SLit (BoolLit b)) = pure (VBool b)
evalValExpr (SCallExpr target args) = do
  argVals <- traverse evalCallArg args
  liftChr (callTarget target argVals)
evalValExpr (SHostCall name args) = do
  argVals <- traverse evalValExpr args
  derefedVals <- liftChr (traverse deref argVals)
  liftChr (invokeHostCall name derefedVals)
evalValExpr SNewVar = liftChr newVar
evalValExpr (SMakeTerm functor args) = do
  argVals <- traverse evalValExpr args
  pure $ makeTerm functor.unName argVals
evalValExpr (SGetArg expr idx) = do
  v <- evalValExpr expr
  liftChr (getArg v idx)
evalValExpr (SFieldArg expr (ArgIndex i)) = do
  sid <- evalIdExpr expr
  -- Store's argument accessor takes an 'Int'; 'i' is non-negative.
  liftChr (getConstraintArg sid (fromIntegral i))
evalValExpr (SFieldType expr) = do
  sid <- evalIdExpr expr
  ct <- liftChr (getConstraintType sid)
  pure (VInt (fromIntegral ct.unConstraintType))
evalValExpr (SEvalDeep expr) = evalValExprDeep expr
-- 'SEvalIs' is the @is@-with-variable-RHS marker. The compiler only
-- emits it for @R is X@ where @X@ is syntactically a variable; the
-- inner expression is therefore always a 'SVar'. We evaluate that
-- reference, dereference, and then walk the resulting value with
-- 'deepEvalValue' so a bound compound whose functor is a declared
-- function actually evaluates (matching SWI Prolog's @is@ on a
-- variable). Other 'SEvalDeep' use sites (guards, non-variable @is@
-- RHSes) do not invoke the walker.
evalValExpr (SEvalIs expr) = do
  v <- evalValExprDeep expr
  liftChr (deepEvalValue v)
evalValExpr (SApplyClosure f args) = do
  fv <- evalValExpr f
  argVals <- traverse evalValExpr args
  liftChr (applyClosure fv argVals)

-- ---------------------------------------------------------------------------
-- Bool-expression evaluator (normal mode)
-- ---------------------------------------------------------------------------

-- | The runtime check behind 'BFromVal': a value used in boolean
-- position must be a 'VBool'.
--
-- The two failure modes are diagnosed apart, because a boolean
-- position /demands/ a value. An unbound variable means the answer is
-- not knowable yet — an instantiation failure, which a rule guard
-- catches and retries after reactivation. A bound non-boolean (an
-- integer, an atom) is a definite mistake and stays a general error.
--
-- 'BFromVal' also appears in generated dispatch code and at the
-- early-drop check, where the wrapped expression always produces a
-- boolean, so neither branch is reachable from those uses.
boolFromValue :: Value -> Chr Bool
boolFromValue v = do
  v' <- deref v
  case v' of
    VBool b -> pure b
    _
      | isVar v' ->
          instantiationErrorS
            "guard is not sufficiently instantiated (unbound variable)"
      | otherwise -> runtimeErrorS "guard did not evaluate to a boolean"

-- | Evaluate a 'SlotBoolExpr' in normal (non-deep) mode. Logical
-- connectives short-circuit. 'SBEvalDeep' delegates to
-- 'evalBoolExprDeep'.
evalBoolExpr :: SlotBoolExpr -> InterpM Bool
evalBoolExpr (SBLit b) = pure b
evalBoolExpr (SBNot e) = not <$> evalBoolExpr e
evalBoolExpr (SBAnd e1 e2) = do
  b1 <- evalBoolExpr e1
  if b1 then evalBoolExpr e2 else pure False
evalBoolExpr (SBOr e1 e2) = do
  b1 <- evalBoolExpr e1
  if b1 then pure True else evalBoolExpr e2
evalBoolExpr (SBMatchTerm expr functor arity) = do
  v <- evalValExpr expr
  liftChr (matchTerm v functor.unName arity)
evalBoolExpr (SBEqual e1 e2) = do
  v1 <- evalValExpr e1
  v2 <- evalValExpr e2
  liftChr (equal v1 v2)
evalBoolExpr (SBIdEqual e1 e2) = do
  s1 <- evalIdExpr e1
  s2 <- evalIdExpr e2
  pure (idEqual s1 s2)
evalBoolExpr (SBAlive expr) = do
  sid <- evalIdExpr expr
  liftChr (aliveConstraint sid)
evalBoolExpr (SBIsConstraintType expr cType) = do
  sid <- evalIdExpr expr
  liftChr (isConstraintType sid cType)
evalBoolExpr (SBNotInHistory ruleId args) = do
  sids <- traverse evalIdExpr args
  ok <- liftChr (notInHistory ruleId sids)
  unless ok $
    liftChr $
      emitTrace $ do
        env <- ask
        ctx <- currentOccurrence
        pure (TEHistoryHit (lookupRuleName env ruleId) ctx sids)
  pure ok
evalBoolExpr (SBUnify e1 e2) = do
  v1 <- evalValExpr e1
  v2 <- evalValExpr e2
  liftChr $ do
    env <- ask
    mh <- liftIO (readIORef env.traceHandler)
    case mh of
      Nothing -> void (unifyOrError v1 v2)
      Just _ -> do
        t1 <- snapshotValue v1
        t2 <- snapshotValue v2
        enqueued <- unifyOrError v1 v2
        emitTrace (pure (TEUnify t1 t2 enqueued))
    -- 'unifyOrError' raises on failure, so a 'SBUnify' that reaches
    -- this point has succeeded: the boolean position is always true.
    pure True
evalBoolExpr (SBFromVal expr) = do
  v <- evalValExpr expr
  liftChr (boolFromValue v)
evalBoolExpr (SBEvalDeep expr) = evalBoolExprDeep expr
evalBoolExpr (SBSoftGuard expr) = softGuard (evalBoolExpr expr)

-- | Run a nested boolean evaluation under the soft-guard boundary.
-- Delegates to 'catchInstantiation' at the 'Chr' level; the local
-- 'Env' is a mutable array, so bindings introduced before the failure
-- survive the catch.
softGuard :: InterpM Bool -> InterpM Bool
softGuard m = do
  cells <- interpEnv
  liftChr (catchInstantiation (runInterpM m cells))

-- ---------------------------------------------------------------------------
-- Id-expression evaluator
-- ---------------------------------------------------------------------------

-- | Evaluate a 'SlotIdExpr' to a 'SuspensionId': either a read of the
-- id held in the local 'Env' slot, or a fresh suspension created from a
-- 'SCreateConstraint' (not yet 'Store'd).
evalIdExpr :: SlotIdExpr -> InterpM SuspensionId
evalIdExpr (SIdVar slot name) = do
  cell <- readCell slot
  case cell of
    CellId s -> pure s
    _ -> liftChr (runtimeError' "evalIdExpr: unbound id variable " name.unName)
evalIdExpr (SCreateConstraint cType args) = do
  argVals <- traverse evalValExpr args
  liftChr (createConstraint cType argVals)

-- ---------------------------------------------------------------------------
-- Call-arg evaluator
-- ---------------------------------------------------------------------------

evalCallArg :: SlotCallArg -> InterpM CallVal
evalCallArg (SCallVal e) = CVal <$> evalValExpr e
evalCallArg (SCallId e) = CId <$> evalIdExpr e

-- ---------------------------------------------------------------------------
-- Host call dispatch
-- ---------------------------------------------------------------------------

-- | Dispatch a host call by name. Synchronous exceptions thrown by the
-- host body get wrapped as runtime errors, with two exceptions: async
-- exceptions (Ctrl+C, thread kill) must keep their identity so they
-- reach their intended handler, and 'RuntimeErrorThrown' is re-thrown
-- verbatim so nested host calls preserve the original message and
-- stack frames. The VM's own non-local jumps never appear here — they
-- are 'Signal' values returned by 'execStmt', not exceptions.
invokeHostCall :: Name -> [Value] -> Chr Value
invokeHostCall name argVals = do
  mfn <- lookupHostCall name
  case mfn of
    Just (HostCallFn f) -> do
      env <- ask
      result <- liftIO (try @SomeException (runChr (f argVals) env))
      case result of
        Right v -> do
          emitTrace $ do
            argTs <- snapshotValues argVals
            resT <- snapshotValue v
            pure (TECallHost name.unName argTs resT)
          pure v
        Left exc
          | isControlException exc -> liftIO (throwIO exc)
          | otherwise ->
              runtimeErrorS $
                "host call " ++ T.unpack name.unName ++ ": " ++ displayException exc
    Nothing -> runtimeError' "invokeHostCall: unknown host call " name.unName

-- | Unify two already-evaluated values (tell semantics). Enqueues
-- observers of any variables affected by the unification — including
-- on failure, where partial bindings may still have produced
-- observers worth reactivating. Raises a runtime error with both
-- operands pretty-printed when unification fails, so returning at all
-- means success.
--
-- Returns how many constraints the enqueue actually queued,
-- which is the number the tracer reports for a unification. Reading
-- it back off the queue would be a second derivation of the same
-- figure, and one that quietly stops matching if anything else ever
-- touches the queue in between.
unifyOrError :: Value -> Value -> Chr Int
unifyOrError v1 v2 = do
  (ok, observers) <- unify v1 v2
  enqueued <- enqueueObservers observers
  if ok
    then pure enqueued
    else do
      t1 <- valueToTerm Map.empty v1
      t2 <- valueToTerm Map.empty v2
      runtimeErrorS $
        "unification failure: cannot unify "
          ++ prettyTerm t1
          ++ " with "
          ++ prettyTerm t2

-- ---------------------------------------------------------------------------
-- Value-expression evaluator (deep deref mode)
-- ---------------------------------------------------------------------------

-- | Evaluate a value expression with automatic dereferencing: variable
-- references follow binding chains before use, and this mode propagates
-- into sub-expressions. Used to implement 'EvalDeep' (guards and @is@ RHS).
--
-- This evaluator dereferences 'Var' references once. The
-- 'EvalDeep' case at 'evalValExpr' is responsible for the additional
-- value-side walk that evaluates a dereferenced compound term —
-- it applies only when the outer 'EvalDeep' is a bare 'Var', so that
-- @R is X@ (RHS is a variable) walks @X@'s bound term but
-- @R is copy_term(quote(X))@ (RHS is a host call) leaves @X@'s bound
-- compound symbolic for the host call's benefit. This intentionally
-- mirrors the type checker's rule: only @R is X@ widens the LHS to
-- @any@.
evalValExprDeep :: SlotValExpr -> InterpM Value
evalValExprDeep (SVar slot name) = do
  v <- evalValExpr (SVar slot name)
  liftChr (deref v)
evalValExprDeep (SHostCall name args) = do
  argVals <- traverse evalValExprDeep args
  liftChr (invokeHostCall name argVals)
evalValExprDeep (SCallExpr target args) = do
  argVals <- traverse evalCallArgDeep args
  liftChr (callTarget target argVals)
evalValExprDeep (SApplyClosure f args) = do
  fv <- evalValExprDeep f
  argVals <- traverse evalValExprDeep args
  liftChr (applyClosure fv argVals)
evalValExprDeep (SMakeTerm functor args) = do
  argVals <- traverse evalValExprDeep args
  pure $ makeTerm functor.unName argVals
evalValExprDeep expr = evalValExpr expr

-- | Walk a runtime 'Value' the way @is@ reads a term it reaches
-- through a variable: dereference it, then interpret every compound it
-- meets — one whose @(functor, arity)@ names a declared host call or a
-- compiled user function is /called/ with its arguments walked, and
-- any other compound is data and is rebuilt with its arguments walked
-- the same way. An atom is inert except at arity zero: a zero-arity
-- compound collapses to 'VAtom' at run time, so an atom whose text is a
-- declared function's name is that function, called with no arguments
-- (see 'callNullaryAtom'). Every other atomic value passes through.
--
-- One walker, because a term has to mean the same as the expression
-- that built it: @R is pair(1 + 1, 2)@ is @pair(2, 2)@, and the walker
-- gives the stored term @T = pair(1 + 1, 2)@ that same @pair(2, 2)@. A
-- constructor functor is inert either way, so @T = pairish(1, 2),
-- R is T@ is @pairish(1, 2)@.
--
-- A term built from a @host:@ call in /data/ position carries the
-- vmName @host__F@ as its functor ('Compile.Names.vmName' of
-- @Qualified "host" F@), exactly as a term built from a declared
-- function carries that function's qualified vmName. The evaluables
-- table holds neither, so 'callByKey' matches the mangled shape,
-- recovers the bare name @F@, and retries the host-call registry.
-- This is what makes @T = host:'+'(1, 1), R is T@ evaluate to @2@.
--
-- 'MakeTerm' callers do /not/ funnel through this walker — the
-- @quote/1@ quoting form must continue to produce the symbolic
-- compound it was asked to build. Quoting stops the /compile-time/
-- evaluation of the subtree only: once the value exists, a later
-- @R is T@ walks it like any other compound.
deepEvalValue :: Value -> Chr Value
deepEvalValue v = do
  v' <- deref v
  case v' of
    VTerm functor args -> do
      args' <- traverse deepEvalValue args
      let key = EvaluableKey {functor = Name functor, arity = length args}
      called <- callByKey key args'
      pure $ maybe (VTerm functor args') id called
    -- A nullary function is reached where it is written, but a stored
    -- one is an atom: 'Value' collapses a zero-arity compound to
    -- 'VAtom'. The atom keeps the function's mangled vmName — the shape
    -- the 'evaluables' table is keyed by — so it is looked up at arity
    -- zero rather than passed through, and @X = zero, R is X@ answers
    -- what @R is zero@ answers.
    VAtom atom -> do
      called <- callNullaryAtom atom
      pure $ maybe v' id called
    _ -> pure v'

-- | Call the declared nullary function an atom's text names, or answer
-- 'Nothing' when the atom is data; the caller then keeps the atom (see
-- 'deepEvalValue').
--
-- Only the 'evaluables' table is consulted, never the host-call
-- registry: a source atom that reached a value carries the mangled
-- vmName of the function it names (@nullary__zero@), which is what that
-- table is keyed by, while the registry is keyed by bare host names and
-- is name-only in this runtime — an atom @copy_term@ is data, and
-- asking the registry about it would hand it to the primitive, which
-- reports its arity. Tier one alone therefore separates a nullary call
-- from ordinary data, and keeps this walk in step with the Scheme
-- runtime, which skips the same tiers there.
callNullaryAtom :: Text -> Chr (Maybe Value)
callNullaryAtom atom = do
  SessionEnv {evaluables} <- ask
  case Map.lookup (EvaluableKey {functor = Name atom, arity = 0}) evaluables of
    Just procName -> Just <$> callProc procName []
    Nothing -> pure Nothing

-- | Call whatever a value-side @(functor, arity)@ key names, or answer
-- 'Nothing' when nothing can evaluate it; the caller then keeps the
-- compound as data (see 'deepEvalValue').
--
-- A @host:@ compound carries @host__F@ as its functor, so the fallback
-- decodes the functor to the bare name the registry is keyed by (see
-- 'hostCallName').
--
-- The tiers, in order: the compiler-emitted 'evaluables' table, then
-- the host-call registry under the /raw/ functor, then the host-call
-- registry under the bare name decoded out of a @host:@ functor. The
-- middle tier is what answers a bare host name that reached a value —
-- @quote([copy_term, 1])@ builds the functor @copy_term@, which no
-- source-level canonicalization turned into @prelude__copy_term@. The
-- last tier is what answers @host:'+'(1, 1)@.
--
-- The registry is keyed by name alone, so a key no primitive provides
-- for a name the registry /does/ hold is handed to the primitive,
-- which reports the arity itself: @T = host:'-'(3), R is T@ reports
-- @arithmetic host call: expected 2 numeric arguments of same type,
-- got 1@. The Scheme runtime keys its table by @(name, arity)@, so the
-- same shape misses there and stays data; that divergence is tracked
-- in @dev-docs\/SCHEME_BACKEND_GAPS.md@.
callByKey :: EvaluableKey -> [Value] -> Chr (Maybe Value)
callByKey key args = do
  SessionEnv {evaluables, hostCalls} <- ask
  case Map.lookup key evaluables of
    Just procName -> Just <$> callProc procName (map CVal args)
    Nothing ->
      case Map.lookup key.functor hostCalls of
        Just _ -> Just <$> invokeHostCall key.functor args
        Nothing ->
          case hostCallName key of
            Just name
              | Just _ <- Map.lookup name hostCalls ->
                  Just <$> invokeHostCall name args
            _ -> pure Nothing

-- | The bare host-call name a key's functor encodes, or 'Nothing' when
-- the functor is not a @host:@ term.
--
-- The check is structural on the /mangled/ functor, because the
-- mangling is what carries the module split: @host__F@ is a @host:@
-- term. Decoding first and looking for a @host:@ prefix would instead
-- match any unqualified atom that happens to read @host:…@ —
-- @'host:write'@ encodes to @host:write@ ('YCHR.Internal.Compile.Names.encodeText'
-- passes ASCII through) and the two only /decode/ to the same string,
-- so a prefix test would promote user data to a host call. Matching
-- the shape (the first @__@ separates module and base, the base
-- carries no further @__@, the module is @host@) keeps everything
-- else out. The split is unambiguous: the encoding emits no @__@ of
-- its own for a real name, because the lexer rejects @__@ inside a
-- source atom.
hostCallName :: EvaluableKey -> Maybe Name
hostCallName key = do
  qn <- decodeMangled key.functor.unName
  -- 'decodeName' doubles as the @%%u@-escape decoder. Feeding it a
  -- separator-free component cannot re-split it.
  if "__" `T.isInfixOf` qn.baseName || unescaped qn.moduleName /= Just "host"
    then Nothing
    else Name <$> unescaped qn.baseName
  where
    unescaped t = case decodeName t [] of
      CompoundTerm (Types.Unqualified f) _ -> Just f
      _ -> Nothing

evalCallArgDeep :: SlotCallArg -> InterpM CallVal
evalCallArgDeep (SCallVal e) = CVal <$> evalValExprDeep e
evalCallArgDeep (SCallId e) = CId <$> evalIdExpr e

-- ---------------------------------------------------------------------------
-- Dynamic tell
-- ---------------------------------------------------------------------------

-- | Tell a constraint chosen at run time: the whole of a dynamic
-- @tell(G, A1, …, Ak)@ written in module @scope@.
--
-- The goal is dereferenced; an atom contributes no arguments of its
-- own and a compound its own arguments, ahead of the appended ones.
-- The functor, the calling module and the total arity key the
-- session's tellables table, and the tell procedure found there is
-- called with the arguments, which are passed un-dereferenced as a
-- direct tell's would be. An unbound goal is an instantiation error;
-- anything else that misses is a general error, and a list, which can
-- only be a malformed goal, is reported as not a constraint term.
--
-- A miss in the prelude's own scope retries in the origin-less tier
-- ('Program.tellablesUnqualified'), which is what a prelude rule needs:
-- it is handed goals named by its caller, which it cannot name itself.
-- No other scope takes that tier, so a user module keeps resolving — and
-- rejecting — exactly the names it can see.
tellTerm :: Text -> Value -> [Value] -> Chr ()
tellTerm scope goal extras = do
  goal' <- deref goal
  case goal' of
    VAtom f | not (isListFunctor f) -> dispatch f []
    VTerm f args | not (isListFunctor f) -> dispatch f args
    VVar _ -> tellUnboundError
    _ -> tellNotAGoalError
  where
    dispatch f args = do
      let allArgs = args <> extras
          arity = length allArgs
          scopedKey = TellableKey {scope = Just scope, functor = Name f, arity = arity}
          anywhereKey = scopedKey {scope = Nothing}
          nameArity = T.unpack (displayFunctor f) <> "/" <> show arity
          notVisible = tellNotVisibleError nameArity (T.unpack scope)
      SessionEnv {tellables, tellablesUnqualified} <- ask
      case Map.lookup scopedKey tellables of
        Just procName -> void (callProc procName (map CVal allArgs))
        Nothing
          | scope == preludeModule ->
              case Map.lookup anywhereKey tellablesUnqualified of
                Just (UniqueTell procName) -> void (callProc procName (map CVal allArgs))
                Just (AmbiguousTell candidates) ->
                  tellAmbiguousError nameArity (map qualifiedText candidates)
                Nothing -> notVisible
          | otherwise -> notVisible
    -- The module whose rules may be handed a goal they cannot name. See
    -- the note above 'tellTerm'.
    preludeModule = "prelude"
    qualifiedText = T.unpack . Types.flattenName . Types.qualifiedToName
    -- The functor as the user would write it: @m:foo@ for a mangled
    -- qualified name, the bare name otherwise.
    displayFunctor f = case decodeName f [] of
      CompoundTerm name _ -> Types.flattenName name
      _ -> f

-- ---------------------------------------------------------------------------
-- Closure application
-- ---------------------------------------------------------------------------

-- | Apply a first-class callable to arguments: the whole of
-- @'$call'(F, A1, …, An)@.
--
-- The closure is dereferenced and turned into a 'CallableKey' by
-- 'closureKey'; the key selects a procedure from the session's
-- callables table, and that procedure is called with any captured
-- values the closure carries, followed by the arguments. A single map
-- lookup covers every arity, so dispatch cost does not grow with the
-- number of same-arity functions and lifted lambdas the program
-- defines.
--
-- A value 'closureKey' does not recognize may still be the surface
-- shape of a function reference, @fun('/'(name, arity))@ — what
-- @list_to_compound@ and friends build at run time, with no renamer to
-- resolve the name. 'dynamicFunRefKey' resolves that name against the
-- same callables table, so a dynamically constructed reference is
-- callable exactly like one the string reader produced.
--
-- The failure modes, and their kinds: an unbound closure is an
-- instantiation error, so a rule guard soft-fails and retries the
-- occurrence once reactivation binds the variable; everything else is
-- a general error.
applyClosure :: Value -> [Value] -> Chr Value
applyClosure closure args = do
  v <- deref closure
  v' <- derefClosureHeader v
  case closureKey (length args) v' of
    Just call -> dispatch call.key call.captures
    Nothing -> do
      mKey <- dynamicFunRefKey (length args) v'
      case mKey of
        Just key -> dispatch key []
        Nothing
          | isVar v -> closureUnboundError
          | otherwise -> closureNoMatchError
  where
    dispatch key captures = do
      SessionEnv {callables} <- ask
      case Map.lookup key callables of
        Just procName -> callProc procName (map CVal (captures <> args))
        Nothing -> closureNoMatchError

-- | The dispatch key of a surface-shaped @fun name\/arity@ term applied
-- at @n@ arguments, or 'Nothing' for any other value.
--
-- Such a term has functor @fun@ and a single @'/'@ argument holding the
-- name and declared arity, exactly the shape the renamer strips from
-- source. Built at run time it carries no resolved identity, so the name
-- atom is resolved against the callables table here, with the same
-- matching rules as the string reader ('YCHR.Internal.Meta.lookupFunRef').
-- Both failures — no match, several matches — leave the term uncallable,
-- and the caller reports the ordinary @call: no matching closure@.
--
-- Runs only after 'closureKey' misses, and only inspects values whose
-- functor is @fun@, so the common dispatch path is untouched. The inner
-- fields are read through their bindings, like a closure's header
-- fields, so a term whose name or arity is a bound variable still
-- resolves.
dynamicFunRefKey :: Int -> Value -> Chr (Maybe CallableKey)
dynamicFunRefKey n v = case v of
  VTerm "fun" [inner] -> do
    inner' <- deref inner
    case inner' of
      VTerm "/" [nameField, arityField] -> do
        name' <- deref nameField
        arity' <- deref arityField
        case (name', arity') of
          (VAtom flat, VInt declared)
            | fromIntegral declared == n -> resolve flat declared
          _ -> pure Nothing
      _ -> pure Nothing
  _ -> pure Nothing
  where
    resolve flat declared = do
      SessionEnv {callables} <- ask
      pure $ case lookupFunRef callables (flatToName flat) declared of
        FunRefFound ident ->
          Just
            CallableKey
              { functor = funRefFunctor,
                identity = Name ident,
                arity = fromIntegral declared
              }
        _ -> Nothing

-- | Read a closure's two header fields through their bindings, so a
-- function-reference term whose name or declared-arity field is a
-- /bound variable/ still dispatches. Only the header is read: the captures
-- are handed to the callee exactly as @GetArg@ handed them, so a
-- capture that is an unbound variable stays the very cell the callee
-- observes.
--
-- The common case — both header fields already literals, which is what
-- the compiler's @MakeTerm@ produces — returns the value untouched and
-- allocates nothing. This runs on every dynamic call, so it has to be
-- cheap on the path that matters.
derefClosureHeader :: Value -> Chr Value
derefClosureHeader (VTerm f (field0 : field1 : rest))
  | isVar field0 || isVar field1 = do
      field0' <- deref field0
      field1' <- deref field1
      pure (VTerm f (field0' : field1' : rest))
derefClosureHeader v = pure v

-- | The dispatch key of a closure value applied at @n@ arguments,
-- together with the captured values to pass before those arguments.
--
-- See 'CallableKey' for the shape a closure value has and why the key
-- is what it is. Two arity rules decide the lookup:
--
--   * a function reference is looked up at the arity it records, and
--     an application at any other arity is a mismatch. Without that
--     check @'$call'('fun call\/2', 1, 2, 3)@ would resolve to
--     @call\/3@, which is a different function;
--   * a lifted lambda is looked up at the arity it is /applied/ at,
--     because its closure does not record the arity its source lambda
--     declared. The table holds only the declared arity, so any other
--     arity misses the lookup.
--
-- Captures are the closure's fields after the two header fields
-- (identity and quoted source form), passed through un-dereferenced —
-- exactly what @GetArg@ handed the dispatched procedure. The header
-- itself is dereferenced before this runs (see 'derefClosureHeader').
closureKey :: Int -> Value -> Maybe ClosureCall
closureKey n v = case v of
  VTerm f (VAtom ident : rest)
    | f == funRefFunctor.unName,
      [VInt declared] <- rest,
      fromIntegral declared == n ->
        Just
          ClosureCall
            { key =
                CallableKey
                  { functor = funRefFunctor,
                    identity = Name ident,
                    arity = fromIntegral declared
                  },
              captures = []
            }
    | f == lambdaClosureFunctor.unName,
      _sourceForm : captures <- rest ->
        Just
          ClosureCall
            { key =
                CallableKey
                  { functor = lambdaClosureFunctor,
                    identity = Name ident,
                    arity = n
                  },
              captures
            }
  _ -> Nothing

-- | A recognized closure: the key that selects its procedure, and the
-- captured values passed before the call's own arguments.
data ClosureCall = ClosureCall
  { key :: !CallableKey,
    captures :: ![Value]
  }

-- ---------------------------------------------------------------------------
-- Bool-expression evaluator (deep deref mode)
-- ---------------------------------------------------------------------------

-- | Deep-deref evaluation for 'SlotBoolExpr'. Mirrors
-- 'evalValExprDeep': propagates deep mode into the value and id
-- payloads.
evalBoolExprDeep :: SlotBoolExpr -> InterpM Bool
evalBoolExprDeep (SBNot e) = not <$> evalBoolExprDeep e
evalBoolExprDeep (SBAnd e1 e2) = do
  b1 <- evalBoolExprDeep e1
  if b1 then evalBoolExprDeep e2 else pure False
evalBoolExprDeep (SBOr e1 e2) = do
  b1 <- evalBoolExprDeep e1
  if b1 then pure True else evalBoolExprDeep e2
evalBoolExprDeep (SBMatchTerm expr functor arity) = do
  v <- evalValExprDeep expr
  liftChr (matchTerm v functor.unName arity)
evalBoolExprDeep (SBEqual e1 e2) = do
  v1 <- evalValExprDeep e1
  v2 <- evalValExprDeep e2
  liftChr (equal v1 v2)
evalBoolExprDeep (SBUnify e1 e2) = do
  v1 <- evalValExprDeep e1
  v2 <- evalValExprDeep e2
  liftChr (void (unifyOrError v1 v2))
  pure True
evalBoolExprDeep (SBFromVal expr) = do
  v <- evalValExprDeep expr
  liftChr (boolFromValue v)
evalBoolExprDeep (SBEvalDeep expr) = evalBoolExprDeep expr
evalBoolExprDeep (SBSoftGuard expr) = softGuard (evalBoolExprDeep expr)
evalBoolExprDeep expr = evalBoolExpr expr
