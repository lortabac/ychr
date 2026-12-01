-- | The 'Chr' monad and the 'SessionEnv' it reads from.
--
-- 'Chr' is the host-side runtime monad: a 'ReaderT' over a record of
-- mutable references that hold the constraint store, propagation
-- history, reactivation queue, unification-variable counter, the
-- interpreter call stack, the procedure map, and immutable references
-- to the host-call registry and export-resolution maps.
--
-- The compiler never sees 'Chr'; it only emits VM code. 'Chr' is the
-- shape of the *interpreter* that executes that VM code, plus the
-- query-time driver that calls into the interpreter.
module YCHR.Internal.Runtime.Monad
  ( -- * The Chr monad
    Chr,
    runChr,

    -- * Session environment
    SessionEnv (..),
    HistoryKey (..),
    SessionConfig (..),
    emptySessionConfig,
    programSessionConfig,
    initSessionEnv,
    ForkStore (..),
    forkSearchSessionEnv,

    -- * Auxiliary types
    CallStack,
    ProcMap,
    HostCallFn (..),
    HostCallRegistry,
    EvaluableRegistry,
    CallableRegistry,
    TellableRegistry,
    UnqualifiedTellableRegistry,
    evaluableRegistry,
    callableRegistry,
    tellableRegistry,
  )
where

import Control.Monad.Trans.Reader (ReaderT, runReaderT)
import Data.Array (Array)
import Data.IORef
import Data.IntMap.Strict (IntMap)
import Data.IntMap.Strict qualified as IntMap
import Data.IntSet (IntSet)
import Data.IntSet qualified as IntSet
-- Qualified because 'TrailState (..)' is imported, putting its 'length'
-- selector in scope next to the list function (dev-docs/MICROHS_GAPS.md, gap 1).
import Data.List qualified as List
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Sequence (Seq)
import Data.Sequence qualified as Seq
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import YCHR.Internal.Compile.Pipeline (ExportResolution)
import YCHR.Internal.Interpreter.Slots
  ( SlotProc,
    SlotProgram (..),
    emptySlotProgram,
    lowerProgram,
  )
import YCHR.Internal.PExpr (OpTable)
import YCHR.Internal.Parser (builtinOps)
import YCHR.Internal.Runtime.Index (StoreIndex, emptyStoreIndex)
import YCHR.Internal.Runtime.Trace (OccCtx, TraceHandler)
import YCHR.Internal.Runtime.Types
  ( Suspension,
    SuspensionId,
    Trail (..),
    TrailState (..),
    Value,
    VarId (..),
  )
import YCHR.Internal.Types qualified as Types
import YCHR.Internal.VM (CallableKey, EvaluableKey, RuleId, StackFrame, TellableKey)
import YCHR.Internal.VM qualified as VM
import YCHR.Internal.VM.Index (indexablePositions)

-- | The runtime call stack (newest frame first), used for error reporting.
type CallStack = [StackFrame]

-- | Map from procedure name to its definition in the interpreter's slot
-- phase ("YCHR.Internal.Interpreter.Slots"). Query-time procedures are
-- merged in by
-- 'YCHR.Internal.Interpreter.Slots.addProcedures' before the session is
-- built, so every entry is in the same phase as the compiled ones.
type ProcMap = Map VM.Name SlotProc

-- | Registry of host-language functions callable from compiled code.
type HostCallRegistry = Map VM.Name HostCallFn

-- | Registry of user-defined functions that the deep-evaluator can
-- dispatch to. Maps a @(functor, arity)@ key (as seen on a 'VTerm')
-- to the mangled 'ProcMap' key that resolves the corresponding
-- compiled procedure.
type EvaluableRegistry = Map EvaluableKey VM.Name

-- | Registry of first-class callables the closure-apply construct can
-- invoke. Maps the 'CallableKey' of a closure value (its functor,
-- identity field and declared arity) to the mangled 'ProcMap' key that
-- resolves the corresponding compiled procedure.
type CallableRegistry = Map CallableKey VM.Name

-- | Registry of the constraints a dynamic @tell\/N@ can reach. Maps a
-- 'TellableKey' (calling module, goal functor, total arity) to the
-- mangled 'ProcMap' key of the constraint's tell procedure.
type TellableRegistry = Map TellableKey VM.Name

-- | Registry of the origin-less tier of the dynamic @tell\/N@ dispatch:
-- a goal functor, with no module and the told arity on the key it comes
-- from. Consulted only when the scoped 'TellableRegistry' misses, and
-- only for an unqualified functor — the shape a goal has when a rule
-- names it by its bare name, which is the case for a prelude rule's
-- dynamic tell. A pair two modules both provide is ambiguous, and
-- 'VM.TellableResolution' keeps that fact rather than resolving it by
-- map order. The compiler already stores the program's tier in this
-- shape.
type UnqualifiedTellableRegistry = Map TellableKey VM.TellableResolution

-- | Build an 'EvaluableRegistry' from a program's table.
evaluableRegistry :: [VM.Evaluable] -> EvaluableRegistry
evaluableRegistry entries = Map.fromList [(e.key, e.procName) | e <- entries]

-- | Build a 'CallableRegistry' from a program's table.
callableRegistry :: [VM.Callable] -> CallableRegistry
callableRegistry entries = Map.fromList [(c.key, c.procName) | c <- entries]

-- | Build a 'TellableRegistry' from a program's table.
tellableRegistry :: [VM.Tellable] -> TellableRegistry
tellableRegistry entries = Map.fromList [(t.key, t.procName) | t <- entries]

-- | The host-side runtime monad.
type Chr = ReaderT SessionEnv IO

-- | A host call function. Operates inside 'Chr' so it can read mutable
-- runtime state (logical variables, the store, the call stack) the
-- same way the interpreter does.
newtype HostCallFn = HostCallFn
  { runHostCall :: [Value] -> Chr Value
  }

-- | A propagation history entry: a rule and the constraint ids it
-- fired with.
data HistoryKey = HistoryKey
  { rule :: !RuleId,
    ids :: ![SuspensionId]
  }
  deriving (Eq, Ord)

-- | The mutable session state plus the immutable program-level lookups
-- the runtime needs. All long-lived state lives here; per-procedure
-- locals live above 'Chr' in the interpreter's own 'ReaderT' over an
-- 'IORef' holding its per-call environment record, which is what lets
-- the writes made before a soft-guard failure survive the catch. See
-- @Note [Soft guard catch safety]@ in
-- "YCHR.Internal.Runtime.Interpreter".
data SessionEnv = SessionEnv
  { -- | Counter for fresh logical-variable IDs.
    varCounter :: !(IORef VarId),
    -- | Type-indexed store: one append-only sequence per constraint
    -- type, keyed by the integer wrapped in 'ConstraintType'. Dead
    -- suspensions are dropped now and then (see 'storeDead').
    storeByType :: !(IORef (IntMap (Seq Suspension))),
    -- | Per-argument indexes over 'storeByType': the /Indexing/
    -- optimization of the paper (§5.3), see
    -- "YCHR.Internal.Runtime.Index". A persistent structure behind one
    -- reference, so a search snapshot restores it with the store it
    -- describes.
    storeIndex :: !(IORef StoreIndex),
    -- | Per type, how many stored suspensions of 'storeByType' are dead.
    -- 'YCHR.Internal.Runtime.Store.storeConstraint' compacts a type's
    -- sequence once its dead ones outnumber its live ones. Only read
    -- outside a search, so a fork's counter may drift (a branch undo
    -- revives a constraint without lowering it) and nobody minds.
    storeDead :: !(IORef (IntMap Int)),
    -- | Source names parallel to 'storeByType', indexed by
    -- 'ConstraintType'.
    storeTypeNames :: !(IntMap Types.Name),
    -- | The (constraint type, argument position) pairs the program's
    -- 'YCHR.Internal.VM.Foreach' index conditions refer to, as the set
    -- of positions per 'Types.ConstraintType' index — derived from the
    -- program by 'YCHR.Internal.Runtime.Index.indexablePositions'.
    -- Only these positions are recorded in 'storeIndex', and only these
    -- may be looked up in it; anything else falls back to the scan.
    -- Named differently from that function so a call to it stays
    -- unambiguous.
    indexPositions :: !(IntMap IntSet),
    -- | The constraint types the compiler marked inert
    -- ('YCHR.Internal.VM.Program'.'inertTypes'), as the set of their
    -- 'Types.ConstraintType' indices. A suspension of one of these
    -- types is not registered as an observer of the variables in its
    -- arguments, because reactivating it could do nothing.
    inertTypes :: !IntSet,
    -- | Display names of rules, indexed by 'RuleId'. Carried so the
    -- tracer can label 'AddHistory' / 'BNotInHistory' events
    -- without a second lookup into the original 'Program'.
    ruleNames :: !(IntMap Text),
    -- | Map from suspension id to the suspension record. Populated on
    -- 'createConstraint'.
    storeById :: !(IORef (IntMap Suspension)),
    -- | Counter for the next suspension id.
    storeNextId :: !(IORef Int),
    -- | Propagation history: which rules have fired with which id tuples.
    history :: !(IORef (Set HistoryKey)),
    -- | Queue of constraint ids pending reactivation (filled by 'unify',
    -- drained by 'DrainReactivationQueue').
    reactQueue :: !(IORef (Seq SuspensionId)),
    -- | Interpreter call stack (newest first). Not capped here: it is
    -- cut to 'YCHR.Internal.Runtime.Error.maxCallStackDepth' when an
    -- error reports it.
    callStack :: !(IORef CallStack),
    -- | All known procedures, lowered to the interpreter's slot phase.
    -- A ref only because a search fork copies the table into a fresh
    -- one; nothing writes to it after 'initSessionEnv', which already
    -- merges the query-time lambdas.
    procMap :: !(IORef ProcMap),
    -- | The same procedures in a boxed 'Data.Array', indexed by the
    -- index a resolved call target carries
    -- ('YCHR.Internal.Interpreter.Slots.SCallExpr'), so a call inside a
    -- compiled procedure reaches its callee without a @Name@-keyed
    -- lookup. Immutable, and shared by a search fork.
    --
    -- Deliberately /not/ strict, unlike the rest of this record: the
    -- table is only needed once a compiled call runs, and building it
    -- is the one thing this field adds to a session. A run that makes
    -- no compiled call — @repl --quiet@ startup, a compile-only
    -- invocation — never forces it, and the first session that does
    -- forces the program's shared thunk for every session after it.
    --
    -- An array, not a 'Map'; see
    -- 'YCHR.Internal.Interpreter.Slots.SlotProgram' for why (it is the
    -- one container that is fastest on both hosts, with a constant
    -- lookup cost under MicroHs). Its bounds are dense:
    -- @(0, n - 1)@, or @(0, -1)@ when the program has no procedures.
    procEntries :: Array Int SlotProc,
    -- | Host-call registry.
    hostCalls :: !HostCallRegistry,
    -- | Deep-evaluator dispatch table for the @is@ operator.
    -- Populated from the compiler's user-defined-function list at
    -- session init.
    evaluables :: !EvaluableRegistry,
    -- | Closure-apply dispatch table for @'$call'@. Populated from the
    -- program's callables table at session init, plus any query-time
    -- lifted lambdas the caller merges in.
    callables :: !CallableRegistry,
    -- | Dispatch table for the dynamic @tell\/N@ ('VM.TellTerm').
    -- Populated from the program's tellables table at session init,
    -- which is empty unless the program tells dynamically.
    tellables :: !TellableRegistry,
    -- | Origin-less tier of the same dispatch, consulted on a scoped
    -- miss for an unqualified goal functor. Populated from the
    -- program's @tellables-unqualified@ table at session init; see
    -- 'VM.TellableResolution'.
    tellablesUnqualified :: !UnqualifiedTellableRegistry,
    -- | The program's operator table ('CompiledProgram.opTable'): the
    -- built-in operators merged with every operator the program's
    -- modules declare or import. Consulted by the
    -- @read_term_from_string@ host call, so a string read at run time
    -- can spell every operator the program can. A hand-built session
    -- (no compiled program) gets 'YCHR.Internal.Parser.builtinOps'.
    opTable :: !OpTable,
    -- | Export map from the compiler — used to resolve unqualified
    -- constraint names at 'tellConstraint' time.
    exportMap :: !(Map Types.UnqualifiedIdentifier ExportResolution),
    -- | The set of all qualified identifiers exported by the program.
    exportedSet :: !(Set Types.QualifiedIdentifier),
    -- | Optional tracing sink. When 'Just', the interpreter emits a
    -- 'TraceEvent' at each ωr step and at function / host-call
    -- boundaries. Stored as an 'IORef' so the REPL can swap a
    -- handler in for the duration of one @:trace@ query inside an
    -- otherwise-untraced live session.
    traceHandler :: !(IORef (Maybe TraceHandler)),
    -- | Undo log for search, or 'Nothing' when no search is active —
    -- which is the case at the top level and stays the case for a
    -- program that never enters a search. While it is
    -- 'Nothing' nothing is recorded, so the cost to an ordinary
    -- session is one field read per variable and flag write.
    --
    -- Installed by 'forkSearchSessionEnv' and shared, not copied, by
    -- every fork underneath it; see 'Trail' for why one trail must
    -- span nested searches.
    trail :: !(Maybe Trail),
    -- | Current indentation depth for the tracer. Only meaningful
    -- when 'traceHandler' is 'Just'; the interpreter bumps it on
    -- entry to ωr procedures (activate / occurrence / reactivate
    -- dispatch) and on user-function / lambda entry, via @bracket@
    -- so an unwinding runtime error still pops it.
    traceDepth :: !(IORef Int),
    -- | The occurrence procedures the interpreter has entered,
    -- innermost first. Only the tracer reads it, to label an event with
    -- the rule it happened under; it stays empty unless tracing, since
    -- the interpreter only pushes while a handler is installed.
    traceOccurrences :: !(IORef [OccCtx]),
    -- | Whether the guard being decided soft-failed on an unbound
    -- operand. Written by the 'BSoftGuard' catch, read and cleared by
    -- the 'TraceGuard' statement, which needs it to tell a rejected
    -- guard from a delayed one.
    --
    -- The two halves pair up by construction: the only catch that sets
    -- this flag is the one behind 'BSoftGuard', which the compiler
    -- wraps around an occurrence's guard condition and nowhere else,
    -- and the compiler puts that condition in an 'If' whose else branch
    -- is exactly one 'TraceGuard'. So a write is always followed by a
    -- read that clears it before the next guard is evaluated, and a
    -- stale value cannot leak into another guard's decision.
    traceGuardDelayed :: !(IORef Bool)
  }

-- | What 'initSessionEnv' needs to build a session.
--
-- The fields are lazy on purpose: a caller overrides some of them with
-- a record update, and the replaced value is then never computed.
data SessionConfig = SessionConfig
  { -- | Constraint type names, indexed by 'Types.ConstraintType'.
    typeNames :: [Types.Name],
    -- | Rule display names, indexed by 'RuleId'.
    ruleNames :: [Text],
    -- | The inert constraint types ('VM.Program'.'inertTypes').
    inertTypes :: [Types.ConstraintType],
    -- | The positions the store indexes; see 'SessionEnv.indexPositions'.
    indexPositions :: IntMap IntSet,
    -- | The operator table for @read_term_from_string@.
    opTable :: OpTable,
    -- | The procedures, in the interpreter's slot phase.
    slotProgram :: SlotProgram,
    hostCalls :: HostCallRegistry,
    evaluables :: EvaluableRegistry,
    callables :: CallableRegistry,
    tellables :: TellableRegistry,
    tellablesUnqualified :: UnqualifiedTellableRegistry,
    exportMap :: Map Types.UnqualifiedIdentifier ExportResolution,
    exportedSet :: Set Types.QualifiedIdentifier
  }

-- | A session with no program: no types, no procedures, no host calls,
-- empty tables, and 'YCHR.Internal.Parser.builtinOps' for the operator
-- table. Unit tests build their sessions from it.
emptySessionConfig :: SessionConfig
emptySessionConfig =
  SessionConfig
    { typeNames = [],
      ruleNames = [],
      inertTypes = [],
      indexPositions = IntMap.empty,
      opTable = builtinOps,
      slotProgram = emptySlotProgram,
      hostCalls = Map.empty,
      evaluables = Map.empty,
      callables = Map.empty,
      tellables = Map.empty,
      tellablesUnqualified = Map.empty,
      exportMap = Map.empty,
      exportedSet = Set.empty
    }

-- | The config a VM program alone determines. The slot program and the
-- indexable positions are derived here; a caller that has them cached
-- ('YCHR.Internal.Runtime.Session.SessionInput') overrides them, and the
-- lazy fields mean the derivation then never runs. Host calls, the
-- operator table and the export maps are not part of a 'VM.Program' and
-- keep their 'emptySessionConfig' values.
programSessionConfig :: VM.Program -> SessionConfig
programSessionConfig prog =
  emptySessionConfig
    { typeNames = prog.typeNames,
      ruleNames = prog.ruleNames,
      inertTypes = prog.inertTypes,
      indexPositions = indexablePositions prog,
      slotProgram = lowerProgram prog,
      evaluables = evaluableRegistry prog.evaluables,
      callables = callableRegistry prog.callables,
      tellables = tellableRegistry prog.tellables,
      tellablesUnqualified = prog.tellablesUnqualified
    }

-- | Build a fresh 'SessionEnv'.
--
-- The procedure table arrives as a 'SlotProgram' — the phase the
-- interpreter runs — and is split into the name-keyed view the
-- name-based entry points use and the index-keyed one a resolved call
-- target reads.
initSessionEnv :: SessionConfig -> IO SessionEnv
initSessionEnv cfg = do
  vc <- newIORef (VarId 0)
  let typeCount = List.length cfg.typeNames
      emptyStore = IntMap.fromList [(i, Seq.empty) | i <- [0 .. typeCount - 1]]
      typeNameMap = IntMap.fromList (zip [0 ..] cfg.typeNames)
      ruleNameMap = IntMap.fromList (zip [0 ..] cfg.ruleNames)
  bt <- newIORef emptyStore
  sx <- newIORef emptyStoreIndex
  sd <- newIORef IntMap.empty
  bi <- newIORef IntMap.empty
  ni <- newIORef 0
  hi <- newIORef Set.empty
  rq <- newIORef Seq.empty
  cs <- newIORef []
  pmRef <- newIORef cfg.slotProgram.slotProcedures
  th <- newIORef Nothing
  td <- newIORef 0
  toc <- newIORef []
  tgd <- newIORef False
  pure
    SessionEnv
      { varCounter = vc,
        storeByType = bt,
        storeIndex = sx,
        storeDead = sd,
        storeTypeNames = typeNameMap,
        indexPositions = cfg.indexPositions,
        inertTypes = IntSet.fromList [i | Types.ConstraintType i <- cfg.inertTypes],
        ruleNames = ruleNameMap,
        storeById = bi,
        storeNextId = ni,
        history = hi,
        reactQueue = rq,
        callStack = cs,
        procMap = pmRef,
        procEntries = cfg.slotProgram.slotProcEntries,
        hostCalls = cfg.hostCalls,
        evaluables = cfg.evaluables,
        callables = cfg.callables,
        tellables = cfg.tellables,
        tellablesUnqualified = cfg.tellablesUnqualified,
        opTable = cfg.opTable,
        exportMap = cfg.exportMap,
        exportedSet = cfg.exportedSet,
        trail = Nothing,
        traceHandler = th,
        traceDepth = td,
        traceOccurrences = toc,
        traceGuardDelayed = tgd
      }

-- | Where a search fork's store starts.
data ForkStore
  = -- | Empty store and propagation history: the isolated entry points,
    -- @run_chr_session\/1@ and @run_chr_session_ep\/1@.
    FreshStore
  | -- | A copy of the caller's store, store index, suspension map and
    -- propagation history as they stand at the call: @solve\/1@,
    -- @findall\/2@ and @fold_solutions\/4@. All four are persistent
    -- structures behind one reference each, so the copy is four reads.
    CopyStore

-- | A session of the same program, ready to run a search: same
-- procedures, constraint types, rule names, host calls and exports,
-- its own store references (empty or copied from the caller's, by
-- 'ForkStore'), an empty reactivation queue and call stack, and a
-- trail guaranteed to be installed. The caller's pending reactivations
-- stay with the caller. The procedure map is copied into a new 'IORef'.
-- The copy is defensive: nothing writes to it, since the one point that
-- adds procedures is
-- 'YCHR.Internal.Runtime.Session.withCHRExtra', which builds a fresh
-- session before this one exists. The index-keyed table ('procEntries')
-- is shared as it is for the same reason: nothing extends the table
-- once a session has been built.
--
-- Every fork goes through here, because every entry point that opens
-- one — @solve\/1@, @findall\/2@, @fold_solutions\/4@,
-- @run_chr_session\/1@ and @run_chr_session_ep\/1@ — is the search
-- driver.
--
-- A 'CopyStore' fork shares the caller's 'Suspension' records, and so
-- their @alive@ and @stored@ flags: a goal rule that kills a caller
-- constraint writes the caller's flag. Those writes are trailed, and
-- the driver unwinds to its base mark on every exit, so the caller
-- finds its constraints as it left them
-- ("YCHR.Internal.Runtime.Search").
--
-- The variable and suspension-id counters are /shared/, so a fork's
-- ids never collide with its parent's: a cross-session observer leak
-- then hits an unknown 'SuspensionId' instead of silently reactivating
-- an unrelated constraint that reused the id. The trace state is
-- shared too, so a traced query shows the fork's steps.
--
-- Unlike building one from scratch with 'initSessionEnv', this reuses
-- the program-level maps as they are instead of rebuilding them from
-- lists — which matters because a fork can be per-iteration work (the
-- type-checker's overload search opens one search per function
-- equation).
--
-- A fresh trail is installed only when the parent has none. A nested
-- search /shares/ its parent's, so that the bindings an inner search
-- commits stay undoable by the outer driver: variable cells are shared
-- across forks even though store references are not, and an outer
-- branch that later fails must be able to undo bindings an inner
-- search made. Marks, not trails, are what delimit an undo.
forkSearchSessionEnv :: ForkStore -> SessionEnv -> IO SessionEnv
forkSearchSessionEnv mode env = do
  pm <- readIORef env.procMap
  (bt, sx, bi, hi) <- case mode of
    FreshStore ->
      (,,,)
        <$> newIORef (IntMap.map (const Seq.empty) env.storeTypeNames)
        <*> newIORef emptyStoreIndex
        <*> newIORef IntMap.empty
        <*> newIORef Set.empty
    CopyStore ->
      (,,,)
        <$> (newIORef =<< readIORef env.storeByType)
        <*> (newIORef =<< readIORef env.storeIndex)
        <*> (newIORef =<< readIORef env.storeById)
        <*> (newIORef =<< readIORef env.history)
  -- A fork always has a trail, so it never compacts and never reads
  -- its dead counts: a fresh counter is enough in both modes.
  sd <- newIORef IntMap.empty
  rq <- newIORef Seq.empty
  cs <- newIORef []
  pmRef <- newIORef pm
  tr <- case env.trail of
    Just t -> pure (Just t)
    Nothing -> Just . Trail <$> newIORef (TrailState {entries = [], length = 0})
  pure
    env
      { storeByType = bt,
        storeIndex = sx,
        storeDead = sd,
        storeById = bi,
        history = hi,
        reactQueue = rq,
        callStack = cs,
        procMap = pmRef,
        trail = tr
      }

-- | Run a 'Chr' action against a built 'SessionEnv'. Thin alias around
-- 'runReaderT' so callers don't need to import the transformer module.
runChr :: Chr a -> SessionEnv -> IO a
runChr = runReaderT
