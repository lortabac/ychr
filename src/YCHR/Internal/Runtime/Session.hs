{-# LANGUAGE OverloadedStrings #-}

-- | The CHR session: a running interpreter state for a compiled
-- program (constraint store, propagation history, reactivation queue,
-- unification variables, call stack), packaged as the 'Chr' monad.
--
-- Lives in its own module so the type-checker can open a CHR session
-- without depending on "YCHR.Run" (which would otherwise form a cycle
-- once "YCHR.Run" calls into the type-checker for goal-time checks).
module YCHR.Internal.Runtime.Session
  ( -- * The CHR monad (re-exported)
    Chr,
    SessionEnv (..),
    initSessionEnv,
    runChr,

    -- * Session input
    SessionInput (..),
    toSessionInput,
    mkSessionInput,

    -- * Reactivation
    drainReactivation,

    -- * Session setup
    withCHR,
    withCHRExtra,
    withCHRExtraTraced,
    withTraceHandler,
    withStepLimits,

    -- * Telling constraints
    tellConstraint,
    tellResolvedConstraint,

    -- * Name resolution (shared with "YCHR.Internal.Runtime.Goal")
    resolveByExport,
  )
where

import Control.Exception (bracket_)
import Control.Monad (unless, void, when)
import Control.Monad.IO.Class (liftIO)
import Control.Monad.Trans.Reader (ask)
import Data.IORef (readIORef, writeIORef)
import Data.IntMap.Strict (IntMap)
import Data.IntSet (IntSet)
import Data.List (intercalate)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text qualified as T
import YCHR.Internal.Compile (tellProcName)
import YCHR.Internal.Compile.Names (reactivateDispatchName)
import YCHR.Internal.Compile.Pipeline (CompiledProgram (..), ExportResolution (..))
import YCHR.Internal.Interpreter.Slots (SlotProgram (..), addProcedures, lowerProgram)
import YCHR.Internal.PExpr (OpTable)
import YCHR.Internal.Runtime.Error (runtimeErrorS)
import YCHR.Internal.Runtime.Interpreter
  ( HostCallRegistry,
    callProc,
    constraintTypeLabel,
    emitTrace,
    snapshotValues,
  )
import YCHR.Internal.Runtime.Limits (Limits, limitedHandler, limitsEnabled)
import YCHR.Internal.Runtime.Monad
  ( Chr,
    SessionEnv (..),
    callableRegistry,
    initSessionEnv,
    programSessionConfig,
    runChr,
  )
import YCHR.Internal.Runtime.Monad qualified as Config (SessionConfig (..))
import YCHR.Internal.Runtime.Reactivation (drainQueue)
import YCHR.Internal.Runtime.Store (aliveConstraint, lookupSusp)
import YCHR.Internal.Runtime.Trace (TraceEvent (..), TraceHandler)
import YCHR.Internal.Runtime.Types (CallVal (..), Suspension (..), Value (..))
import YCHR.Internal.Types qualified as Types
import YCHR.Internal.VM
  ( Callable (..),
    CallableKey,
    Name (..),
    Procedure (..),
    Program (..),
  )
import YCHR.Internal.VM.Closure
  ( closureFailure,
    danglingCallables,
    danglingCalls,
    procedureNames,
  )
import YCHR.Internal.VM.Index (indexablePositions)

-- | The narrow slice of a compiled program that 'withCHR' /
-- 'withCHRExtra' need: the VM 'Program', the export-resolution maps
-- used by 'tellConstraint' to canonicalize unqualified constraint
-- names, and the operator table the runtime reader parses strings with.
-- A 'CompiledProgram' projects to one via 'toSessionInput'; the
-- pre-compiled type-checker bundle is a 'SessionInput' directly.
data SessionInput = SessionInput
  { -- | The compiled VM program.
    program :: Program,
    -- | 'program' in the interpreter's slot phase, taken from the
    -- 'CompiledProgram' rather than lowered here, so that every session
    -- run against one compiled program shares the table instead of
    -- paying for it per query. Lowering is a full rewrite of the program
    -- — the compiled type-checker is 901 procedures — and a session is
    -- created per goal.
    slotProgram :: SlotProgram,
    -- | The argument positions 'program' looks up through an index
    -- condition, taken from the 'CompiledProgram' for the same reason:
    -- deriving them walks every procedure of the program, prelude
    -- included, and a session is created per goal.
    indexPositions :: IntMap IntSet,
    -- | Resolves an unqualified constraint or function name and arity
    -- to the qualified name exported under it, or to the modules that
    -- make it ambiguous.
    exportMap :: Map Types.UnqualifiedIdentifier ExportResolution,
    -- | Every qualified constraint or function the program exports.
    exportedSet :: Set Types.QualifiedIdentifier,
    -- | The program's operator table, carried for the runtime reader
    -- (@read_term_from_string@). Taken from the 'CompiledProgram' by
    -- 'toSessionInput'; see 'mkSessionInput' for the hand-built case.
    opTable :: OpTable
  }

-- | Build a 'SessionInput' from the parts a caller can supply out of
-- band: the VM program, the two export tables and the operator table.
-- The remaining fields are pure functions of the program — the slot
-- phase is 'lowerProgram', the indexable positions
-- 'indexablePositions' — and are derived here so that a caller holding
-- only those values (the build step that emits the precompiled
-- type-checker) builds the exact same 'SessionInput' the compiler's own
-- pipeline builds.
mkSessionInput ::
  Program ->
  Map Types.UnqualifiedIdentifier ExportResolution ->
  Set Types.QualifiedIdentifier ->
  OpTable ->
  SessionInput
mkSessionInput prog exMap exSet ops =
  SessionInput
    { program = prog,
      slotProgram = lowerProgram prog,
      indexPositions = indexablePositions prog,
      exportMap = exMap,
      exportedSet = exSet,
      opTable = ops
    }

-- | Project a 'CompiledProgram' down to the slice 'withCHR' /
-- 'withCHRExtra' actually read.
toSessionInput :: CompiledProgram -> SessionInput
toSessionInput cp =
  SessionInput
    { program = cp.program,
      slotProgram = cp.slotProgram,
      indexPositions = cp.indexPositions,
      exportMap = cp.exportMap,
      exportedSet = cp.exportedSet,
      opTable = cp.opTable
    }

-- | Run a CHR action in a fresh session for a compiled program. All
-- runtime state (constraint store, propagation history, reactivation
-- queue, unification variables, call stack) is initialised and
-- persists for the duration of the computation.
withCHR :: SessionInput -> HostCallRegistry -> Chr a -> IO a
withCHR si hc action = withCHRExtra si hc [] [] action

-- | Like 'withCHR' but merges extra procedures and extra callables
-- (e.g. query-time lambda compilations and the dispatch entries for
-- them) into the tables visible to the action. Takes the callables as
-- pairs, the shape 'YCHR.Run.PreparedQuery' exposes.
withCHRExtra ::
  SessionInput ->
  HostCallRegistry ->
  [Procedure] ->
  [(CallableKey, Name)] ->
  Chr a ->
  IO a
withCHRExtra si hc extraProcs extraPairs action
  | Just msg <- extraClosureFailure si extraProcs extraCallables = error msg
  | otherwise = do
      -- Query-time lambdas are compiled by the same CHR-to-VM compiler, so
      -- they arrive in the VM phase and are lowered here, once per session
      -- and only for the handful a query actually lifts. 'addProcedures'
      -- keeps the compiled entries' indices and gives the extras the next
      -- ones, resolving the extras' calls against both name spaces; with
      -- no extras it returns the compiled program unchanged.
      --
      -- Extras win in the callables too, as in the procedure map: a
      -- query-time lambda can never collide with a compiled one (its
      -- lifted name is fresh), but the two merges then follow the same
      -- rule.
      --
      -- 'Config.' picks the 'SessionConfig' fields over the 'SessionEnv'
      -- ones.
      env <-
        initSessionEnv
          (programSessionConfig si.program)
            { Config.indexPositions = si.indexPositions,
              Config.opTable = si.opTable,
              Config.slotProgram = addProcedures si.slotProgram extraProcs,
              Config.hostCalls = hc,
              Config.callables =
                callableRegistry extraCallables
                  `Map.union` callableRegistry si.program.callables,
              Config.exportMap = si.exportMap,
              Config.exportedSet = si.exportedSet
            }
      runChr action env
  where
    extraCallables = map (uncurry Callable) extraPairs

-- | Assert the procedure-name closure invariant for the query-time
-- procedures and callables a session merges in.
--
-- An extra may call a compiled procedure and one extra may call
-- another, so the check resolves against the union of the compiled
-- names and the extras' own — the same union 'addProcedures' merges
-- into the interpreter's table, read off the same 'SlotProgram' it
-- extends rather than off the VM program. See
-- "YCHR.Internal.VM.Closure" and "Closed procedure-name set" in
-- @dev-docs/INVARIANTS.md@.
--
-- The guard returns without building the union set when a query adds
-- neither procedures nor callables; the compiled program was already
-- checked by 'YCHR.Internal.Compile.Pipeline.compileModules', so the
-- per-session path pays nothing in that case.
extraClosureFailure ::
  SessionInput ->
  [Procedure] ->
  [Callable] ->
  Maybe String
extraClosureFailure si procs callables
  | null procs && null callables = Nothing
  | otherwise = closureFailure "withCHRExtra" dangling
  where
    known = procedureNames procs <> Map.keysSet si.slotProgram.slotProcedures
    dangling = danglingCalls known procs ++ danglingCallables known callables

-- | Like 'withCHRExtra' but also installs a trace handler so that the
-- interpreter emits 'TraceEvent's at each canonical ωr step (plus
-- function and host-call boundaries). Used by the REPL's @:trace@
-- one-shot dispatch. The handler is bound for the duration of the
-- action; the session and its mutable state are fresh, so no clear-up
-- on the way out is needed — including the guard flag, which
-- 'initSessionEnv' leaves set to 'False'.
withCHRExtraTraced ::
  SessionInput ->
  HostCallRegistry ->
  [Procedure] ->
  [(CallableKey, Name)] ->
  TraceHandler ->
  Chr a ->
  IO a
withCHRExtraTraced si hc extraProcs extraCallables handler action =
  withCHRExtra si hc extraProcs extraCallables $ do
    env <- ask
    liftIO $ do
      writeIORef env.traceHandler (Just handler)
      writeIORef env.traceDepth 0
    action

-- | Install a trace handler around a 'Chr' action inside an existing
-- session, restoring the previous handler (and depth) on the way out
-- — including on exceptions. Used by the REPL's live-mode @:trace@
-- so that one query traces without affecting subsequent untraced
-- queries against the same persistent store.
withTraceHandler :: TraceHandler -> Chr a -> Chr a
withTraceHandler handler action = do
  env <- ask
  liftIO $ do
    prevHandler <- readIORef env.traceHandler
    prevDepth <- readIORef env.traceDepth
    bracket_
      ( do
          writeIORef env.traceHandler (Just handler)
          writeIORef env.traceDepth 0
          -- A guard that soft-failed in an earlier, untraced query left
          -- its flag set: nothing read it then, and the first traced
          -- guard must not inherit it.
          writeIORef env.traceGuardDelayed False
      )
      ( do
          writeIORef env.traceHandler prevHandler
          writeIORef env.traceDepth prevDepth
      )
      (runChr action env)

-- | Install step limits around a 'Chr' action: from here on every rule
-- fire and function call is counted, and the run stops by throwing
-- 'YCHR.Internal.Runtime.Error.LimitsReached' once a limit is passed —
-- a caller that drives its own session catches that to report the run.
-- With no limit set the action runs untouched.
--
-- The counters live in a handler in front of the tracing one, so a
-- @:trace@ query keeps its output and gains the counting, and a query
-- without tracing still stops. Counting is per installation: a live
-- session starts each query from zero.
withStepLimits :: Limits -> Chr a -> Chr a
withStepLimits limits action
  | not (limitsEnabled limits) = action
  | otherwise = do
      env <- ask
      previous <- liftIO (readIORef env.traceHandler)
      counting <- liftIO (limitedHandler limits (fromMaybe quietHandler previous))
      withTraceHandler counting action

-- | What a limited query counts under when nothing is tracing it.
quietHandler :: TraceHandler
quietHandler _ _ = pure ()

-- | Drain the reactivation queue, dispatching each live constraint to
-- @reactivate_dispatch@ and emitting the per-suspension
-- 'TEReactivate' event for the tracer.
--
-- This is the host-side mirror of the VM's
-- 'YCHR.Internal.VM.DrainReactivationQueue' statement, for the two
-- drivers that have to do the same work outside compiled code: the
-- query-time evaluator after a goal unification ("YCHR.Run"), and the
-- search driver after binding a choice point
-- ("YCHR.Internal.Runtime.Search"). It lives here because this is the
-- lowest module both of them already import.
drainReactivation :: Chr ()
drainReactivation =
  drainQueue $ \sid -> do
    alive <- aliveConstraint sid
    when alive $ do
      emitTrace $ do
        susp <- lookupSusp sid
        ctName <- constraintTypeLabel susp.suspType
        ts <- snapshotValues susp.args
        pure (TEReactivate sid ctName ts)
      void (callProc reactivateDispatchName [CId sid])

-- | Add a constraint to the store. The constraint name can be
-- unqualified (resolved via the session's export map) or fully
-- qualified.
tellConstraint :: Types.Name -> [Value] -> Chr ()
tellConstraint name args = do
  SessionEnv {exportMap, exportedSet} <- ask
  resolved <- case resolveByExport exportMap exportedSet name (length args) of
    Left err -> runtimeErrorS err
    Right qname -> pure qname
  tellResolvedConstraint resolved args

-- | 'tellConstraint' for a name that has already been resolved —
-- "YCHR.Internal.Runtime.Goal" resolves a goal in the calling
-- session, before the fork, and the search driver resolves a choice
-- point's alternatives without the export check. Re-resolving here
-- would undo both.
tellResolvedConstraint :: Types.Name -> [Value] -> Chr ()
tellResolvedConstraint name args = do
  SessionEnv {procMap} <- ask
  let tellName = tellProcName name (length args)
  pm <- liftIO (readIORef procMap)
  unless (Map.member tellName pm) $
    runtimeErrorS ("Constraint not found: " ++ T.unpack tellName.unName)
  void (callProc tellName (map CVal args))

-- | Name resolution against the export map and qualified-name set.
-- Used by 'tellConstraint' to canonicalize an unqualified constraint
-- name to its module-qualified form so the proc-map lookup matches.
resolveByExport ::
  Map Types.UnqualifiedIdentifier ExportResolution ->
  Set Types.QualifiedIdentifier ->
  Types.Name ->
  Int ->
  Either String Types.Name
resolveByExport expMap expSet name arity = case name of
  Types.Unqualified n ->
    case Map.lookup (Types.UnqualifiedIdentifier n arity) expMap of
      Just (UniqueExport qname) -> Right (Types.qualifiedToName qname)
      Just (AmbiguousExport ms) ->
        Left
          ( "Ambiguous constraint: "
              ++ T.unpack n
              ++ "/"
              ++ show arity
              ++ ", exported by: "
              ++ intercalate ", " (map T.unpack ms)
          )
      Nothing -> Left ("Unknown constraint: " ++ T.unpack n ++ "/" ++ show arity)
  Types.Qualified m n ->
    if Set.member (Types.QualifiedIdentifier m n arity) expSet
      then Right name
      else
        Left
          ( "Constraint not exported: "
              ++ T.unpack m
              ++ ":"
              ++ T.unpack n
              ++ "/"
              ++ show arity
          )
