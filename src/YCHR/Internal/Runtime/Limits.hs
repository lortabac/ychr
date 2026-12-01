-- | Step limits: stop a query that runs away.
--
-- A propagation rule that loops, or a recursive function that never
-- bottoms out, makes the run hang and the trace scroll until the
-- terminal gives up. A limit turns that into one error: the run stops
-- after N rule fires or N function calls, and the error says which
-- rules fired and what the last events were — usually enough to name
-- the loop.
--
-- Nothing here is part of the semantics. It is a 'TraceHandler'
-- installed in front of the session's handler
-- ('YCHR.Internal.Runtime.Session.withStepLimits'), so with no limit
-- set the runtime pays nothing, and with one set it pays one event
-- object per step of the query — the same price as @:trace@.
--
-- The limit is enforced by throwing 'LimitsReached' from the handler.
-- It is deliberately not a
-- 'YCHR.Internal.Runtime.Error.RuntimeErrorThrown': @run_chr_session\/1@
-- catches those and answers @false@, which would hide the report, and
-- the soft-guard catch must not mistake a step limit for a guess about
-- a variable. Every boundary that lets a runtime error through lets
-- this one through too, and the drivers turn it into the same
-- @YCHR-60001@ block ("YCHR.Run".'YCHR.Run.convertRuntimeError').
module YCHR.Internal.Runtime.Limits
  ( -- * Limits
    Limits (..),
    noLimits,
    limitsEnabled,

    -- * Enforcing them
    LimitsReached (..),
    limitedHandler,

    -- * Rendering
    recentEventLimit,
    renderLimitReport,
  )
where

import Control.Exception (throwIO)
import Data.Foldable (toList)
import Data.IORef (IORef, atomicModifyIORef', modifyIORef', newIORef, readIORef)
import Data.List (intercalate, sortBy)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust)
import Data.Ord (Down (..))
import Data.Sequence (Seq)
import Data.Sequence qualified as Seq
import Data.Text (Text)
import Data.Text qualified as T
import YCHR.Internal.Runtime.Error (LimitsReached (..), chrRuntimeErrorPrefix)
import YCHR.Internal.Runtime.Trace (TraceEvent (..), TraceHandler, formatEvent)

-- | What a query may spend. Each field is 'Nothing' when that limit is
-- off; a limit of @0@ is legal and stops at the first step.
data Limits = Limits
  { -- | Stop after this many rule fires (@--max-fires@).
    maxFires :: Maybe Int,
    -- | Stop after this many function calls (@--max-calls@). Counts
    -- calls into user-defined functions and lambdas, not host calls.
    -- A rule that loops makes no calls, so this limit alone does not
    -- stop one; it is for a function that recurses for ever.
    maxCalls :: Maybe Int
  }
  deriving (Show, Eq)

-- | Both limits off: what a run without the flags uses.
noLimits :: Limits
noLimits = Limits {maxFires = Nothing, maxCalls = Nothing}

-- | Is either limit set? A run with no limits installs no handler.
limitsEnabled :: Limits -> Bool
limitsEnabled l = isJust l.maxFires || isJust l.maxCalls

-- | How many events the report keeps.
recentEventLimit :: Int
recentEventLimit = 20

-- | How many rules the report lists.
topRulesLimit :: Int
topRulesLimit = 5

-- | Wrap a trace handler so that it also counts rule fires and
-- function calls, and stops the query at the limit. With no limit set
-- it returns the handler unchanged.
--
-- Events still reach @next@ first, so a @:trace@ ends on the event
-- that hit the limit instead of one short of it.
limitedHandler :: Limits -> TraceHandler -> IO TraceHandler
limitedHandler limits next
  | not (limitsEnabled limits) = pure next
  | otherwise = do
      state <- newState
      pure (handler state)
  where
    handler state depth ev = do
      next depth ev
      record state depth ev
      case ev of
        TEFire rule _ _ -> do
          n <- bump state.fires
          modifyIORef' state.byRule (Map.insertWith (+) rule 1)
          stopAt state limits.maxFires n firesHeadline
        TECallFunction {} -> do
          n <- bump state.calls
          stopAt state limits.maxCalls n callsHeadline
        _ -> pure ()

    -- @n@ counts the step just made, so the run stops after @limit@
    -- steps: the one that goes over is the one that reports.
    stopAt state limit n headline = case limit of
      Just lim
        | n > lim -> do
            rep <- reportOf state (headline lim)
            throwIO (LimitsReached rep)
      _ -> pure ()

-- | The counters a limited handler owns. One per query: limits start
-- from zero every time.
data LimitState = LimitState
  { fires :: !(IORef Int),
    calls :: !(IORef Int),
    byRule :: !(IORef (Map Text Int)),
    recent :: !(IORef (Seq (Int, TraceEvent)))
  }

newState :: IO LimitState
newState = do
  f <- newIORef 0
  c <- newIORef 0
  r <- newIORef Map.empty
  e <- newIORef Seq.empty
  pure LimitState {fires = f, calls = c, byRule = r, recent = e}

bump :: IORef Int -> IO Int
bump ref = atomicModifyIORef' ref (\n -> (n + 1, n + 1))

-- | Keep the last 'recentEventLimit' events, unrendered: formatting
-- every event would walk every term of every step, and the report
-- needs only the last few.
record :: LimitState -> Int -> TraceEvent -> IO ()
record state depth ev =
  modifyIORef' state.recent $ \s ->
    let s' = s Seq.|> (depth, ev)
     in if Seq.length s' > recentEventLimit then Seq.drop 1 s' else s'

firesHeadline :: Int -> String
firesHeadline lim = "rule fire limit reached (--max-fires " ++ show lim ++ ")"

callsHeadline :: Int -> String
callsHeadline lim = "function call limit reached (--max-calls " ++ show lim ++ ")"

reportOf :: LimitState -> String -> IO String
reportOf state headline = do
  recentEvents <- readIORef state.recent
  counts <- readIORef state.byRule
  pure $
    renderLimitReport
      headline
      (dedent (toList recentEvents))
      (topRules counts)
  where
    -- The kept events are the tail of a deep run, so all of them are
    -- far inside the interpreter. Printing them at their absolute depth
    -- buries the text in indentation; printing them relative to the
    -- shallowest keeps the nesting and drops the margin.
    dedent evs = case evs of
      [] -> []
      _ ->
        let base = minimum [d | (d, _) <- evs]
         in [formatEvent (d - base) e | (d, e) <- evs]

-- | The report a 'LimitsReached' carries: the headline, the last events
-- in the order they happened, and the 'topRulesLimit' rules that fired
-- most. No trailing newline — the renderers that print it add one.
--
-- These are the two things that name a loop: the event that repeats,
-- and the rule that produced it. Fires are counted per rule name and
-- not per occurrence, so a rule with several occurrences is still one
-- line, and two rules with one name in different modules share a line.
renderLimitReport :: String -> [String] -> [(Text, Int)] -> String
renderLimitReport headline recentEvents rules =
  intercalate "\n" $
    (chrRuntimeErrorPrefix ++ headline)
      : section
        ("last " ++ show (length recentEvents) ++ " events:")
        recentEvents
      ++ section "fires by rule (most first):" (map renderCount top ++ rest)
  where
    top = take topRulesLimit rules
    rest
      | length rules > topRulesLimit =
          ["... " ++ show (length rules - topRulesLimit) ++ " more"]
      | otherwise = []
    section _ [] = []
    section title xs = title : map ("  " ++) xs
    renderCount (rule, n) = leftPad 5 (show n) ++ "  " ++ T.unpack rule
    leftPad w s = replicate (max 0 (w - length s)) ' ' ++ s

-- | The most-fired rules, most first, ties by name so the report is
-- stable across runs.
topRules :: Map Text Int -> [(Text, Int)]
topRules counts = sortBy mostFirst (Map.toList counts)
  where
    mostFirst a b = compare (Down (snd a)) (Down (snd b)) <> compare (fst a) (fst b)
