{-# LANGUAGE OverloadedStrings #-}

-- | The engine behind the web playground.
--
-- A 'Playground' is one loaded program plus the two resources every
-- YCHR entry point needs (the parsed standard library and the compiled
-- type checker), and the operations the page offers: reload the editor
-- contents, run one query, type-check what is loaded.
--
-- This module is deliberately free of FFI and of any assumption about a
-- browser: the WASM bridge ('YCHR.Playground.Wasm') and the native
-- harness (@playground\/Main.hs@) are thin wrappers over the functions
-- below, so both front ends behave identically and the native one is
-- testable without emscripten.
--
-- Every operation returns a /response/: a status token and a payload,
--
-- > ok\n\n<payload>
-- > error\n\n<payload>
--
-- where the payload is the text the CLI would have printed. Splitting on
-- the first @\\n\\n@ is the whole protocol — no JSON, hence no escaping
-- layer — and the payload keeps the ANSI SGR sequences @displayMsg@
-- produces, which the page renders as HTML.
--
-- Type checking is never implicit: 'reload' and 'runReplLine' behave
-- like the CLI's @--no-check@ (goals also print the store, like
-- @--show-store@), and only 'typecheck' forces
-- 'YCHR.Internal.TypeCheck.typeCheckProgram'. That is deliberate — the
-- checker is itself a CHR program, and running it takes seconds in the
-- browser (see @docs\/how-to\/web-playground.md@).
module YCHR.Playground
  ( -- * State
    Playground (..),
    Step (..),

    -- * Operations
    newPlayground,
    initPlayground,
    reload,
    runReplLine,
    typecheck,

    -- * Rendering
    helpText,
    response,
    statusOk,
    statusError,
  )
where

import Control.Exception
  ( SomeException,
    displayException,
    evaluate,
    fromException,
    try,
  )
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import YCHR.Internal.Collected (CollectedModule (..))
import YCHR.Internal.Compile.Pipeline (CompiledProgram (..))
import YCHR.Internal.Display (displayMsg)
import YCHR.Internal.Parsed qualified as Parsed
import YCHR.Internal.Pretty (prettyQueryResult, prettyStore, showStoreLimit)
import YCHR.Internal.ProgramCheck
  ( ProgramCheck (..),
    checkProgram,
    constraintUseErrors,
    exhaustivenessReport,
  )
import YCHR.Internal.Repl qualified as Repl
import YCHR.Internal.Resources (Resources (..), loadResourcesAt)
import YCHR.Internal.Runtime.Interpreter (HostCallRegistry)
import YCHR.Internal.Runtime.Search (defaultHostCallRegistry)
import YCHR.Internal.Runtime.Session (SessionInput, toSessionInput, withCHRExtra)
import YCHR.Internal.StdLib (StdLib (..))
import YCHR.Run
  ( Error,
    PreparedQuery (..),
    QueryResult (..),
    Warning (..),
    compileModules,
    executePreparedQueryWithStore,
    prepareQueryUnchecked,
  )

-- ---------------------------------------------------------------------------
-- State
-- ---------------------------------------------------------------------------

-- | Everything the page keeps between requests: the two resources and
-- whatever program is currently loaded ('Nothing' until the first
-- successful reload).
--
-- 'loaded' holds the /last program that compiled/. A reload that fails
-- leaves it alone, so a typo in the editor never costs you the working
-- program — the same policy the terminal REPL applies to
-- @:recompile@.
data Playground = Playground
  { stdlib :: StdLib,
    -- | The compiled type checker. Lazy: 'reload' and 'runReplLine'
    -- never force it.
    checker :: SessionInput,
    loaded :: Maybe CompiledProgram
  }

-- | What an operation returns: the playground to keep and the response
-- to send back.
data Step = Step
  { playground :: Playground,
    output :: String
  }

-- | A playground over already-loaded resources, with no program loaded.
-- The WASM bridge calls this with the resources built into the module.
newPlayground :: Resources -> Playground
newPlayground resources =
  Playground
    { stdlib = resources.stdlib,
      checker = resources.typeCheckerProgram,
      loaded = Nothing
    }

-- | Load the bundled resources from a source-tree root (@libraries\/@
-- and @typechecker\/@ under it) and build a playground on them. Used by
-- the native harness.
--
-- Only the standard library is parsed here: the type checker stays a
-- thunk, so a bad checker is reported on the first type check.
initPlayground :: FilePath -> IO (Either String Playground)
initPlayground root = do
  result <- loadResourcesAt root
  pure $ case result of
    Left err -> Left (T.unpack err)
    Right resources -> Right (newPlayground resources)

-- ---------------------------------------------------------------------------
-- Responses
-- ---------------------------------------------------------------------------

-- | The success status token. The page matches on it to pick the
-- payload's styling.
statusOk :: String
statusOk = "ok"

-- | The failure status token.
statusError :: String
statusError = "error"

-- | Build a response from a status and a payload.
response :: String -> String -> String
response status payload = status ++ "\n\n" ++ payload

-- | Run an operation and force its payload before returning.
--
-- Everything an operation reports — warnings, diagnostics, query
-- bindings — is built lazily, so an operation that returns normally may
-- still raise while its payload is being rendered (the compiler has
-- partial pure functions on these paths). Past this function the payload
-- is written into a C string and crosses back into JavaScript, where
-- there is no handler: on the WASM side that would abort the
-- module and lose the loaded program. So the payload is forced /here/,
-- inside the same 'try' as the operation itself, and a failure becomes
-- an ordinary error response.
--
-- The state a failed operation would have installed is dropped with it:
-- the response describes the 'Playground' the caller still has.
guarded :: Playground -> IO Step -> IO Step
guarded pg act = do
  attempt <- try @SomeException $ do
    result <- act
    _ <- evaluate (length result.output)
    pure result
  pure $ case attempt of
    Left exc ->
      Step
        { playground = pg,
          output = response statusError (renderException exc)
        }
    Right result -> result

-- | Render the warnings of a compilation the way the CLI does — through
-- 'displayMsg', so the payload carries the same ANSI colours.
renderWarnings :: [Warning] -> String
renderWarnings = concatMap displayMsg

-- | Render an exception the way the REPL does: a project 'Error' through
-- its formatter, anything else through 'displayException'.
renderException :: SomeException -> String
renderException exc = case fromException exc of
  Just err -> displayMsg (err :: Error)
  Nothing -> "Error: " ++ displayException exc ++ "\n"

-- ---------------------------------------------------------------------------
-- Reload
-- ---------------------------------------------------------------------------

-- | Compile the editor's text as a one-file program and make it the
-- loaded program. Never type-checks (the CLI's @--no-check@).
--
-- The synthetic module path @editor.chr@ is what diagnostics print; the
-- file need not exist, since 'compileModules' compiles from text.
--
-- @includeStdlib@ is 'False', as it is for every CLI command: the
-- standard library is pulled in only as far as the program's own
-- @:- use_module(library(…))@ clauses reach (the prelude is always
-- seeded). Passing 'True' would compile /and type-check/ the whole
-- bundled library on every reload, which is invisible for compilation
-- but dominates type checking — the checker would be handed ~900
-- procedures of library code before the program's own.
reload :: Playground -> Text -> IO Step
reload pg src = guarded pg $ do
  compiled <-
    evaluate (compileModules pg.stdlib False [("editor.chr", src)])
  pure $ case compiled of
    Left err -> Step {playground = pg, output = response statusError (displayMsg err)}
    Right (prog, warnings) ->
      Step
        { playground = pg {loaded = Just prog},
          output = response statusOk (renderWarnings warnings ++ summary pg prog)
        }

-- | The one line a successful reload prints: which constraint types the
-- /user's/ modules declare. Standard-library constraints are left out —
-- the libraries export a hundred names between them, and listing them
-- would bury the program's own declarations.
--
-- This line is the playground's own; no CLI command prints it.
summary :: Playground -> CompiledProgram -> String
summary pg prog =
  case constraints of
    [] -> "Loaded (no constraint declarations).\n"
    _ ->
      "Loaded "
        ++ show (length constraints)
        ++ " constraint"
        ++ (if length constraints == 1 then "" else "s")
        ++ ": "
        ++ unwords (map render constraints)
        ++ "\n"
  where
    -- The bundled libraries, by module name: everything else in the
    -- program came from the editor.
    libraryModules = case pg.stdlib of StdLib m -> Map.keysSet m
    constraints =
      Set.toAscList . Set.fromList $
        [ (n, a)
        | m <- prog.allModules,
          not (Set.member m.name libraryModules),
          Parsed.Ann d _ <- m.decls,
          Parsed.ConstraintDecl Parsed.ConstraintDeclBody {name = n, arity = a} <- [d]
        ]
    render (n, a) = T.unpack n ++ "/" ++ show a

-- ---------------------------------------------------------------------------
-- Queries
-- ---------------------------------------------------------------------------

-- | Answer one line from the REPL pane: a colon command, or a goal.
--
-- A goal runs exactly like the CLI's outer REPL under @--no-check
-- --show-store@ — parse, execute in a fresh CHR session, print the
-- bindings and the constraints left in the store — except
-- that nothing is written to @stdout@; the response carries it. The
-- goal syntax is documented in @docs\/reference\/repl.md@.
runReplLine :: Playground -> Text -> IO Step
runReplLine pg line = guarded pg (dispatch (T.strip line))
  where
    dispatch stripped
      | T.null stripped = pure Step {playground = pg, output = response statusOk ""}
      | Just _ <- T.stripPrefix ":" stripped =
          pure Step {playground = pg, output = runCommand pg stripped}
      | otherwise = runGoal pg stripped

-- | The colon commands the page supports: the terminal REPL's
-- @:help@\/@:h@, @:list_modules@, @:list_files@,
-- @:list_declarations@ and @:info@\/@:i@, rendered by the shared
-- helpers in "YCHR.Internal.Repl"; anything else is rejected with a
-- pointer at @:help@. @:quit@ and @:q@ are accepted and ignored —
-- there is nothing to exit.
--
-- @:begin@, @:trace@, @:time@, @:recompile@ and @:list_operators@ are
-- deliberately absent: the page runs one-shot queries from a buffer it
-- already owns, and the other three are bound to a terminal (a live
-- session, a trace stream, a CPU-clock reading).
runCommand :: Playground -> Text -> String
runCommand pg command = case words (T.unpack command) of
  (cmd : _) | cmd `elem` [":help", ":h"] -> response statusOk helpText
  (cmd : _) | cmd `elem` [":q", ":quit"] -> response statusOk ""
  (":list_modules" : _) -> withProgram Repl.modulesText
  -- The page has exactly one input file — the editor buffer — so this
  -- answers without a program loaded.
  (":list_files" : _) -> response statusOk "editor.chr\n"
  (":list_declarations" : _) -> withProgram Repl.declarationsText
  (":info" : rest) -> withProgram (\prog -> Repl.infoText prog (unwords rest))
  (":i" : rest) -> withProgram (\prog -> Repl.infoText prog (unwords rest))
  (cmd : _) -> response statusError ("Unknown command: " ++ cmd ++ " (try :help)\n")
  [] -> response statusOk ""
  where
    withProgram render = case pg.loaded of
      Nothing -> response statusError noProgram
      Just prog -> response statusOk (render prog)

-- | Run one goal against the loaded program, in a fresh CHR session.
runGoal :: Playground -> Text -> IO Step
runGoal pg goal = case pg.loaded of
  Nothing -> pure Step {playground = pg, output = response statusError noProgram}
  Just prog -> do
    prepared <- try @SomeException (prepareQueryUnchecked prog goal)
    case prepared of
      Left exc ->
        pure Step {playground = pg, output = response statusError (renderException exc)}
      Right prep -> executeQuery pg prog prep

-- | Execute a prepared query in a fresh session and print the bindings,
-- then the store, like @--show-store@. Split out of 'runGoal'
-- so 'PreparedQuery' is named in a signature: with @NoFieldSelectors@,
-- record-dot selection resolves through the field labels the type's
-- import brings in.
executeQuery ::
  Playground ->
  CompiledProgram ->
  PreparedQuery ->
  IO Step
executeQuery pg prog prep = do
  let warns = renderWarnings prep.warnings
  executed <-
    try @SomeException $
      withCHRExtra
        (toSessionInput prog)
        hostCalls
        prep.extraProcs
        prep.extraCallables
        (executePreparedQueryWithStore prep.liftedGoals)
  pure $ case executed of
    Left exc ->
      Step {playground = pg, output = response statusError (warns ++ renderException exc)}
    -- No bindings and an empty store print nothing; still ok.
    Right r ->
      Step
        { playground = pg,
          output =
            response
              statusOk
              (warns ++ prettyQueryResult r.bindings ++ prettyStore showStoreLimit r.store)
        }

-- | The message a query or a colon command prints when nothing has been
-- loaded yet.
noProgram :: String
noProgram = "No program loaded. Press Reload first.\n"

-- ---------------------------------------------------------------------------
-- Type checking
-- ---------------------------------------------------------------------------

-- | Type-check the loaded program with the compiled type checker,
-- forcing the checker on first use, and check its rule heads against
-- their @:- constraint_use@ declarations. Errors from either make the
-- response an error (as @ychr check@ exits non-zero); warnings do not.
typecheck :: Playground -> IO Step
typecheck pg = guarded pg $ case pg.loaded of
  Nothing -> pure Step {playground = pg, output = response statusError noProgram}
  Just prog -> do
    checked <-
      try @SomeException (checkProgram pg.checker prog)
    let out = case checked of
          -- A crashed checker still shows the use violations and the
          -- exhaustiveness warnings.
          Left exc ->
            response
              statusError
              ( concat (constraintUseErrors prog.desugaredProgram)
                  ++ renderException exc
                  ++ renderWarnings (exhaustivenessReport prog)
              )
          Right check
            | not (null check.errors) ->
                response
                  statusError
                  (concat check.errors ++ renderWarnings check.warnings)
            | otherwise -> response statusOk (renderWarnings check.warnings)
    pure Step {playground = pg, output = out}

-- ---------------------------------------------------------------------------
-- Help
-- ---------------------------------------------------------------------------

-- | The @:help@ text. Only the commands the page implements: the
-- terminal REPL's full list would advertise @:begin@, @:trace@ and
-- @:time@, which the page does not run.
helpText :: String
helpText =
  unlines
    [ "Commands:",
      "  :help                  Show this help message",
      "  :list_modules          List the compiled modules",
      "  :list_files            List the compiled files",
      "  :list_declarations     List visible declarations",
      "  :info <identifier>     Show information about an identifier",
      "",
      "Anything else is a goal, run in a fresh CHR session. It prints the",
      "bindings, then the constraints left in the store."
    ]

-- ---------------------------------------------------------------------------
-- Host calls
-- ---------------------------------------------------------------------------

-- | The host-call registry every session gets: the same default the CLI
-- installs.
hostCalls :: HostCallRegistry
hostCalls = defaultHostCallRegistry
