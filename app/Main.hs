module Main (main) where

import Control.Exception (IOException, SomeException, displayException, fromException, try)
import Control.Monad (unless, when)
import Data.Maybe (fromMaybe)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.IO qualified as TIO
import Options.Applicative
import System.Directory (createDirectoryIfMissing)
import System.Exit (exitFailure)
import System.FilePath (takeDirectory, (</>))
import System.IO (hPutStr, stderr)
import System.IO.Error (ioeGetFileName)
import YCHR.Embedded (loadResources)
import YCHR.Internal.Backend.Scheme (generateSchemeWithImports, isValidSchemeIdentifier)
import YCHR.Internal.Backend.SchemeDriver (generateDriver)
import YCHR.Internal.Backend.SchemeTypes
  ( SchemeTypesOptions (..),
    SchemeTypesOutput (..),
    defaultLibraryName,
    generateSchemeTypes,
    selectModule,
  )
import YCHR.Internal.Compile.Pipeline (CompiledProgram (..))
import YCHR.Internal.Display (displayMsg, renderSplices)
import YCHR.Internal.Pretty (prettyBindings, prettyStore, showStoreLimit)
import YCHR.Internal.ProgramCheck (ProgramCheck (..), checkProgram)
import YCHR.Internal.Repl qualified as Repl
import YCHR.Internal.Resources (Resources (..))
import YCHR.Internal.Runtime.Interpreter (HostCallRegistry)
import YCHR.Internal.Runtime.Search (defaultHostCallRegistry)
import YCHR.Internal.SourceFile (ioExceptionReason)
import YCHR.Internal.VM.SExpr (VMProgram (..), serialize)
import YCHR.Run
  ( Error (..),
    Limits (..),
    PreparedGoal (..),
    QueryResult (..),
    QueryTell (..),
    Warning (..),
    compileFiles,
    prepareGoal,
    resolveQueryTellOrThrow,
    runGoalConstraint,
    runGoalConstraintWithStore,
    runPreparedGoal,
    runPreparedGoalWithStore,
  )

-- ---------------------------------------------------------------------------
-- Command-line options
-- ---------------------------------------------------------------------------

data RunOpts = RunOpts
  { goal :: T.Text,
    showBindings :: Bool,
    showStore :: Bool,
    werror :: Bool,
    noCheck :: Bool,
    dumpSplices :: Bool,
    maxFires :: Maybe Int,
    maxCalls :: Maybe Int
  }

data Target = TargetVM | TargetScheme

data CompileOpts = CompileOpts
  { outputDir :: FilePath,
    baseName :: Maybe String,
    target :: Target,
    imports :: [String],
    werror :: Bool,
    noCheck :: Bool,
    dumpSplices :: Bool
  }

data GenDriverOpts = GenDriverOpts
  { goal :: T.Text,
    imports :: [String],
    werror :: Bool,
    noCheck :: Bool,
    dumpSplices :: Bool
  }

data SchemeTypesOpts = SchemeTypesOpts
  { moduleName :: Maybe String,
    outputDir :: FilePath,
    library :: Maybe String,
    schema :: Bool,
    allTypes :: Bool,
    checked :: Bool,
    ground :: Bool,
    werror :: Bool,
    noCheck :: Bool,
    dumpSplices :: Bool
  }

data ReplOpts = ReplOpts
  { quiet :: Bool,
    showStore :: Bool,
    werror :: Bool,
    noCheck :: Bool,
    dumpSplices :: Bool,
    replBackend :: Repl.ReplBackend,
    maxFires :: Maybe Int,
    maxCalls :: Maybe Int
  }

data CheckOpts = CheckOpts
  { werror :: Bool,
    dumpSplices :: Bool
  }

data Command
  = Repl ReplOpts [FilePath]
  | Run RunOpts [FilePath]
  | Compile CompileOpts [FilePath]
  | GenDriver GenDriverOpts [FilePath]
  | SchemeTypes SchemeTypesOpts [FilePath]
  | Check CheckOpts [FilePath]

filesArg :: Parser [FilePath]
filesArg = many (argument str (metavar "FILES..."))

werrorFlag :: Parser Bool
werrorFlag = switch (long "Werror" <> help "Treat warnings as errors")

-- | @--show-store@: print the constraints left in the store after a
-- query.
showStoreFlag :: Parser Bool
showStoreFlag =
  switch (long "show-store" <> help "Print the constraints left in the store")

-- | @--max-fires N@: stop a query after N rule fires. A propagation
-- rule that loops is the common CHR bug, and without a limit the run
-- just hangs.
maxFiresFlag :: Parser (Maybe Int)
maxFiresFlag =
  limitFlag "max-fires" "Stop a query after N rule fires and report them"

-- | @--max-calls N@: the same for function calls, so a recursive
-- function that never bottoms out is caught too.
maxCallsFlag :: Parser (Maybe Int)
maxCallsFlag =
  limitFlag "max-calls" "Stop a query after N function calls and report them"

limitFlag :: String -> String -> Parser (Maybe Int)
limitFlag name desc =
  optional
    ( option
        nonNegative
        (long name <> metavar "N" <> help desc)
    )
  where
    nonNegative = eitherReader $ \s -> case reads s of
      [(n, "")] | n >= (0 :: Int) -> Right n
      _ -> Left ("expected a number >= 0, got " ++ show s)

-- | @--no-check@: skip the optional type checker entirely, both the
-- whole-program check and the per-goal \/ per-query check. Compilation
-- itself is unchanged — parse, rename, resolve and compile errors still
-- fail — and so is @--Werror@ over the warnings that remain.
noCheckFlag :: Parser Bool
noCheckFlag =
  switch (long "no-check" <> help "Skip type checking (program and goal checks)")

-- | @--dump-splices@: print the clauses spliced into the input modules by
-- @:- macro_decls@ uses to stderr. Goal macros are not dumped; they expand
-- later, in the renamer. See docs/reference/macros.md.
dumpSplicesFlag :: Parser Bool
dumpSplicesFlag =
  switch
    ( long "dump-splices"
        <> help "Print clauses spliced in by :- macro_decls to stderr"
    )

-- | @--import SPEC@, repeatable: an R6RS import spec added to the
-- generated Scheme code, for @host:@ calls to names the runtime doesn't
-- define. Checked by 'parseImportSpecs'.
importOption :: Parser [String]
importOption =
  many
    ( strOption
        ( long "import"
            <> metavar "SPEC"
            <> help "R6RS import spec to add to the generated Scheme code (repeatable)"
        )
    )

-- | Check the @--import@ values, or print an error and exit. A spec must
-- be one parenthesized form: balanced parens, the first one closing at
-- the end. Parens inside strings don't count. It is not parsed further.
parseImportSpecs :: [String] -> IO [T.Text]
parseImportSpecs = mapM check
  where
    check s =
      let t = T.strip (T.pack s)
       in if wellFormed (T.unpack t)
            then pure t
            else do
              hPutStr
                stderr
                ( "Error: --import "
                    ++ show s
                    ++ " is not an import spec: write one R6RS import set,\n"
                    ++ "       such as \"(my lib)\" or \"(only (my lib) f)\".\n"
                )
              exitFailure
    wellFormed ('(' : rest) = go (1 :: Int) False rest
    wellFormed _ = False
    go depth inStr cs = case cs of
      [] -> False
      '\\' : _ : more | inStr -> go depth True more
      '"' : more -> go depth (not inStr) more
      _ : more | inStr -> go depth True more
      '(' : more -> go (depth + 1) False more
      ')' : more
        | depth == 1 -> null more
        | otherwise -> go (depth - 1) False more
      _ : more -> go depth False more

replBackendReader :: ReadM Repl.ReplBackend
replBackendReader = eitherReader $ \t -> case t of
  "interpreter" -> Right Repl.ReplBackendInterpreter
  "chez" -> Right Repl.ReplBackendChez
  _ ->
    Left
      ("Unknown REPL backend: " ++ t ++ " (valid backends: interpreter, chez)")

replParser :: Parser Command
replParser =
  Repl
    <$> ( ReplOpts
            <$> switch (long "quiet" <> help "Suppress prompt and warnings")
            <*> showStoreFlag
            <*> werrorFlag
            <*> noCheckFlag
            <*> dumpSplicesFlag
            <*> option
              replBackendReader
              ( long "repl-backend"
                  <> metavar "BACKEND"
                  <> help "REPL backend (interpreter, chez)"
                  <> value Repl.ReplBackendInterpreter
              )
            <*> maxFiresFlag
            <*> maxCallsFlag
        )
    <*> filesArg

runParser :: Parser Command
runParser =
  Run
    <$> ( RunOpts
            <$> fmap
              T.pack
              (strOption (short 'g' <> metavar "GOAL" <> help "Goal to execute"))
            <*> switch (long "show-bindings" <> help "Print variable bindings")
            <*> showStoreFlag
            <*> werrorFlag
            <*> noCheckFlag
            <*> dumpSplicesFlag
            <*> maxFiresFlag
            <*> maxCallsFlag
        )
    <*> filesArg

targetReader :: ReadM Target
targetReader = eitherReader $ \t -> case t of
  "vm" -> Right TargetVM
  "scheme" -> Right TargetScheme
  _ -> Left ("Unknown target: " ++ t ++ " (valid targets: vm, scheme)")

compileParser :: Parser Command
compileParser =
  Compile
    <$> ( CompileOpts
            <$> strOption
              ( long "output-dir"
                  <> short 'd'
                  <> metavar "DIR"
                  <> help "Output directory"
                  <> value "."
              )
            <*> optional
              ( strOption
                  ( short 'n'
                      <> long "base-name"
                      <> metavar "NAME"
                      <> help "Base name for generated files (default: program)"
                  )
              )
            <*> option
              targetReader
              ( short 't'
                  <> metavar "TARGET"
                  <> help "Target (vm, scheme)"
                  <> value TargetVM
              )
            <*> importOption
            <*> werrorFlag
            <*> noCheckFlag
            <*> dumpSplicesFlag
        )
    <*> filesArg

genDriverParser :: Parser Command
genDriverParser =
  GenDriver
    <$> ( GenDriverOpts
            <$> fmap
              T.pack
              (strOption (short 'g' <> metavar "GOAL" <> help "Goal to execute"))
            <*> importOption
            <*> werrorFlag
            <*> noCheckFlag
            <*> dumpSplicesFlag
        )
    <*> filesArg

schemeTypesParser :: Parser Command
schemeTypesParser =
  SchemeTypes
    <$> ( SchemeTypesOpts
            <$> optional
              ( strOption
                  ( short 'm'
                      <> long "module"
                      <> metavar "MODULE"
                      <> help "Module to generate for (default: the only module in FILES)"
                  )
              )
            <*> strOption
              ( long "output-dir"
                  <> short 'd'
                  <> metavar "DIR"
                  <> help "Output directory"
                  <> value "."
              )
            <*> optional
              ( strOption
                  ( long "library"
                      <> metavar "\"(NAME ...)\""
                      <> help
                        ( "Library name (default: (ychr types MODULE), or "
                            ++ "(ychr ground-types MODULE) with --ground)"
                        )
                  )
              )
            <*> switch (long "schema" <> help "Also write the schema file")
            <*> switch (long "all" <> help "Include every type, not only exported ones")
            <*> switch (long "checked" <> help "Accessors check the constructor")
            <*> switch (long "ground" <> help "No dereferencing: for ground terms only")
            <*> werrorFlag
            <*> noCheckFlag
            <*> dumpSplicesFlag
        )
    <*> filesArg

checkParser :: Parser Command
checkParser =
  Check
    <$> (CheckOpts <$> werrorFlag <*> dumpSplicesFlag)
    <*> filesArg

-- | @ychr FILES...@: same as @ychr repl FILES...@ with default flags.
-- No flags here: optparse would pick this branch on a leading flag
-- and read the subcommand name as a file.
defaultCommandParser :: Parser Command
defaultCommandParser = Repl defaultReplOpts <$> filesArg
  where
    defaultReplOpts =
      ReplOpts
        { quiet = False,
          showStore = False,
          werror = False,
          noCheck = False,
          dumpSplices = False,
          replBackend = Repl.ReplBackendInterpreter,
          maxFires = Nothing,
          maxCalls = Nothing
        }

commandParser :: Parser Command
commandParser =
  subparser
    ( command
        "repl"
        ( info
            (replParser <**> helper)
            ( progDesc
                "Start the interactive REPL (default)"
            )
        )
        <> command
          "run"
          (info (runParser <**> helper) (progDesc "Compile and run a goal"))
        <> command
          "compile"
          ( info
              (compileParser <**> helper)
              ( progDesc
                  "Compile to a target format"
              )
          )
        <> command
          "gen-driver"
          ( info
              (genDriverParser <**> helper)
              ( progDesc
                  "Generate a Scheme driver script for a goal"
              )
          )
        <> command
          "scheme-types"
          ( info
              (schemeTypesParser <**> helper)
              ( progDesc
                  "Generate a Scheme library for a module's chr_types"
              )
          )
        <> command
          "check"
          (info (checkParser <**> helper) (progDesc "Type-check the program"))
    )
    <|> defaultCommandParser

main :: IO ()
main = do
  -- Parse before loading: '--help' and usage errors must not need a
  -- resource tree, which under MicroHs would otherwise fail a bare
  -- @ychr --help@ run from outside a YCHR source tree
  -- (dev-docs/MICROHS_GAPS.md, gap 5).
  --
  -- No 'fullDesc' modifier: it has been an effect-free modifier since
  -- optparse-applicative 0.8, and the post-0.19 source MicroHs builds
  -- from has dropped it (dev-docs/MICROHS_GAPS.md, gap 8).
  cmd <- execParser (info (commandParser <**> helper) (progDesc "CHR compiler"))
  resources <- loadResourcesOrExit
  case cmd of
    Repl opts files ->
      Repl.runRepl
        Repl.ReplOptions
          { stdlib = resources.stdlib,
            typeChecker =
              if opts.noCheck then Nothing else Just resources.typeCheckerProgram,
            hostCalls = hostCalls,
            quiet = opts.quiet,
            showStore = opts.showStore,
            werror = opts.werror,
            dumpSplices = opts.dumpSplices,
            files = files,
            replBackend = opts.replBackend,
            limits = Limits {maxFires = opts.maxFires, maxCalls = opts.maxCalls}
          }
    Run opts files -> runGoal resources opts files
    Compile opts files -> runCompile resources opts files
    GenDriver opts files -> runGenDriver resources opts files
    SchemeTypes opts files -> runSchemeTypes resources opts files
    Check opts files -> runCheck resources opts files

-- | Load the two resources the CLI runs on. Both providers hand back
-- values that were decoded before the binary ran — a Template Haskell
-- splice under GHC, the modules @make resources@ writes under MicroHs
-- (@dev-docs\/MICROHS_PERFORMANCE.md@, option B) — so neither reads the
-- filesystem and the 'Left' branch is unreachable in the shipped
-- executable. It stays because the loader's type admits a failure, and
-- a library embedder may supply one that does.
loadResourcesOrExit :: IO Resources
loadResourcesOrExit = do
  result <- loadResources
  case result of
    Left err -> do
      hPutStr stderr ("Error: " ++ T.unpack err ++ "\n")
      exitFailure
    Right resources -> pure resources

-- ---------------------------------------------------------------------------
-- Subcommands
-- ---------------------------------------------------------------------------

runGoal :: Resources -> RunOpts -> [FilePath] -> IO ()
runGoal resources opts files = withCompiled resources files $ \prog warnings -> do
  dumpSplicesIf opts.dumpSplices prog
  printWarnings warnings
  typeWarnings <- typeCheckUnless opts.noCheck resources prog
  prepResult <- try @SomeException (prepareGoal prog opts.goal)
  case prepResult of
    Left exc -> reportErrorAndExit exc
    Right prepared -> do
      let constraint = prepared.constraint
      printWarnings prepared.warnings
      exitOnWerror opts.werror (warnings ++ typeWarnings ++ prepared.warnings)
      -- Without the checker the goal runs through 'runGoalConstraint',
      -- the same unchecked entry point the library exposes; with it,
      -- 'runPreparedGoal' type-checks the goal first.
      outcome <-
        try @SomeException $
          let tc = resources.typeCheckerProgram
              lim = Limits {maxFires = opts.maxFires, maxCalls = opts.maxCalls}
           in case (opts.noCheck, opts.showStore) of
                (True, True) -> runGoalConstraintWithStore lim prog hostCalls constraint
                (True, False) -> noStore <$> runGoalConstraint lim prog hostCalls constraint
                (False, True) -> runPreparedGoalWithStore lim tc prog hostCalls constraint
                (False, False) -> noStore <$> runPreparedGoal lim tc prog hostCalls constraint
      case outcome of
        Left exc -> reportErrorAndExit exc
        Right result -> do
          when opts.showBindings (putStr (prettyBindings result.bindings))
          when opts.showStore (putStr (prettyStore showStoreLimit result.store))
  where
    noStore bs = QueryResult {bindings = bs, store = []}
    reportErrorAndExit exc = do
      case fromException exc of
        Just err -> hPutStr stderr (displayMsg (err :: Error))
        Nothing -> hPutStr stderr ("Error: " ++ displayException exc ++ "\n")
      exitFailure

-- | Write generated output to a file, creating its directory first.
-- A failure (bad path, no permission, …) prints "Error: cannot write
-- <path>: <reason>" and exits 1, instead of an uncaught 'IOException';
-- success prints the path, as every target already did.
--
-- Reports 'ioeGetFileName' when set: mkdir can fail on a parent dir
-- (@-d file\/sub@).
writeOutputFile :: FilePath -> Text -> IO ()
writeOutputFile outPath contents = do
  result <- try @IOException $ do
    createDirectoryIfMissing True (takeDirectory outPath)
    TIO.writeFile outPath contents
  case result of
    Left e -> do
      let path = fromMaybe outPath (ioeGetFileName e)
          msg = "Error: cannot write " ++ path ++ ": " ++ T.unpack (ioExceptionReason e)
      hPutStr stderr (msg ++ "\n")
      exitFailure
    Right () -> putStrLn outPath

runCompile :: Resources -> CompileOpts -> [FilePath] -> IO ()
runCompile resources opts files = do
  imports <- parseImportSpecs opts.imports
  case opts.target of
    TargetVM | not (null imports) -> do
      hPutStr stderr "Error: --import only applies to -t scheme.\n"
      exitFailure
    _ -> pure ()
  withCompiled resources files $ \prog warnings -> do
    dumpSplicesIf opts.dumpSplices prog
    printWarnings warnings
    typeWarnings <- typeCheckUnless opts.noCheck resources prog
    exitOnWerror opts.werror (warnings ++ typeWarnings)
    let vmp =
          VMProgram
            { program = prog.program,
              exportedSet = prog.exportedSet,
              symbolTable = prog.symbolTable
            }
        name = maybe (T.pack "program") T.pack opts.baseName
    case opts.target of
      TargetVM -> do
        let outPath = opts.outputDir </> T.unpack name ++ ".vm"
        writeOutputFile outPath (serialize vmp)
      TargetScheme -> do
        unless (isValidSchemeIdentifier name) $ do
          hPutStr
            stderr
            ( "Error: --base-name "
                ++ show (T.unpack name)
                ++ " is not a valid Scheme identifier; the Scheme target uses\n"
                ++ "       it as the library's final segment and as the exported\n"
                ++ "       program-info binding name.\n"
            )
          exitFailure
        let libName = [T.pack "ychr", T.pack "generated", name]
            outPath =
              opts.outputDir </> "ychr" </> "generated" </> T.unpack name ++ ".sls"
        writeOutputFile
          outPath
          (generateSchemeWithImports imports libName prog.symbolTable vmp prog.opTable)
        schemeRuntimeNote

runGenDriver :: Resources -> GenDriverOpts -> [FilePath] -> IO ()
runGenDriver resources opts files = do
  imports <- parseImportSpecs opts.imports
  withCompiled resources files $ \prog warnings -> do
    dumpSplicesIf opts.dumpSplices prog
    printWarnings warnings
    typeWarnings <- typeCheckUnless opts.noCheck resources prog
    -- 'prepareGoal' parses the goal and canonicalizes bare
    -- data-constructor references in its arguments, so they reach the
    -- runtime in the same flat-functor form the compiled head patterns
    -- expect.
    prepResult <- try @SomeException (prepareGoal prog opts.goal)
    prepared <- case prepResult of
      Left e -> reportGenErrorAndExit e
      Right prepared -> pure prepared
    printWarnings prepared.warnings
    outcome <- try @SomeException (resolveQueryTellOrThrow prog prepared.constraint)
    queryTell <- case outcome of
      Left e -> reportGenErrorAndExit e
      Right queryTell -> pure queryTell
    -- Combine file-level, type-check, and goal-level warnings into a
    -- single Werror decision so a single run reports every warning
    -- before exiting.
    exitOnWerror opts.werror (warnings ++ typeWarnings ++ prepared.warnings)
    case generateDriver imports (T.pack "program") queryTell.name queryTell.args of
      Left err -> do
        putStr (displayMsg err)
        exitFailure
      Right driver -> do
        TIO.putStr driver
        schemeRuntimeNote
  where
    reportGenErrorAndExit exc = do
      case fromException exc of
        Just err -> putStr (displayMsg (err :: Error))
        Nothing -> hPutStr stderr ("Error: " ++ displayException exc ++ "\n")
      exitFailure

runSchemeTypes :: Resources -> SchemeTypesOpts -> [FilePath] -> IO ()
runSchemeTypes resources opts files =
  withCompiled resources files $ \prog warnings -> do
    dumpSplicesIf opts.dumpSplices prog
    printWarnings warnings
    typeWarnings <- typeCheckUnless opts.noCheck resources prog
    exitOnWerror opts.werror (warnings ++ typeWarnings)
    modName <- case selectModule prog files (T.pack <$> opts.moduleName) of
      Left err -> putStr (displayMsg err) >> exitFailure
      Right m -> pure m
    libName <- case opts.library of
      Nothing -> pure (defaultLibraryName opts.ground modName)
      Just l -> case parseLibraryName l of
        Just segs -> pure segs
        Nothing -> do
          hPutStr
            stderr
            ( "Error: --library "
                ++ show l
                ++ " is not a library name: write it as \"(name ...)\", with\n"
                ++ "       every part a valid Scheme identifier.\n"
            )
          exitFailure
    let options =
          SchemeTypesOptions
            { moduleName = modName,
              libraryName = libName,
              allTypes = opts.allTypes,
              checked = opts.checked,
              ground = opts.ground
            }
    case generateSchemeTypes options prog of
      Left errs -> do
        mapM_ (putStr . displayMsg) errs
        exitFailure
      Right out -> do
        let base = foldl (</>) opts.outputDir (map T.unpack libName)
        writeOutputFile (base ++ ".sls") out.library
        writeOutputFile (base </> "records.sls") out.records
        when opts.schema $ writeOutputFile (base ++ ".schema.scm") out.schema
        schemeRuntimeNote
  where
    parseLibraryName l =
      let t = T.strip (T.pack l)
       in case T.stripPrefix (T.pack "(") t >>= T.stripSuffix (T.pack ")") of
            Just inner
              | segs@(_ : _) <- T.words inner,
                all isValidSchemeIdentifier segs ->
                  Just segs
            _ -> Nothing

runCheck :: Resources -> CheckOpts -> [FilePath] -> IO ()
runCheck resources opts files =
  withCompiled resources files $ \prog warnings -> do
    dumpSplicesIf opts.dumpSplices prog
    printWarnings warnings
    typeWarnings <- typeCheckOrExit resources prog
    exitOnWerror opts.werror (warnings ++ typeWarnings)

-- ---------------------------------------------------------------------------
-- Helpers
-- ---------------------------------------------------------------------------

-- | Point at the Scheme runtime after emitting Scheme.
--
-- Generated code imports @(ychr runtime)@ and friends, which live in
-- @scheme\/@ in the YCHR source tree rather than in the installed
-- package — so an installed @ychr@ can emit Scheme it cannot itself run.
-- Written to stderr to keep stdout a clean list of generated paths (or,
-- for @gen-driver@, the driver source).
schemeRuntimeNote :: IO ()
schemeRuntimeNote =
  hPutStr stderr $
    "Note: the generated code imports the YCHR Scheme runtime\n"
      ++ "      ((ychr runtime) and friends). That runtime is not installed\n"
      ++ "      with this program; it lives in scheme/ in the YCHR source\n"
      ++ "      tree. Add that directory to your Scheme library path to run\n"
      ++ "      the output. See docs/how-to/scheme-repl.md.\n"

-- | Compile @files@ (or an empty program if @files@ is empty) and
-- pass the resulting 'CompiledProgram' and warnings to the
-- continuation. On compilation failure, print the diagnostic to
-- stdout and exit non-zero — the continuation does not run.
--
-- The standard library is not compiled whole (@includeStdlib@ is
-- 'False'): only the libraries the program imports are pulled in.
withCompiled ::
  Resources ->
  [FilePath] ->
  (CompiledProgram -> [Warning] -> IO ()) ->
  IO ()
withCompiled resources files k = do
  result <- compileFiles resources.stdlib False files
  case result of
    Left err -> do
      putStr (displayMsg err)
      exitFailure
    Right (prog, warnings) -> k prog warnings

-- | Print the declaration-macro splices of @prog@ to stderr when
-- @--dump-splices@ was given. The dump comes before any warnings, so a
-- `--dump-splices` run reads top-down as: what was spliced, then what
-- the compiler thought of it. See
-- [macros.md](../docs/reference/macros.md#dumping-the-splices).
dumpSplicesIf :: Bool -> CompiledProgram -> IO ()
dumpSplicesIf dump prog =
  when dump (hPutStr stderr (renderSplices prog.splices))

-- | Type-check @prog@ and return the warnings to fold into the caller's
-- @--Werror@ decision, unless @--no-check@ was given — in which case the
-- checker does not run at all and there are no type or exhaustiveness
-- warnings. The
-- @--no-check@ case still compiles and still reports compile warnings.
typeCheckUnless :: Bool -> Resources -> CompiledProgram -> IO [Warning]
typeCheckUnless noCheck resources prog
  | noCheck = pure []
  | otherwise = typeCheckOrExit resources prog

-- | Type-check the compiled program with the loaded type-checker, check
-- its rule heads against their @:- constraint_use@ declarations, and
-- check its functions for exhaustiveness (independent passes, but part
-- of type checking as far as the CLI and @--no-check@ are concerned).
-- If any reports errors, print them all to stderr and exit non-zero.
-- Otherwise print the warnings and return them, so the caller can
-- fold them into its @--Werror@ decision together with the compile-time
-- warnings.
typeCheckOrExit :: Resources -> CompiledProgram -> IO [Warning]
typeCheckOrExit resources prog = do
  check <- checkProgram resources.typeCheckerProgram prog
  unless (null check.errors) $ do
    mapM_ (hPutStr stderr) check.errors
    exitFailure
  printWarnings check.warnings
  pure check.warnings

printWarnings :: [Warning] -> IO ()
printWarnings = mapM_ (hPutStr stderr . displayMsg)

exitOnWerror :: Bool -> [Warning] -> IO ()
exitOnWerror enabled ws = when (enabled && not (null ws)) exitFailure

hostCalls :: HostCallRegistry
hostCalls = defaultHostCallRegistry
