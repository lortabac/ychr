{-# LANGUAGE OverloadedStrings #-}

-- | The compilation pipeline: parsing, renaming, resolving, desugaring,
-- and compiling CHR modules to VM programs.
--
-- Separate from "YCHR.Run" so that lower layers (the runtime session,
-- the type checker's own compilation in
-- "YCHR.Internal.TypeCheck.Compiled") can use it without an import
-- cycle.
module YCHR.Internal.Compile.Pipeline
  ( -- * Compilation
    Error (..),
    GoalRejection (..),
    Warning (..),
    ExhaustivenessWarning,
    CompiledProgram (..),
    ModuleSplices (..),
    ExportResolution (..),
    compileModules,
    compileFiles,
    compileParsedModules,
    compileOrThrow,
  )
where

import Control.Exception (Exception, throwIO)
import Data.Bifunctor (first)
import Data.IntMap.Strict (IntMap)
import Data.IntSet (IntSet)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Text.Parsec (ParseError)
import YCHR.Internal.Collect
  ( CollectError (..),
    ModuleImportScope (..),
    addLibraryPrelude,
    resolveLibraryClosure,
    rewriteImports,
    selfNamedLibraryImports,
    unknownModuleImports,
  )
import YCHR.Internal.Collected (CollectedModule)
import YCHR.Internal.Compile (CompileError, compile)
import YCHR.Internal.DeclMacro
  ( DeclMacroError (..),
    ExpandedModule (..),
    buildDeclMacroEnv,
    expandAndConvert,
    scopeFromModule,
    scopeName,
  )
import YCHR.Internal.Desugar
  ( DesugarError,
    desugarProgram,
    extractSymbolTable,
    liftAllLambdas,
  )
import YCHR.Internal.Desugar.Disjunction (lowerDisjunctions)
import YCHR.Internal.Desugar.Inline (inlineFunctions)
import YCHR.Internal.Desugared qualified as D
import YCHR.Internal.Diagnostic (Diagnostic (..), noDiag)
import YCHR.Internal.Exhaustiveness (ExhaustivenessWarning, checkExhaustiveness)
import YCHR.Internal.Interpreter.Slots (SlotProgram, lowerProgram)
import YCHR.Internal.PExpr (PExpr (Atom))
import YCHR.Internal.Parsed
  ( AnnP (..),
    Import (..),
    Module (..),
    OpDecl,
    SourceLoc (..),
    dummyLoc,
    noAnnP,
  )
import YCHR.Internal.Parser
  ( ModuleHeader (..),
    OpTable,
    ParseValidationError (..),
    SourceItem (..),
    buildModuleOpTable,
    builtinOps,
    collectModuleHeader,
    defaultModuleNameForSource,
    extractOpDecls,
    mergeOps,
    parseModuleTermsWith,
    scanModuleTerms,
  )
import YCHR.Internal.Rename
  ( QueryRenameEnv,
    RenameError,
    RenameInputs (..),
    RenameWarning,
    Renamed (..),
    buildExportEnv,
    buildQueryRenameEnv,
    renameProgram,
  )
import YCHR.Internal.Rename.Types (toListExport)
import YCHR.Internal.Resolve
  ( FunVisibility,
    ResolveError,
    buildQueryFunctionVisibility,
    checkReservedModuleNames,
    resolveProgram,
  )
import YCHR.Internal.SourceFile (readUtf8File)
import YCHR.Internal.StdLib (StdLib (..))
import YCHR.Internal.TypeCheck.Error (TypeCheckError, TypeCheckWarning)
import YCHR.Internal.Types (SymbolTable)
import YCHR.Internal.Types qualified as Types
import YCHR.Internal.VM (Program (..), StackFrame)
import YCHR.Internal.VM.Closure (closureFailure, danglingTargets)
import YCHR.Internal.VM.Index (indexablePositions)

-- | Anything that can stop a program from compiling or running, tagged by
-- the phase that rejected it.
--
-- 'compileModules' and 'compileFiles' /return/ this as a 'Left';
-- everything downstream (the query entry points, 'YCHR.Convert', the
-- 'YCHR.DSL' runners) throws it, since it is an 'Exception' instance. That
-- is deliberate: a single type to catch regardless of which phase failed.
--
-- Render it with 'YCHR.Run.displayError', not 'show' — the derived 'Show'
-- dumps the internal diagnostic representation, whereas 'displayError'
-- produces the @file:line:col: YCHR-NNNNN@ form the @ychr@ CLI prints.
--
-- The constructors are exported so callers can tell /which/ phase failed,
-- but their payloads are internal diagnostic types (from
-- @YCHR.Internal.*@) with no compatibility guarantee. Treat this as a tag
-- you may match on, plus a value you render — not a structure to
-- destructure.
data Error
  = -- | A source file could not be read: missing, a directory,
    -- unreadable, or not valid UTF-8. Carries the path and a reason
    -- (see 'YCHR.Internal.SourceFile.readUtf8File'). Returned by
    -- 'compileFiles' as a 'Left'.
    FileReadError FilePath Text
  | -- | A file failed to parse.
    ParseError FilePath ParseError
  | -- | Parsed terms that are not valid CHR items.
    ParseValidationErrors [AnnP ParseValidationError]
  | -- | Errors from expanding declaration macros (@:- macro_decls@),
    -- including conversion errors in generated clauses. If there are
    -- also plain 'ParseValidationErrors', they're reported here too.
    DeclMacroErrors [Diagnostic DeclMacroError]
  | -- | Errors from collecting modules and library imports.
    CollectErrors [Diagnostic CollectError]
  | -- | Errors from the renamer.
    RenameErrors [Diagnostic RenameError]
  | -- | Errors from desugaring, lambda lifting and inlining.
    DesugarErrors [Diagnostic DesugarError]
  | -- | Errors from the resolve phase (flattening, declaration checks).
    ResolveErrors [Diagnostic ResolveError]
  | -- | Errors from the CHR-to-VM compiler.
    CompileErrors [Diagnostic CompileError]
  | -- | Two operator declarations that cannot live in one table.
    OperatorConflict (AnnP Text)
  | -- | Type errors detected when checking a goal or query before
    -- execution. The compiled program itself was well-typed; the
    -- diagnostics here pertain only to the user-submitted goal.
    TypeErrors [Diagnostic TypeCheckError]
  | -- | A live REPL session received a query that introduces anonymous
    -- lambdas. Live sessions cannot grow the procedure map after the
    -- effect stack has started, so such queries are rejected. Carries
    -- the source location and originating expression of the first
    -- offending lambda so the diagnostic can point at it directly.
    LambdasInLiveQuery SourceLoc PExpr
  | -- | A runtime error raised by 'YCHR.Internal.Runtime.Error.runtimeError'' /
    -- 'YCHR.Internal.Runtime.Error.runtimeErrorS'. Carries the detail message and
    -- the call stack at the throw site (newest frame first), which the
    -- 'Display' instance renders frame-by-frame through
    -- 'YCHR.Internal.Display.displayMsgWithSrcLoc'. Thrown from runtime helpers
    -- so the test harness (and the REPL) can catch and display it
    -- instead of the process exiting unconditionally.
    RuntimeError String [StackFrame]
  | -- | The CLI received a goal via @ychr run -g GOAL@ whose top-level
    -- name does not resolve to a declared constraint. Distinct from
    -- 'ResolveErrors' so the diagnostic can hint that the REPL accepts
    -- broader goal forms (bare expressions, conjunctions, @is@, @=@).
    -- Carries the original 'Types.Constraint' (for name+arity in the
    -- message) and a tag distinguishing the rejection mode.
    GoalNotAConstraint Types.Constraint GoalRejection
  | -- | A @ychr gen-driver@ goal argument contains an anonymous lambda.
    -- The driver is a standalone script over an /already generated/
    -- Scheme library: it cannot add the lifted @__lambda_N@ procedure
    -- the lambda needs, nor an entry for it in that library's
    -- callables table. Carries the offending lambda in its surface
    -- @fun(...) -> body@ shape, for the message.
    LambdasInSchemeDriver Types.Term
  deriving (Show)

-- | Why a goal was rejected as not-a-constraint. Used by the
-- 'GoalNotAConstraint' 'Error' constructor.
data GoalRejection
  = -- | The unqualified goal name has no matching export in any loaded
    -- module (e.g. @ychr run -g 'true'@ when no @true/0@ constraint is
    -- declared).
    NoSuchConstraint
  | -- | The unqualified goal name is exported by more than one module
    -- and is therefore ambiguous. Carries the module names.
    AmbiguousConstraint [Text]
  | -- | The qualified goal name names a module that does not export it.
    -- Carries the resolved name for the message.
    ConstraintNotExported Types.QualifiedName
  | -- | The goal name resolves successfully, but to a function rather
    -- than a constraint (e.g. @ychr run -g '1 + 1'@ resolves to
    -- @prelude:+/2@, which is a function). Carries the resolved name.
    NotAConstraintItem Types.QualifiedName
  | -- | The goal names a macro whose expansion is not exactly one goal:
    -- a conjunction of several goals, or none at all. The single-goal entry points
    -- (@ychr run -g@, @gen-driver@, 'YCHR.Run.runProgramWithGoal') parse
    -- a goal as exactly one constraint and cannot represent more; use
    -- the REPL or a multi-goal query instead.
    MacroNotSingleGoal
  deriving (Show)

instance Exception Error

-- | A non-fatal diagnostic. Compilation succeeded; something in the
-- program is nonetheless suspicious — an undeclared data constructor, a
-- function whose equations are not exhaustive, a rule that can never
-- fire.
--
-- Returned alongside the 'CompiledProgram' rather than thrown. The @ychr@
-- CLI's @--Werror@ is simply "treat a non-empty list as failure"; an
-- embedder decides for itself. Render with 'YCHR.Run.displayWarning'.
--
-- 'TypeCheckWarnings' and 'ExhaustivenessWarnings' are the exceptions
-- to "returned alongside the 'CompiledProgram'": they belong to type
-- checking, a separate pass the caller runs on the compiled program, so
-- @--no-check@ skips them. Both come from
-- 'YCHR.Internal.ProgramCheck.checkProgram'; @typeCheckGoals@ gives
-- 'TypeCheckWarnings' only.
--
-- As with 'Error', the payloads are internal types; match on the
-- constructor, render the value.
data Warning
  = -- | Warnings from the renamer.
    RenameWarnings [Diagnostic RenameWarning]
  | -- | Functions whose equations are not exhaustive.
    ExhaustivenessWarnings [Diagnostic ExhaustivenessWarning]
  | -- | Warnings from the type checker.
    TypeCheckWarnings [Diagnostic TypeCheckWarning]
  deriving (Show)

-- | A compiled CHR program together with module visibility information.
data CompiledProgram = CompiledProgram
  { -- | The VM program.
    program :: Program,
    -- | 'program' in the Haskell interpreter's slot phase
    -- ('YCHR.Internal.Interpreter.Slots'): the same procedures with every
    -- local variable resolved to a per-procedure integer slot, which is
    -- the lookup table the interpreter runs against. Carried here for
    -- the same reason as 'queryRenameEnv': building it per session
    -- rewrites the whole program — the compiled type-checker is 901
    -- procedures — before a goal has done any work at all. The field is
    -- lazy twice over: never forced by compile-only users ('ychr check',
    -- the Scheme backend), and within the phase each procedure's body is
    -- a thunk until that procedure is first called.
    slotProgram :: SlotProgram,
    -- | The @(constraint type, argument position)@ pairs the program
    -- looks up through a 'Foreach' index condition
    -- ('YCHR.Internal.VM.Index.indexablePositions'), which is what the
    -- runtime's per-argument store indexes are built for. Carried here
    -- for the same reason as 'slotProgram', and lazy for the same reason:
    -- the walk covers every procedure of the program, prelude included,
    -- so rebuilding it per session is visible on a short goal, while
    -- compile-only users never need it.
    indexPositions :: IntMap IntSet,
    -- | What each unqualified exported name resolves to, for goals.
    exportMap :: Map Types.UnqualifiedIdentifier ExportResolution,
    -- | Every exported name, qualified.
    exportedSet :: Set Types.QualifiedIdentifier,
    -- | The constraint-type indices the program was compiled against.
    symbolTable :: SymbolTable,
    -- | Every module of the program, libraries included.
    allModules :: [CollectedModule],
    -- | The operator table queries are parsed with: the built-in
    -- operators plus every loaded module's exported ones.
    opTable :: OpTable,
    -- | All functions in the desugared program (for call dispatch in queries).
    allFunctions :: [D.Function],
    -- | Counter for the next lambda index (to avoid collisions in queries).
    nextLambdaIndex :: Int,
    -- | Function-visibility table for query-time 'YCHR.Internal.Resolve.termToExpr'
    -- calls. Mirrors the synthetic @\<query\>@ module the renamer
    -- builds: every function declared by any loaded module is in scope
    -- for a query.
    queryFunctionVisibility :: FunVisibility,
    -- | Renaming environment for query terms, mirroring the same
    -- synthetic @\<query\>@ module. Carried here rather than rebuilt
    -- per query: building it walks every module, and the
    -- compile-once\/query-many entry points would otherwise pay that
    -- cost on every goal. The field is lazy, so compile-only users
    -- ('ychr check') never build it.
    queryRenameEnv :: QueryRenameEnv,
    -- | The desugared program (before lambda lifting), for type checking.
    desugaredProgram :: D.Program,
    -- | The program's non-exhaustive functions. Not part of the compile
    -- warnings: this check belongs to type checking, so only
    -- 'YCHR.Internal.ProgramCheck' reports it, and @--no-check@ never
    -- does. The field is lazy only to skip the work under @--no-check@;
    -- a strict field would give the same results. Until forced, the
    -- thunk keeps the resolved program alive.
    exhaustivenessWarnings :: [Diagnostic ExhaustivenessWarning],
    -- | The clauses declaration macros spliced into the input modules, in
    -- input order. Empty for DSL input, which has no directives (see
    -- 'compileParsedModules'). Only @--dump-splices@ reads it. It stays a
    -- thunk over each module's expanded terms until something forces it,
    -- so a long-lived 'CompiledProgram' (a REPL session, an embedder)
    -- keeps those terms alive; the CLI's is short-lived.
    splices :: [ModuleSplices]
  }

-- | The clauses declaration macros spliced into one module, with the
-- input file the module came from. For @--dump-splices@; see
-- 'YCHR.Internal.Display.renderSplices'. 'items' holds only the
-- generated items (a non-empty 'expansion'); user-written clauses are
-- not in it.
data ModuleSplices = ModuleSplices
  { -- | The module's name.
    moduleName :: Text,
    -- | The input file it came from.
    file :: FilePath,
    -- | The generated items.
    items :: [SourceItem]
  }

-- | What an unqualified name in a goal resolves to, given everything the
-- program exports. 'AmbiguousExport' carries the competing module names so
-- a diagnostic can list them; resolving it requires the caller to qualify.
data ExportResolution
  = -- | Exactly one module exports it.
    UniqueExport Types.QualifiedName
  | -- | Several do; carries their module names.
    AmbiguousExport [Text]
  deriving (Show, Eq)

-- | Compile CHR modules from in-memory source text.
--
-- Every module is compiled together as one program, so they may import
-- each other in any order; the list is a set of inputs, not a sequence.
-- The 'FilePath' of each pair is used only for diagnostics and need not
-- exist on disk — pass a Template Haskell splice or a string literal to
-- build a self-contained binary. Use 'compileFiles' to read from disk
-- instead, or 'compileParsedModules' for programs built with "YCHR.DSL".
--
-- The 'StdLib' is the parsed bundled library, an explicit input because
-- the @ychr@ library carries no compile-time embedding of its own. Build
-- it with 'YCHR.Internal.StdLib.parseStdLib' from the @libraries\/*.chr@
-- sources — the @ychr@ executable's embedding component
-- (@embed\/YCHR\/Embedded.hs@) does exactly that.
--
-- The 'Bool' is @includeStdlib@: pass 'True' to make the bundled
-- libraries (@prelude@, @aggregates@, @chr@, @files@, @lists@, @maybe@,
-- @meta@, @pairs@, @search@, @state@, @strings@) available for
-- @:- use_module(library(…))@, which is what you almost always want —
-- the prelude supplies arithmetic and comparison. 'False' compiles
-- against nothing but the given modules; the CLI uses it so that a
-- program's own diagnostics are not diluted by stdlib warnings. Either
-- way the prelude is seeded, so the 'StdLib' is required.
--
-- Warnings accompany a successful compile; see 'Warning'.
compileModules ::
  StdLib -> Bool -> [(FilePath, Text)] -> Either Error (CompiledProgram, [Warning])
compileModules (StdLib stdlib) includeStdlib inputs = do
  -- Phase 1: lightweight first parse of each user file to collect the
  -- module name, exported operators, header use_module imports, and the
  -- location at which header parsing stopped.
  userHeaders <-
    first (\(fp, e) -> ParseError fp e) $
      traverse (\(fp, src) -> (fp,) <$> first (fp,) (collectModuleHeader fp src)) inputs
  -- Resolve the transitive closure of library imports starting from the
  -- libraries each user header asks for (plus prelude as an implicit
  -- seed, and every stdlib library if includeStdlib is True).
  let userLibrarySeeds =
        noAnnP "prelude"
          : [ AnnP n loc p
            | (_, h) <- userHeaders,
              AnnP (LibraryImport n _) loc p <- h.headerImports
            ]
  libraryMods <-
    first
      CollectErrors
      ( resolveLibraryClosure
          includeStdlib
          stdlib
          userLibrarySeeds
      )
  -- Build the module-name → exported-operators map used by per-module op
  -- table construction and by the renamer's UnknownOperatorImport check.
  let stdlibOpExports = Map.fromList [(m.name, extractOpDecls m) | m <- libraryMods]
      userOpExports = Map.fromList [(h.modName, h.exportOps) | (_, h) <- userHeaders]
      -- Left-biased, so a user module shadowing a same-named library
      -- also supplies that name's operators — matching the module
      -- dedup in 'finalizeCompilation'.
      opExports = userOpExports `Map.union` stdlibOpExports
      preludeOps = Map.findWithDefault [] "prelude" opExports
  -- Read each user file with its own operator table. An operator
  -- conflict aborts with OperatorConflict.
  userTerms <-
    traverse
      ( \((fp, src), (_, hdr)) -> do
          table <- case buildModuleOpTable builtinOps preludeOps opExports hdr of
            Left conflict ->
              Left (OperatorConflict (AnnP conflict hdr.modLoc hdr.modOrigin))
            Right t -> Right t
          first (ParseError fp) (parseModuleTermsWith table fp src)
      )
      (zip inputs userHeaders)
  -- Expand declaration macros, then convert. Macros come from user
  -- modules and the library closure, minus libraries a user module
  -- shadows ('finalizeCompilation' drops those too).
  let scanned =
        [ scanModuleTerms (defaultModuleNameForSource fp) ts
        | ((fp, _), ts) <- zip inputs userTerms
        ]
      userScopes = map scopeFromModule scanned
      -- Names as conversion gives them (@:- module@ may not be first).
      userModNames = Set.fromList (map scopeName userScopes)
      libScopes =
        [scopeFromModule m | m <- libraryMods, Set.notMember m.name userModNames]
      macroEnv = buildDeclMacroEnv (userScopes ++ libScopes)
  checkDuplicateModules (map fst inputs) scanned
  checkReservedModules scanned
  checkModuleImports stdlib scanned
  let expanded =
        [ expandAndConvert macroEnv scope ts
        | (scope, ts) <- zip userScopes userTerms
        ]
      parsed = map (.converted) expanded
      validationErrors = concatMap (.parseErrors) expanded
      declErrors = concatMap (.expansionErrors) expanded
      -- Only modules that actually spliced something get a dump block.
      spliceDump =
        [ ModuleSplices
            { moduleName = scopeName scope,
              file = fp,
              items = em.splices
            }
        | (fp, scope, em) <- zip3 (map fst inputs) userScopes expanded,
          not (null em.splices)
        ]
  case (declErrors, validationErrors) of
    ([], []) -> pure ()
    ([], errs) -> Left (ParseValidationErrors errs)
    (des, errs) ->
      Left (DeclMacroErrors (des ++ map (noDiag . fmap DeclMacroParseError) errs))
  let trailingLoc =
        Map.fromList [(h.modName, h.trailingLoc) | (_, h) <- userHeaders]
  finalizeCompilation
    libraryMods
    opExports
    SourceInfo
      { trailingLocs = trailingLoc,
        inputPaths = map fst inputs,
        splices = spliceDump
      }
    parsed

-- | Compile already-parsed modules. This is the entry point used by
-- "YCHR.DSL" callers that build 'Module' values in Haskell rather than
-- parsing @.chr@ text.
--
-- A 'Module' has no directives left, so DSL modules can't use
-- declaration macros.
--
-- The library closure (prelude plus every @use_module(library(_))@ in
-- the input modules' import lists, plus all stdlib libraries when
-- @includeStdlib@ is 'True') is resolved internally; operator
-- declarations come from each module's own export list via
-- 'extractOpDecls'. There is no per-module @trailingLoc@ since the
-- input was not parsed from text — the renamer's
-- "use_module-after-non-import" check is therefore a no-op for these
-- modules, which is the right behaviour for programmatically built
-- input.
compileParsedModules ::
  StdLib -> Bool -> [Module] -> Either Error (CompiledProgram, [Warning])
compileParsedModules (StdLib stdlib) includeStdlib parsed = do
  let userLibrarySeeds =
        noAnnP "prelude"
          : [ AnnP n loc p
            | m <- parsed,
              AnnP (LibraryImport n _) loc p <- m.imports
            ]
  libraryMods <-
    first
      CollectErrors
      ( resolveLibraryClosure
          includeStdlib
          stdlib
          userLibrarySeeds
      )
  let stdlibOpExports = Map.fromList [(m.name, extractOpDecls m) | m <- libraryMods]
      userOpExports = Map.fromList [(m.name, extractOpDecls m) | m <- parsed]
      -- Left-biased for the same reason as in 'compileModules'.
      opExports = userOpExports `Map.union` stdlibOpExports
  -- Same checks, same order, as 'compileModules', so both report the
  -- same code.
  checkDuplicateModules [] parsed
  checkReservedModules parsed
  checkModuleImports stdlib parsed
  finalizeCompilation libraryMods opExports noSourceInfo parsed

-- | What compiling from source text knows about the user modules beyond
-- the modules themselves. DSL-built input has none of it
-- ('noSourceInfo').
data SourceInfo = SourceInfo
  { -- | Trailing-location map for the renamer's "use_module after
    -- non-import" check.
    trailingLocs :: Map Text (Maybe SourceLoc),
    -- | The input file each user module came from, positionally aligned
    -- with the user modules.
    inputPaths :: [FilePath],
    -- | The clauses declaration macros spliced into the input modules.
    splices :: [ModuleSplices]
  }

-- | The 'SourceInfo' of DSL-built input: no files, no directives.
noSourceInfo :: SourceInfo
noSourceInfo = SourceInfo {trailingLocs = Map.empty, inputPaths = [], splices = []}

-- | 'compileParsedModules' with the whole standard library, throwing the
-- 'Error' and dropping the warnings. Shared by "YCHR.DSL" and
-- "YCHR.Convert".
compileOrThrow :: StdLib -> [Module] -> IO CompiledProgram
compileOrThrow stdlib modules = case compileParsedModules stdlib True modules of
  Left err -> throwIO err
  Right (cp, _warnings) -> pure cp

-- | Shared post-parse, post-library-resolution pipeline: rename, resolve,
-- desugar, lambda-lift, compile, and assemble the resulting
-- 'CompiledProgram'. Both 'compileModules' (after parsing user files)
-- and 'compileParsedModules' (with no parse step) call this.
finalizeCompilation ::
  -- | Library modules (already-resolved closure).
  [Module] ->
  -- | Per-module operator exports (stdlib + user).
  Map Text [OpDecl] ->
  SourceInfo ->
  -- | User modules (parsed).
  [Module] ->
  Either Error (CompiledProgram, [Warning])
finalizeCompilation libraryMods opExports sources parsed = do
  checkDuplicateModules sources.inputPaths parsed
  -- For the DSL path ('compileParsedModules'). 'compileModules' already
  -- checked 'scanned'.
  checkReservedModules parsed
  -- A bundled library is dropped when a user module carries its name:
  -- module identity is the name alone, so keeping both would list two
  -- providers for every name the library exports and make each use
  -- ambiguous (YCHR-20012) — even when the two are the very same source,
  -- as in @ychr check libraries\/pairs.chr libraries\/maybe.chr@, where
  -- @pairs@ pulls the embedded @maybe@ into the closure alongside the
  -- one given on the command line. The explicitly supplied module wins;
  -- 'compileModules' and 'compileParsedModules' bias the operator-export
  -- map the same way. (A user module can't be named @prelude@, so the
  -- prelude is never dropped.)
  --
  -- This deduplicates across the two /sources/ of modules. Two user
  -- modules that declare the same name still collide, which is a genuine
  -- input error rather than something to resolve silently.
  --
  -- A module that imports the very library it replaces is rejected
  -- first: after the dedup that import names the module itself, so it
  -- could only ever bring in nothing.
  case selfNamedLibraryImports parsed of
    [] -> pure ()
    errs -> Left (CollectErrors errs)
  let userNames = Set.fromList [m.name | m <- parsed]
      visibleLibraries = [m | m <- libraryMods, not (Set.member m.name userNames)]
      -- Auto-import prelude into every user module and into every library
      -- module (except prelude itself), then rewrite all LibraryImports to
      -- ModuleImports for the renamer.
      allMods =
        rewriteImports (addLibraryPrelude visibleLibraries ++ map addPreludeImport parsed)
      exportEnv = buildExportEnv allMods
      exportMap =
        Map.fromList
          [ (k, toResolution k.localName ms)
          | (k, ms) <- toListExport exportEnv
          ]
      exportedSet =
        Set.fromList
          [ Types.QualifiedIdentifier m k.localName k.arity
          | (k, ms) <- toListExport exportEnv,
            m <- ms
          ]
      renameInputs =
        RenameInputs
          { operatorExports = opExports,
            trailingLoc = sources.trailingLocs
          }
  renamed <- first RenameErrors (renameProgram renameInputs allMods)
  resolved <- first ResolveErrors (resolveProgram renamed.result)
  desugared <- first DesugarErrors (desugarProgram resolved)
  desugaredLifted <- first DesugarErrors (liftAllLambdas desugared)
  -- After lambda lifting, so a lambda inside a disjunct is already a
  -- closure over the enclosing scope by the time the branch moves out.
  -- 'desugaredProgram' below keeps the /pre/-lowering AST, because the
  -- type checker has to see each branch in the rule it was written in.
  let desugared' = lowerDisjunctions desugaredLifted
  desugaredInlined <- first DesugarErrors (inlineFunctions desugared')
  let symTab = extractSymbolTable desugaredInlined
      warnings = [RenameWarnings renamed.warnings | not (null renamed.warnings)]
  prog <- first CompileErrors (compile desugaredInlined symTab)
  -- Assert the procedure-name closure invariant: every call the
  -- generated program carries must name one of its own procedures (see
  -- "YCHR.Internal.VM.Closure", and "Closed procedure-name set" in
  -- @dev-docs/INVARIANTS.md@). A miss cannot come from user input;
  -- it is a compiler bug, and this is where it is caught instead of on
  -- the interpreter path that happens to reach the call first.
  case closureFailure "compileModules" (danglingTargets prog) of
    Just msg -> error msg
    Nothing -> pure ()
  -- The query parser uses the union of every loaded module's exported
  -- operators, so a query at the REPL can use any operator any module
  -- exports.
  queryTable <- case mergeOps builtinOps (concat (Map.elems opExports)) of
    Left conflict -> Left (OperatorConflict (noAnnP conflict))
    Right t -> Right t
  let lambdaCount =
        length
          [ ()
          | f <- desugaredInlined.functions,
            isLambdaName (Types.qualifiedToName f.name)
          ]
  pure
    ( CompiledProgram
        { program = prog,
          slotProgram = lowerProgram prog,
          indexPositions = indexablePositions prog,
          exportMap = exportMap,
          exportedSet = exportedSet,
          symbolTable = symTab,
          allModules = allMods,
          opTable = queryTable,
          allFunctions = desugaredInlined.functions,
          nextLambdaIndex = lambdaCount,
          queryFunctionVisibility = buildQueryFunctionVisibility allMods,
          queryRenameEnv = buildQueryRenameEnv allMods,
          desugaredProgram = desugared,
          exhaustivenessWarnings = checkExhaustiveness resolved,
          splices = sources.splices
        },
      warnings
    )
  where
    toResolution n [m] = UniqueExport (Types.QualifiedName m n)
    toResolution _ ms = AmbiguousExport ms

-- | Each module name must come from one input only. Two user modules
-- with the same name are an error, not merged: later phases key things
-- by qualified name, so they'd silently mix. The same path given twice
-- counts too.
--
-- The error points at the second module's file and lists all files
-- with that name. Header-less modules have 'dummyLoc', so their path
-- comes from @inputPaths@.
--
-- 'compileModules' also runs it before expanding declaration macros,
-- since expansion keys modules by name.
checkDuplicateModules :: [FilePath] -> [Module] -> Either Error ()
checkDuplicateModules inputPaths parsed = do
  let modulesByName =
        Map.fromListWith
          (flip (++))
          [ (m.name, [(i, m)])
          | (i, m) <- zip [0 :: Int ..] parsed
          ]
      fileOf i m = case drop i inputPaths of
        (p : _) -> Just p
        []
          | m.nameLoc /= dummyLoc -> Just m.nameLoc.file
          | otherwise -> Nothing
      duplicateModuleDiags =
        [ Diagnostic
            Nothing
            ( AnnP
                ( DuplicateModuleName
                    n
                    [p | (i, m) <- ms, Just p <- [fileOf i m]]
                )
                (maybe second.nameLoc (\p -> SourceLoc p 1 1) (fileOf secondIdx second))
                (Atom n)
            )
            []
        | (n, ms@((_, _) : (secondIdx, second) : _)) <- Map.toList modulesByName
        ]
  case duplicateModuleDiags of
    [] -> pure ()
    _ -> Left (CollectErrors duplicateModuleDiags)

-- | 'checkReservedModuleNames' over user modules, as a 'ResolveErrors'.
checkReservedModules :: [Module] -> Either Error ()
checkReservedModules mods = case checkReservedModuleNames mods of
  [] -> pure ()
  errs -> Left (ResolveErrors errs)

-- | 'unknownModuleImports' over user modules, as a 'CollectErrors'. The
-- importable set is every name in @mods@ plus @prelude@; @stdlib@ names
-- the bundled libraries, for the hint only.
checkModuleImports :: Map Text Module -> [Module] -> Either Error ()
checkModuleImports stdlib mods = case unknownModuleImports scope mods of
  [] -> pure ()
  errs -> Left (CollectErrors errs)
  where
    scope =
      ModuleImportScope
        { importable = Set.insert "prelude" (Set.fromList (map (.name) mods)),
          bundledLibraries = Map.keysSet stdlib
        }

-- | Prepend a synthetic @use_module(library(prelude))@ to a user module so
-- the renamer treats prelude exports as visible.
--
-- Deliberately blind to any prelude import the module already writes: the
-- prelude is imported in full, always. A module that writes its own
-- unrestricted @use_module(library(prelude))@ just ends up with a second,
-- equivalent import entry; one that writes a /narrowed/ prelude import is
-- rejected by 'YCHR.Internal.Rename.validateImportLists' (YCHR-20019)
-- rather than silently getting the full prelude anyway.
addPreludeImport :: Module -> Module
addPreludeImport m =
  m {imports = noAnnP (LibraryImport "prelude" Nothing) : m.imports}

-- | 'compileModules', reading each module's source from disk.
--
-- The 'StdLib' and the 'Bool' have the same meaning as in
-- 'compileModules'. All files are compiled together as one program.
--
-- An unreadable file is a 'Left' 'FileReadError' (first failing
-- path). Files are read with 'readUtf8File'.
compileFiles ::
  StdLib ->
  Bool ->
  [FilePath] ->
  IO (Either Error (CompiledProgram, [Warning]))
compileFiles stdlib includeStdlib paths = do
  result <- traverse readSource paths
  pure (sequence result >>= compileModules stdlib includeStdlib)
  where
    readSource fp = first (FileReadError fp) . fmap (fp,) <$> readUtf8File fp

-- | Check if a name is a lambda (generated by lambda lifting).
isLambdaName :: Types.Name -> Bool
isLambdaName (Types.Qualified _ n) = T.isPrefixOf "__lambda_" n
isLambdaName (Types.Unqualified n) = T.isPrefixOf "__lambda_" n
