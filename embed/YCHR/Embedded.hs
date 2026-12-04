{-# LANGUAGE TemplateHaskell #-}

-- | The resources the @ychr@ library takes as explicit inputs.
--
-- The library embeds nothing (@dev-docs\/MICROHS_GAPS.md@, gap 5): the
-- standard library and the compiled type-checker are arguments of every
-- entry point that needs them. Components that want a self-contained
-- binary get them here, from a Template Haskell splice of
-- @libraries\/*.chr@ and @typechecker\/*.chr@.
--
-- This module lives in the shared @embed\/@ source directory, so the
-- @ychr@ executable, the test suite, the benchmark and the @stlc@
-- example each compile it into their own component. The cost is one
-- extra compile of the two generator modules per component.
--
-- The MicroHs build cannot splice, so it compiles
-- @src\/mhs\/YCHR\/Embedded.hs@ instead: the same 'loadResources' entry
-- point, backed by the literal-data modules @make resources@ writes under
-- @generated\/@. The @ychr@ executable imports only 'loadResources', so
-- it has one code path on both compilers. 'stdlib' and
-- 'typeCheckerProgram' below are the values embedded at compile time.
--
-- An embedder outside this repository does the same: splice (or read)
-- its own source lists and pass them to @parseStdLib@ /
-- @compileTypeCheckerModules@. See
-- @docs\/how-to\/embed-a-chr-module.md@.
module YCHR.Embedded
  ( stdlib,
    typeCheckerProgram,
    loadResources,
  )
where

import Data.Text (Text)
import YCHR.Embedded.StdLib qualified as StdLib
import YCHR.Embedded.TypeCheck qualified as TypeCheck
import YCHR.Internal.Resources (Resources (Resources))
import YCHR.Internal.Runtime.Session (SessionInput)
import YCHR.Internal.StdLib (StdLib, parseStdLib)
import YCHR.Internal.TypeCheck.Compiled (compileTypeCheckerModules)

-- | The bundled standard library, parsed once on first demand.
stdlib :: StdLib
stdlib = case parseStdLib $(StdLib.embeddedStdLibSources) of
  Right m -> m
  Left err -> error ("Failed to parse embedded standard library: " ++ show err)

-- | The compiled type-checker, built once on first demand. A component
-- that never type-checks (the @stlc@ example) never pays for it. A
-- failure is an 'error', as in the MicroHs provider.
typeCheckerProgram :: SessionInput
typeCheckerProgram =
  case compileTypeCheckerModules stdlib $(TypeCheck.embeddedTypeCheckerSources) of
    Right si -> si
    Left err -> error ("Failed to compile embedded typechecker: " ++ show err)

-- | Both resources as an IO action, so the @ychr@ executable shares
-- one code path with the MicroHs build. Nothing is read at run time:
-- the values above are in the binary, and this always returns 'Right'.
loadResources :: IO (Either Text Resources)
loadResources = pure (Right (Resources stdlib typeCheckerProgram))
