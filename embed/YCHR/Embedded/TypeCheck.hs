{-# LANGUAGE TemplateHaskell #-}

-- | Compile-time embedding of the type-checker sources.
--
-- GHC reads the @typechecker\/*.chr@ modules at build time and splices
-- them into @YCHR.Embedded@. The binary is self-contained: no
-- @YCHR_LIB_DIR@ env var, no cwd-relative path.
--
-- This module lives in the shared @embed\/@ source directory. It is
-- compiled into the components that want a self-contained binary (the
-- @ychr@ executable, the test suite, the benchmark and the @stlc@
-- example), not into the @ychr@ library, which takes the compiled
-- checker as a @YCHR.Internal.Runtime.Session.SessionInput@ input. See
-- @dev-docs\/MICROHS_GAPS.md@, gap 5.
--
-- 'addDependentFile' registers each embedded file with GHC's
-- recompilation tracking, but the directory listing is not a
-- dependency. A @typechecker@ module added since the last splice changes
-- no file Cabal tracks, so nothing reruns and the module stays out of the
-- binary until a @cabal clean@. (@YCHR.Embedded.StdLib@ lists its
-- sources, so there an addition is a tracked change.) Cabal compares
-- file /contents/, not modification times, so @touch@ing this module
-- does nothing. During development, edit this module (or
-- @YCHR.Embedded@, which holds the splice).
module YCHR.Embedded.TypeCheck
  ( embeddedTypeCheckerSources,
  )
where

import Data.List (sort)
import Data.Text (Text)
import Language.Haskell.TH (Exp, Q)
import Language.Haskell.TH.Syntax (addDependentFile, lift, runIO)
import System.Directory (listDirectory)
import System.FilePath (takeExtension, (</>))
import YCHR.Embedded.ReadSource (readSourceTH)

-- | The directory holding the type-checker's modules, relative to the
-- package root (GHC runs splices with the cabal package directory as
-- cwd). A new module needs no registration here: every @.chr@ in the
-- directory is picked up.
typeCheckerDir :: FilePath
typeCheckerDir = "typechecker"

-- | Splice yielding @[(FilePath, Text)]@: every
-- @typechecker\/*.chr@ file paired with its contents (read with
-- 'readUtf8File'), in filename order so the compiled program does not
-- depend on directory listing order.
embeddedTypeCheckerSources :: Q Exp
embeddedTypeCheckerSources = do
  files <-
    runIO
      (sort . filter ((== ".chr") . takeExtension) <$> listDirectory typeCheckerDir)
  pairs <- mapM readOne files
  lift (pairs :: [(FilePath, Text)])
  where
    readOne f = do
      let path = typeCheckerDir </> f
      addDependentFile path
      contents <- readSourceTH path
      pure (path, contents)
