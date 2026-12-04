{-# LANGUAGE TemplateHaskell #-}

-- | Compile-time embedding of the standard library sources.
--
-- GHC reads the @libraries\/*.chr@ files at build time and splices
-- them into @YCHR.Embedded@ as a list of @(path, source)@ pairs. The
-- binary is self-contained: no runtime directory lookup, no
-- @YCHR_LIB_DIR@ env var, no cwd-relative path.
--
-- This module lives in the shared @embed\/@ source directory. It is
-- compiled into the components that want a self-contained binary (the
-- @ychr@ executable, the test suite, the benchmark and the @stlc@
-- example), not into the @ychr@ library, which takes the parsed library
-- as a @YCHR.Internal.StdLib.StdLib@ input. See
-- @dev-docs\/MICROHS_GAPS.md@, gap 5.
--
-- The library set is listed in 'librarySources', not discovered by
-- listing the directory. Cabal decides whether to recompile a component
-- from the files it tracks, and it gets that set by expanding
-- @extra-source-files: libraries\/*.chr@ in @ychr.cabal@ at configure
-- time. Editing a library the expansion names makes Cabal invoke GHC,
-- and 'addDependentFile' makes GHC rerun this splice. A library added
-- after the expansion is in neither set, so nothing reruns and the
-- binary keeps the old standard library. Listing the files here turns
-- an addition into a source change to this module, which Cabal sees.
--
-- 'checkSourcesMatch' is only a secondary check: it runs when the
-- splice is recompiled anyway. It reports any disagreement between the
-- directory and 'librarySources', so the splice does not fail on a
-- missing file or silently omit a new one.
-- @test\/YCHR\/ResourcesTest.hs@ catches a stale embed at test time.
--
-- 'addDependentFile' registers each listed file with GHC's recompilation
-- tracking. Cabal compares file /contents/, not modification times, so
-- @touch@ing this module does nothing. During development, edit this
-- module (or @YCHR.Embedded@, which holds the splice), or run
-- @cabal clean@.
module YCHR.Embedded.StdLib (embeddedStdLibSources) where

import Data.List (sort, (\\))
import Data.Text (Text)
import Language.Haskell.TH (Exp, Q, reportError)
import Language.Haskell.TH.Syntax (addDependentFile, lift, runIO)
import System.Directory (listDirectory)
import System.FilePath (takeExtension, (</>))
import YCHR.Embedded.ReadSource (readSourceTH)

-- | Every bundled library, sorted by filename. Edit this list when
-- adding or removing a @libraries\/*.chr@ file: the splice reads it,
-- and the edit makes Cabal rebuild the components that embed it.
librarySources :: [FilePath]
librarySources =
  [ "aggregates.chr",
    "chr.chr",
    "files.chr",
    "lists.chr",
    "maybe.chr",
    "meta.chr",
    "pairs.chr",
    "prelude.chr",
    "search.chr",
    "state.chr",
    "strings.chr"
  ]

-- | Splice yielding @[(FilePath, Text)]@: every library named by
-- 'librarySources', paired with its contents (read with
-- 'readUtf8File').
embeddedStdLibSources :: Q Exp
embeddedStdLibSources = do
  -- Resolved relative to the package root (GHC runs splices with the
  -- cabal package directory as cwd).
  let dir = "libraries"
  checkSourcesMatch dir
  pairs <- mapM (readOne dir) librarySources
  lift (pairs :: [(FilePath, Text)])
  where
    readOne dir f = do
      let path = dir </> f
      addDependentFile path
      contents <- readSourceTH path
      pure (path, contents)

-- | Check that the directory and 'librarySources' name the same files.
-- Called before the splice reads anything, so a mismatch is reported
-- here and not as the raw IO error of a missing file.
checkSourcesMatch :: FilePath -> Q ()
checkSourcesMatch dir = do
  entries <-
    runIO (sort . filter ((== ".chr") . takeExtension) <$> listDirectory dir)
  let strays = entries \\ librarySources
      missing = librarySources \\ entries
  if null strays && null missing
    then pure ()
    else
      reportError $
        dir
          ++ " and librarySources disagree:"
          ++ concatMap (line "on disk, not listed") strays
          ++ concatMap (line "listed, not on disk") missing
  where
    line what f = "\n  " ++ what ++ ": " ++ dir </> f
