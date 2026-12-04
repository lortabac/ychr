-- | Collected AST: the module representation produced by the collect
-- phase ('YCHR.Internal.Collect.rewriteImports') and consumed by 'YCHR.Internal.Rename'
-- and 'YCHR.Internal.Resolve'.
--
-- It is 'YCHR.Internal.Parsed.Module' with a different imports field.
-- The parser's 'YCHR.Internal.Parsed.Import' distinguishes a
-- @use_module(M)@ ('ModuleImport') from a @use_module(library(L))@
-- ('LibraryImport'). Only the collect phase cares: it resolves the
-- library closure and then rewrites every library import to a plain
-- module import. So 'CollectedModule' carries a single
-- 'CollectedImport' with no library/module tag, and nothing downstream
-- of 'rewriteImports' can hold a stray 'LibraryImport'.
--
-- The field names are those of 'YCHR.Internal.Parsed.Module', so the
-- rename and resolve passes read fields with 'OverloadedRecordDot'
-- without caring which record they hold.
module YCHR.Internal.Collected
  ( CollectedModule (..),
    CollectedImport (..),
    collectedFromParsed,
    collectedImport,
  )
where

import Data.Text (Text)
import YCHR.Internal.Parsed
  ( Ann,
    AnnP (..),
    ConstraintUseDecl,
    Declaration,
    ExtendClassTypeDeclBody,
    FunctionEquation,
    Import (..),
    InlineDecl,
    MacroDef,
    Module (..),
    Rule,
    SourceLoc,
    TypeDefinition,
  )

-- | An import after collection: the source module name and an optional
-- import list.
data CollectedImport = CollectedImport
  { importModule :: Text,
    importItems :: Maybe [Declaration]
  }
  deriving (Show, Eq)

-- | A module after the collect phase. Same fields as
-- 'YCHR.Internal.Parsed.Module', except for the element type of
-- 'imports'.
data CollectedModule = CollectedModule
  { name :: Text,
    nameLoc :: SourceLoc,
    imports :: [AnnP CollectedImport],
    decls :: [Ann Declaration],
    extensionTypes :: [Ann ExtendClassTypeDeclBody],
    typeDecls :: [Ann TypeDefinition],
    rules :: [Rule],
    equations :: [AnnP FunctionEquation],
    extensions :: [AnnP FunctionEquation],
    classExtensions :: [AnnP FunctionEquation],
    inlines :: [Ann InlineDecl],
    constraintUses :: [Ann ConstraintUseDecl],
    macros :: [AnnP MacroDef],
    exports :: Maybe (AnnP [Declaration])
  }
  deriving (Show, Eq)

-- | Convert a parsed 'Module' to a 'CollectedModule', collapsing both
-- import kinds into 'CollectedImport'. This is the only place where the
-- library-vs-module distinction is erased. It is defined here and not
-- in 'YCHR.Internal.Collect' so that callers need not bring
-- 'CollectedModule''s field names into scope: the two records share
-- field names, so that would make the callers' own parsed-'Module'
-- record updates ambiguous.
collectedFromParsed :: Module -> CollectedModule
collectedFromParsed m =
  CollectedModule
    { name = m.name,
      nameLoc = m.nameLoc,
      imports = map (fmap collectedImport) m.imports,
      decls = m.decls,
      extensionTypes = m.extensionTypes,
      typeDecls = m.typeDecls,
      rules = m.rules,
      equations = m.equations,
      extensions = m.extensions,
      classExtensions = m.classExtensions,
      inlines = m.inlines,
      constraintUses = m.constraintUses,
      macros = m.macros,
      exports = m.exports
    }

-- | Drop the library-vs-module tag of an import.
collectedImport :: Import -> CollectedImport
collectedImport (ModuleImport n il) = CollectedImport n il
collectedImport (LibraryImport n il) = CollectedImport n il
