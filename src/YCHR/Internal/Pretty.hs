{-# LANGUAGE OverloadedStrings #-}

-- | Pretty-printing utilities for CHR terms and binding maps.
module YCHR.Internal.Pretty
  ( -- * Runtime values
    prettyTerm,
    prettyBindings,
    prettyQueryResult,
    prettyStore,
    showStoreLimit,
    isHiddenBindingName,

    -- * Source text
    prettyTermSrc,
    prettyConstraintSrc,
    prettyHeadSrc,
    prettyRuleSrc,
    prettyPExprSrc,
    renderAtom,
    termToPExpr,

    -- * Declarations (REPL @:info@)
    DeclKind (..),
    declKindKeyword,
    prettyQualifiedName,
    prettyConstraintDecl,
    prettyFunctionDecl,
    prettyTypeDecl,
    prettyTypeExpr,
  )
where

import Data.Char (isUpper)
import Data.List (intercalate)
import Data.List.NonEmpty qualified as NE
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import YCHR.Internal.Desugared qualified as D
import YCHR.Internal.Loc (Ann (..), noAnn)
import YCHR.Internal.PExpr qualified as PE
import YCHR.Internal.Parsed qualified as P
import YCHR.Internal.Parser (builtinOps)
import YCHR.Internal.Types
  ( BoundSig (..),
    ConFields (..),
    Constraint (..),
    DataConstructor (..),
    FunSignature (..),
    Name (..),
    QualifiedName (..),
    Term (..),
    TypeDefinition (..),
    TypeExpr (..),
    TypeKind (..),
    typeRefAtomParts,
    unqualifiedText,
  )
-- Hidden so '.head' resolves under MicroHs (dev-docs/MICROHS_GAPS.md, gap 1).
import Prelude hiding (head)

-- ---------------------------------------------------------------------------
-- Operator table for source pretty-printing
-- ---------------------------------------------------------------------------

-- | Operator table for source pretty-printing: 'builtinOps' plus the
-- prelude's arithmetic and comparison operators.
prettyOps :: PE.OpTable
prettyOps = case PE.mergeOps builtinOps stdArithOps of
  Right t -> t
  Left _ -> builtinOps
  where
    stdArithOps =
      [ PE.OpDecl 200 PE.Fy "-",
        PE.OpDecl 500 PE.Yfx "+",
        PE.OpDecl 500 PE.Yfx "-",
        PE.OpDecl 400 PE.Yfx "*",
        PE.OpDecl 400 PE.Yfx "div",
        PE.OpDecl 400 PE.Yfx "mod",
        PE.OpDecl 400 PE.Yfx "rem",
        PE.OpDecl 700 PE.Xfx "<",
        PE.OpDecl 700 PE.Xfx ">",
        PE.OpDecl 700 PE.Xfx ">=",
        PE.OpDecl 700 PE.Xfx "=<",
        PE.OpDecl 700 PE.Xfx "==",
        PE.OpDecl 700 PE.Xfx "\\=="
      ]

-- ---------------------------------------------------------------------------
-- AST → PExpr conversion
-- ---------------------------------------------------------------------------

-- | A type-name atom ('typeRefName') as the @type(name/arity)@ that
-- made it. 'Nothing' for any other atom. Source text can't spell such
-- an atom, so this only fires on values.
typeRefPExpr :: Text -> Maybe PE.PExpr
typeRefPExpr f = do
  (name, arity) <- typeRefAtomParts f
  pure
    ( PE.Compound
        "type"
        [ noAnn
            ( PE.Compound
                "/"
                [noAnn (mangledToPExpr name), noAnn (PE.Int (toInteger arity))]
            )
        ]
    )
  where
    mangledToPExpr t = case T.breakOn "__" t of
      (m, rest)
        | not (T.null m),
          Just b <- T.stripPrefix "__" rest ->
            PE.Compound ":" [noAnn (PE.Atom m), noAnn (PE.Atom b)]
      _ -> PE.Atom t

-- | Convert a 'Term' to a 'PE.PExpr'.
-- This is the inverse of 'convertTerm' in "YCHR.Internal.Parser".
termToPExpr :: Term -> PE.PExpr
termToPExpr (VarTerm v) = PE.Var v
termToPExpr (IntTerm n) = PE.Int n
termToPExpr (FloatTerm n) = PE.Float n
termToPExpr (TextTerm s) = PE.Str s
termToPExpr Wildcard = PE.Wildcard
termToPExpr (CompoundTerm (Unqualified f) [])
  | Just p <- typeRefPExpr f = p
  | otherwise = PE.Atom f
termToPExpr (CompoundTerm (Qualified m f) []) =
  PE.Compound ":" [noAnn (PE.Atom m), noAnn (PE.Atom f)]
termToPExpr (CompoundTerm (Qualified m f) args) =
  PE.Compound
    ":"
    [ noAnn (PE.Atom m),
      noAnn (PE.Compound f (map (noAnn . termToPExpr) args))
    ]
termToPExpr (CompoundTerm (Unqualified f) args) =
  PE.Compound f (map (noAnn . termToPExpr) args)

-- | Convert a 'Constraint' to a 'PE.PExpr'.
-- This is the inverse of 'convertConstraint' in "YCHR.Internal.Parser".
constraintToPExpr :: Constraint -> PE.PExpr
constraintToPExpr (Constraint (Unqualified name) args) =
  PE.Compound name (map (noAnn . termToPExpr) args)
constraintToPExpr (Constraint (Qualified m name) args) =
  PE.Compound
    ":"
    [ noAnn (PE.Atom m),
      noAnn (PE.Compound name (map (noAnn . termToPExpr) args))
    ]

-- | Convert a parsed 'P.Head' to a 'PE.PExpr'.
--
-- This printer is for diagnostics on parsed heads. Aggregates are not
-- rendered: after the renamer an aggregate is its expansion, not what
-- the user wrote.
headToPExpr :: P.Head -> PE.PExpr
headToPExpr (P.Simplification cs _) = commaSepPExpr (map constraintToPExpr cs)
headToPExpr (P.Propagation cs _) = commaSepPExpr (map constraintToPExpr cs)
headToPExpr (P.Simpagation ks rs _) =
  PE.Compound
    "\\"
    [ noAnn (commaSepPExpr (map constraintToPExpr ks)),
      noAnn (commaSepPExpr (map constraintToPExpr rs))
    ]

-- | Convert a parsed 'P.Rule' to a 'PE.PExpr'.
ruleToPExpr :: P.Rule -> PE.PExpr
ruleToPExpr r =
  let headPE = headToPExpr r.head.node
      arrow = case r.head.node of
        P.Propagation {} -> "==>"
        _ -> "<=>"
      bodyPE = commaSepPExpr (map termToPExpr r.body.node)
      guardAndBody = case r.guard.node of
        [] -> bodyPE
        gs -> PE.Compound "|" [noAnn (commaSepPExpr (map termToPExpr gs)), noAnn bodyPE]
      arrowExpr = PE.Compound arrow [noAnn headPE, noAnn guardAndBody]
   in case r.name of
        Nothing -> arrowExpr
        Just ann -> PE.Compound "@" [noAnn (PE.Atom ann.node), noAnn arrowExpr]

-- | Right-fold a list of 'PE.PExpr' into a comma-operator chain.
commaSepPExpr :: [PE.PExpr] -> PE.PExpr
commaSepPExpr [] = PE.Atom "true"
commaSepPExpr [x] = x
commaSepPExpr (x : xs) = PE.Compound "," [noAnn x, noAnn (commaSepPExpr xs)]

-- ---------------------------------------------------------------------------
-- Surface pretty-printers (via PExpr)
-- ---------------------------------------------------------------------------

-- | Render a 'Term' as valid surface-language source text.
-- Unlike 'prettyTerm', it keeps variable names instead of printing @_@.
prettyTermSrc :: Term -> String
prettyTermSrc = PE.prettyPExpr prettyOps . termToPExpr

-- | Render a 'Constraint' as valid surface-language source text.
prettyConstraintSrc :: Constraint -> String
prettyConstraintSrc = PE.prettyPExpr prettyOps . constraintToPExpr

-- | Render a parsed 'P.Head' as valid surface-language source text.
prettyHeadSrc :: P.Head -> String
prettyHeadSrc = PE.prettyPExpr prettyOps . headToPExpr

-- | Render a parsed 'P.Rule' as valid surface-language source text.
prettyRuleSrc :: P.Rule -> String
prettyRuleSrc r = PE.prettyPExpr prettyOps (ruleToPExpr r) ++ "."

-- | Render an atom, quoting with @\'...\'@ if necessary.
renderAtom :: Text -> String
renderAtom = PE.renderAtom prettyOps.wordOpSet

-- ---------------------------------------------------------------------------
-- Runtime pretty-printer (via PExpr)
-- ---------------------------------------------------------------------------

-- | Render a 'Term' as a Prolog-compatible string.
-- 'Wildcard' is shown as @_@. 'VarTerm' is shown by its name (it
-- appears here only when 'YCHR.Internal.Meta.valueToTerm' gave an
-- unbound variable an alias).
-- Operators use their declared fixity and precedence.
prettyTerm :: Term -> String
prettyTerm = PE.prettyPExpr prettyOps . runtimeToPExpr

-- | Convert a runtime 'Term' to a 'PE.PExpr' for pretty-printing.
-- Like 'termToPExpr' but renders 'Wildcard' as @_@ (the form
-- 'YCHR.Internal.Meta.valueToTerm' uses for unaliased free variables) and
-- unwraps closure terms to show their source form.
runtimeToPExpr :: Term -> PE.PExpr
runtimeToPExpr (VarTerm v) = PE.Var v
runtimeToPExpr Wildcard = PE.Wildcard
runtimeToPExpr (CompoundTerm (Unqualified "__closure") (_ : sourceForm : _)) =
  unquoteToPExpr sourceForm
-- Canonicalized cons/nil: render as the surface list syntax.
-- 'YCHR.Internal.Meta.valueToTerm' has the same case. It is needed
-- here too for Term values not built by 'valueToTerm' (e.g.
-- round-trips of already-rendered runtime values).
runtimeToPExpr (CompoundTerm (Unqualified "prelude__[]") []) = PE.Atom "[]"
runtimeToPExpr (CompoundTerm (Qualified "prelude" "[]") []) = PE.Atom "[]"
runtimeToPExpr (CompoundTerm (Unqualified "prelude__.") args) =
  PE.Compound "." (map (noAnn . runtimeToPExpr) args)
-- A type name prints as the @type(name/arity)@ that made it, the way a
-- closure prints as its source form.
runtimeToPExpr (CompoundTerm (Unqualified f) [])
  | Just p <- typeRefPExpr f = p
runtimeToPExpr (CompoundTerm (Unqualified f) []) = PE.Atom f
runtimeToPExpr (CompoundTerm (Qualified m f) []) =
  PE.Compound ":" [noAnn (PE.Atom m), noAnn (PE.Atom f)]
runtimeToPExpr (CompoundTerm (Qualified m f) args) =
  PE.Compound
    ":"
    [ noAnn (PE.Atom m),
      noAnn (PE.Compound f (map (noAnn . runtimeToPExpr) args))
    ]
runtimeToPExpr (CompoundTerm (Unqualified f) args) =
  PE.Compound f (map (noAnn . runtimeToPExpr) args)
runtimeToPExpr (IntTerm n) = PE.Int n
runtimeToPExpr (FloatTerm n) = PE.Float n
runtimeToPExpr (TextTerm s) = PE.Str s

-- | Like 'runtimeToPExpr' but reverses the 'quoteTerm' transformation:
-- atoms that look like variable names (start with uppercase or @_@) are
-- rendered as variables. Used for closure source forms where 'quoteTerm'
-- has turned @VarTerm v@ into a 0-arity unqualified compound.
unquoteToPExpr :: Term -> PE.PExpr
unquoteToPExpr (CompoundTerm (Unqualified s) [])
  | Just (c, _) <- T.uncons s, isUpper c || c == '_' = PE.Var s
  | otherwise = PE.Atom s
unquoteToPExpr (CompoundTerm (Unqualified f) args) =
  PE.Compound f (map (noAnn . unquoteToPExpr) args)
unquoteToPExpr (CompoundTerm (Qualified m f) []) =
  PE.Compound ":" [noAnn (PE.Atom m), noAnn (PE.Atom f)]
unquoteToPExpr (CompoundTerm (Qualified m f) args) =
  PE.Compound
    ":"
    [ noAnn (PE.Atom m),
      noAnn (PE.Compound f (map (noAnn . unquoteToPExpr) args))
    ]
unquoteToPExpr t = runtimeToPExpr t

-- ---------------------------------------------------------------------------
-- User-facing output (binding map)
-- ---------------------------------------------------------------------------

-- | Binding names starting with @_@ are hidden when printed (Prolog
-- convention). The variable is still bound.
isHiddenBindingName :: Text -> Bool
isHiddenBindingName = T.isPrefixOf "_"

-- | Serialize a variable binding map to the golden file format.
--
-- Keys are sorted alphabetically, and @_@-prefixed names are omitted
-- (see 'isHiddenBindingName'). Each remaining line is @K = V@ followed
-- by a newline, as 'unlines' would produce. If nothing is visible,
-- returns @\"\"@.
prettyBindings :: Map Text Term -> String
prettyBindings m =
  unlines
    [ T.unpack k ++ " = " ++ prettyTerm v
    | (k, v) <- Map.toAscList m,
      not (isHiddenBindingName k)
    ]

-- | How many store lines @--show-store@ prints before it stops.
showStoreLimit :: Int
showStoreLimit = 50

-- | Render the store for @--show-store@: one constraint per line, at
-- most @limit@ lines, then @... and N more@ if some were left out.
prettyStore :: Int -> [Term] -> String
prettyStore limit ts =
  let (shown, rest) = splitAt limit ts
   in concatMap (\t -> prettyTerm t ++ "\n") shown
        ++ case length rest of
          0 -> ""
          n -> "... and " ++ show n ++ " more\n"

-- | Render a variable binding map as a Prolog-style query result.
--
-- Variables starting with @_@ are filtered out (see 'isHiddenBindingName').
-- If no user-visible bindings remain, returns an empty string.
-- Otherwise, comma-separated @K = V@ lines terminated with a dot.
prettyQueryResult :: Map Text Term -> String
prettyQueryResult m =
  let visible = [(k, v) | (k, v) <- Map.toAscList m, not (isHiddenBindingName k)]
   in case visible of
        [] -> ""
        _ -> formatBindings visible
  where
    formatBindings [] = ""
    formatBindings [(k, v)] = T.unpack k ++ " = " ++ prettyTerm v ++ ".\n"
    formatBindings ((k, v) : rest) =
      T.unpack k ++ " = " ++ prettyTerm v ++ ",\n" ++ formatBindings rest

-- | Render a 'PExpr' as valid surface-language source text.
prettyPExprSrc :: PE.PExpr -> String
prettyPExprSrc = PE.prettyPExpr prettyOps

-- ---------------------------------------------------------------------------
-- Declaration pretty-printers (used by the REPL @:info@ command)
-- ---------------------------------------------------------------------------

-- | The four flavors a 'FunctionDef' can have, recovered by the
-- @:info@ command from the original 'P.Declaration' kept in
-- 'CompiledProgram.allModules'.
data DeclKind
  = DKFunction
  | DKOpenFunction
  | DKClass
  | DKOpenClass
  deriving (Show, Eq)

-- | The directive keyword of a declaration kind.
declKindKeyword :: DeclKind -> String
declKindKeyword DKFunction = "function"
declKindKeyword DKOpenFunction = "open_function"
declKindKeyword DKClass = "class"
declKindKeyword DKOpenClass = "open_class"

-- | Convert a 'TypeExpr' to a 'PE.PExpr' for pretty-printing. The
-- module qualifier on 'Qualified' constructors is dropped on purpose:
-- a declaration body reads like source, where types are usually
-- written unqualified. The header line of @:info@ output still shows
-- the qualified name. The special case for
-- @TypeCon (Unqualified ".") args@ keeps the surface @[H|T]@ list-cons
-- syntax.
typeExprToPExpr :: TypeExpr -> PE.PExpr
typeExprToPExpr (TypeVar v) = PE.Var v
typeExprToPExpr (TypeCon (Unqualified ".") args) =
  PE.Compound "." (map (noAnn . typeExprToPExpr) args)
typeExprToPExpr (TypeCon name []) = PE.Atom (unqualifiedText name)
typeExprToPExpr (TypeCon name args) =
  PE.Compound (unqualifiedText name) (map (noAnn . typeExprToPExpr) args)

-- | Render a 'TypeExpr' as valid surface-language source text.
prettyTypeExpr :: TypeExpr -> String
prettyTypeExpr = PE.prettyPExpr prettyOps . typeExprToPExpr

-- | Render a 'QualifiedName' as @mod:name@, quoting each half where
-- needed (as in @prelude:'+'@).
prettyQualifiedName :: QualifiedName -> String
prettyQualifiedName (QualifiedName m n) = renderAtom m ++ ":" ++ renderAtom n

-- | Render a function signature @name(T1, ..., Tn) -> Tret@, given the
-- name already rendered to source text. Used for standalone
-- declarations and for the elements of a multi-sig @:- class@ list.
prettyFunSigNamed :: String -> [TypeExpr] -> TypeExpr -> String
prettyFunSigNamed renderedName argTys retTy =
  renderedName
    ++ "("
    ++ intercalate ", " (map prettyTypeExpr argTys)
    ++ ") -> "
    ++ prettyTypeExpr retTy

-- | Render a function signature @name(T1, ..., Tn) -> Tret@. The name
-- goes through 'renderAtom', so operator names like @'+'@ are quoted.
prettyFunSig :: Text -> [TypeExpr] -> TypeExpr -> String
prettyFunSig name = prettyFunSigNamed (renderAtom name)

-- | Render a bound's name, given the module it is declared in (@home@).
-- A bound from @home@ prints bare; any other prints qualified, e.g.
-- @prelude:'>='@.
prettyBoundName :: Text -> Name -> String
prettyBoundName home name = case name of
  Qualified m n | m /= home -> prettyQualifiedName (QualifiedName m n)
  _ -> renderAtom (unqualifiedText name)

-- | Render a bound signature, given the module it is declared in (see
-- 'prettyBoundName').
prettyBoundSig :: Text -> BoundSig -> String
prettyBoundSig home b =
  prettyFunSigNamed (prettyBoundName home b.name) b.argTypes b.returnType

-- | Render a list of bounds as the @requiring B1, B2, ..., Bn@ trailer,
-- with a leading space when non-empty (no trailing period). Empty
-- input renders as the empty string, so callers can always append it.
-- @home@ is the module the bounds are declared in (see
-- 'prettyBoundName').
--
-- With two or more bounds each one gets parens
-- (@requiring (B1), (B2)@): @,@ binds tighter than @->@, so bare
-- @B1, B2@ reparses as one bound. One bound needs no parens.
prettyRequiring :: Text -> [BoundSig] -> String
prettyRequiring _ [] = ""
prettyRequiring home [b] = " requiring " ++ prettyBoundSig home b
prettyRequiring home bs =
  " requiring " ++ intercalate ", " (map (parenthesized . prettyBoundSig home) bs)
  where
    parenthesized s = "(" ++ s ++ ")"

-- | Render a refinement type as the @refining T@ trailer (no leading
-- space, no trailing period). 'Nothing' renders as the empty string, so
-- callers can always append it.
prettyRefining :: Maybe TypeExpr -> String
prettyRefining Nothing = ""
prettyRefining (Just t) = " refining " ++ prettyTypeExpr t

-- | Render a @:- chr_constraint@ declaration. The body uses the base
-- name, not the qualified one, as in source. Untyped constraints use
-- the @name/arity@ form. Typed constraints use the @name(T1, ..., Tn)@
-- form, optionally followed by a @requiring@ clause.
prettyConstraintDecl :: QualifiedName -> Int -> Maybe [TypeExpr] -> [BoundSig] -> String
prettyConstraintDecl qn arity mArgTys bounds = case mArgTys of
  Nothing ->
    ":- chr_constraint " ++ renderAtom qn.baseName ++ "/" ++ show arity ++ "."
  Just argTys ->
    ":- chr_constraint "
      ++ renderAtom qn.baseName
      ++ "("
      ++ intercalate ", " (map prettyTypeExpr argTys)
      ++ ")"
      ++ prettyRequiring qn.moduleName bounds
      ++ "."

-- | Render a function-flavored declaration (@:- function@,
-- @:- open_function@, @:- class@, @:- open_class@). Single-signature
-- forms stay on one line. Multi-signature forms use the indented
-- per-line layout of @libraries\/prelude.chr@. A @requiring@ clause is
-- only emitted for function-flavored kinds: the parser rejects it on
-- classes, so a non-empty bound list there is dropped. A @refining@
-- clause is only valid on a closed single-signature @:- function@, so
-- it is only emitted there.
prettyFunctionDecl :: D.Function -> DeclKind -> String
prettyFunctionDecl f kind =
  let qn = f.name
      arity = f.arity
      sigs = f.signatures
      keyword = declKindKeyword kind
      isFunction = kind == DKFunction || kind == DKOpenFunction
      reqStr = if isFunction then prettyRequiring qn.moduleName f.requiring else ""
      refStr = if kind == DKFunction then prettyRefining f.refining else ""
   in case sigs of
        [] ->
          -- A function declaration with no signature falls back to the
          -- @name/arity@ form. The resolver does not produce this shape,
          -- but handling it keeps the printer total.
          ":- " ++ keyword ++ " " ++ renderAtom qn.baseName ++ "/" ++ show arity ++ "."
        [sig] ->
          ":- "
            ++ keyword
            ++ " "
            ++ prettyFunSig qn.baseName sig.argTypes sig.returnType
            ++ reqStr
            ++ refStr
            ++ "."
        _ ->
          let oneSig sig =
                "    (" ++ prettyFunSig qn.baseName sig.argTypes sig.returnType ++ ")"
           in ":- "
                ++ keyword
                ++ "\n"
                ++ intercalate ",\n" (map oneSig sigs)
                ++ reqStr
                ++ "."

-- | Render a @:- chr_type@ declaration: the type head (with its type
-- variables) followed by @--->@ and the data constructors separated by
-- @;@. The type's base name is unqualified, as in source. Constructors
-- are rendered through 'PE.PExpr', so the empty-list atom and the
-- cons-cell constructor print as @[]@ \/ @[H|T]@ and not as quoted
-- @'[]'@ \/ @'.'(H, T)@.
prettyTypeDecl :: TypeDefinition -> String
prettyTypeDecl td =
  let tname = renderAtom (unqualifiedText td.name)
      head_ = case td.typeVars of
        [] -> tname
        vs -> tname ++ "(" ++ intercalate ", " (map T.unpack vs) ++ ")"
   in case td.kind of
        Opaque -> ":- opaque_type " ++ head_ ++ "."
        Algebraic cs ->
          ":- chr_type "
            ++ head_
            ++ " ---> "
            ++ intercalate " ; " (map ctorToString cs)
            ++ "."

ctorToString :: DataConstructor -> String
ctorToString c =
  let baseName = unqualifiedText c.conName
      field (l, t) = PE.Compound "::" [noAnn (PE.Atom l), noAnn (typeExprToPExpr t)]
      pexpr = case c.conFields of
        Positional [] -> PE.Atom baseName
        Positional args -> PE.Compound baseName (map (noAnn . typeExprToPExpr) args)
        Labelled fs -> PE.Compound baseName (map (noAnn . field) (NE.toList fs))
   in PE.prettyPExpr prettyOps pexpr
