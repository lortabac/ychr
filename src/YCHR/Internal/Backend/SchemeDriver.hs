{-# LANGUAGE OverloadedStrings #-}

-- | Generate a Scheme driver script that executes a single CHR query
-- against a compiled Scheme library.
--
-- The generated script imports the compiled library, creates logical
-- variables for query variables, calls the appropriate @tell_*@
-- procedure, and prints the variable bindings in the same format as
-- 'YCHR.Internal.Pretty.prettyBindings'.
module YCHR.Internal.Backend.SchemeDriver
  ( generateDriver,
  )
where

import Data.List (nub)
import Data.List.NonEmpty qualified as NE
import Data.Text (Text)
import Data.Text qualified as T
import YCHR.Internal.Backend.Scheme
  ( HostCallTarget (..),
    compileAtom,
    compileSymbol,
    hostCallTarget,
    makeTermSExpr,
    qualifiedAliasIdentifier,
    resultNeverVar,
  )
import YCHR.Internal.Compile (funcProcName)
import YCHR.Internal.Compile.Names (typeRuntimeName, vmName)
import YCHR.Internal.Compile.Pipeline (Error (..))
import YCHR.Internal.Resolved qualified as R
import YCHR.Internal.SExpr (SExpr (..), printSExpr)
import YCHR.Internal.Types (HeadArg (..), QualifiedName, Term (..), flattenName)
import YCHR.Internal.Types qualified as Types
import YCHR.Internal.VM.Types (Name (..))

-- | Generate a complete Scheme driver script.
--
-- The script imports the generated library, creates fresh logical
-- variables for each variable mentioned in the goal arguments, calls
-- the tell procedure, and prints each variable binding sorted
-- alphabetically. Argument expressions are evaluated like any other
-- tell-side expression: 'CallExpr' triggers a function call,
-- 'HostExpr' a host call, 'CtorExpr' builds a compound term, and so
-- on.
--
-- Fails with 'LambdasInSchemeDriver' when a goal argument contains an
-- anonymous lambda: the driver imports a library that was generated
-- without knowledge of this goal, so the lifted procedure the lambda
-- would compile to does not exist there and the library's callables
-- table has no entry that could reach it. See 'exprToScheme'.
--
-- The first argument is extra R6RS import specs (@--import@), added
-- after the generated library, so a @host:@ call in the goal can reach
-- them too.
generateDriver :: [Text] -> Text -> QualifiedName -> [R.Expr] -> Either Error Text
generateDriver _imports _moduleName _qn args
  | (lam : _) <- concatMap exprLambdas args =
      Left (LambdasInSchemeDriver (R.exprToTerm lam))
generateDriver imports moduleName qn args =
  Right $
    let arity = length args
        -- Use the exported friendly alias (e.g. @mod:name/2@) emitted by
        -- the Scheme backend, not the internal mangled @tell_*@: the
        -- mangled procedures are not exported by generated libraries.
        -- 'qualifiedAliasIdentifier' is total: it encodes any constraint
        -- name into a well-formed Scheme identifier.
        tellAlias = qualifiedAliasIdentifier (Types.qualifiedToName qn) arity
        varNames = nub (concatMap exprVars args)
        argExprs = map exprToScheme args
        tellCall = "(" <> tellAlias <> " %s " <> T.intercalate " " argExprs <> ")"
        -- Pass every var, hidden ones too: bindings->string hides
        -- `_`-prefixed names and needs all of them to build alias
        -- classes.
        bindingsCall = case varNames of
          [] -> []
          vs ->
            [ "(pretty-bindings (list "
                <> T.intercalate
                  " "
                  ["(cons (quote " <> v <> ") " <> v <> ")" | v <- vs]
                <> "))"
            ]
        body = map ("    " <>) (tellCall : bindingsCall)
        -- The generated library's program-info binding is a thunk named
        -- after the library's final segment; calling it creates a fresh
        -- session.
        openSession = "(let ((%s (" <> moduleName <> ")))"
     in T.unlines $
          [ "(import (rnrs) (ychr runtime) (ychr pretty)",
            "        (ychr generated "
              <> moduleName
              <> ")"
              <> T.concat [" " <> i | i <- imports]
              <> ")",
            ""
          ]
            ++ case varNames of
              [] ->
                [openSession]
                  ++ body
                  ++ [")"]
              _ ->
                [ openSession,
                  "  (let* ("
                    <> T.intercalate
                      "\n         "
                      [ "("
                          <> v
                          <> " (make-var %s))"
                      | v <- varNames
                      ]
                    <> ")"
                ]
                  ++ body
                  ++ ["))"]

-- | A host-call argument, dereferenced. The @deref@ is left out when
-- the argument can't be a variable: a literal, an atom, or a host call
-- whose result never is one. Mirrors @derefS@ in
-- "YCHR.Internal.Backend.Scheme".
derefArg :: R.Expr -> Text
derefArg a
  | neverVar a = exprToScheme a
  | otherwise = "(deref " <> exprToScheme a <> ")"
  where
    neverVar (R.IntExpr _) = True
    neverVar (R.FloatExpr _) = True
    neverVar (R.TextExpr _) = True
    neverVar (R.CtorExpr _ []) = True
    neverVar (R.HostExpr f _) = resultNeverVar (hostCallTarget f).procedure
    neverVar _ = False

-- | Convert an 'R.Expr' to a Scheme expression. Mirrors the dispatch
-- in 'YCHR.Internal.Compile.compileExpr' / 'YCHR.Internal.Backend.Scheme.compileValExpr':
-- 'CallExpr' becomes a function call, 'HostExpr' a call to the runtime
-- procedure 'YCHR.Internal.Backend.Scheme.hostCallTarget' resolves it
-- to, 'CtorExpr' a 'make-term', and so on. Variables are referenced by
-- their declared name in the surrounding @let*@ block.
exprToScheme :: R.Expr -> Text
exprToScheme (R.VarExpr v) = v
exprToScheme (R.IntExpr n) = T.pack (show n)
exprToScheme (R.FloatExpr n) = printSExpr (SFloat n)
exprToScheme (R.TextExpr s) = printSExpr (SString s)
-- An anonymous @_@ is a fresh logical variable, one per occurrence. The
-- driver binds the session to @%s@, so @make-var@ allocates it inline:
-- no name enters the surrounding @let*@ or @pretty-bindings@. Mirrors
-- 'YCHR.Internal.Compile.compileExpr'.
exprToScheme R.WildcardExpr = "(make-var %s)"
-- @quote(arg)@: the surface quoting form opts out of evaluation. The
-- inner term stays as a data tree; mirror 'compileTerm' here.
exprToScheme (R.CtorExpr (Types.Unqualified "quote") [arg]) =
  termToScheme (R.exprToTerm arg)
-- Native-bool fast path. The renamer canonicalizes source @true@ /
-- @false@ to @prelude:true@ / @prelude:false@, and
-- 'YCHR.Internal.Compile.compileExpr' turns those into @BoolLit@ so the
-- runtime sees a real boolean. Without the same case here a goal-side
-- @true@ reaches the runtime as the /atom/ @prelude__true@, which
-- silently fails every boolean test (@boolean(X)@ answers @false@, and
-- @not(X)@ raises).
exprToScheme (R.CtorExpr name [])
  | Just b <- Types.preludeBool name =
      schemeBool b
-- 0-arity ctors collapse to bare symbols at the runtime layer.
-- Qualified uses the @vmName@-mangled @m__n@ form; unqualified keeps
-- the raw name so unicode is preserved as data. This mirrors the split
-- in 'YCHR.Internal.Compile.compileExpr', so a goal-side unqualified
-- atom matches the head-side symbol byte-for-byte.
exprToScheme (R.CtorExpr (Types.Unqualified n) []) =
  printSExpr (compileSymbol n)
exprToScheme (R.CtorExpr name@(Types.Qualified _ _) []) =
  printSExpr (compileAtom (vmName name).unName)
exprToScheme (R.CtorExpr name args) =
  makeTerm (vmName name).unName (map exprToScheme args)
exprToScheme (R.CallExpr qn args) =
  let funcName = funcProcName (Types.qualifiedToName qn) (length args)
      argExprs = map exprToScheme args
   in "(" <> funcName.unName <> " %s " <> T.intercalate " " argExprs <> ")"
exprToScheme (R.HostExpr f args) =
  let target = hostCallTarget f
      argExprs = map derefArg args
      allArgs
        | target.takesSession = "%s" : argExprs
        | otherwise = argExprs
   in "(" <> target.procedure <> T.concat (map (" " <>) allArgs) <> ")"
exprToScheme (R.ApplyExpr f args) =
  -- Dynamic dispatch goes through the session's callables table, like
  -- the compiled library's own `apply-closure` instructions. The
  -- driver's session comes from the library, so the table is the
  -- library's.
  let fAndArgs = map exprToScheme (f : args)
   in "(%apply-closure %s " <> T.intercalate " " fAndArgs <> ")"
exprToScheme (R.TypeRefExpr name arity) =
  printSExpr (compileSymbol (typeRuntimeName name arity))
exprToScheme (R.FunRefExpr qn arity) =
  -- Mirrors 'compileExpr's encoding for first-class function refs:
  -- the identity is the *flattened* source name (`module:name`), which
  -- is what the callables table is keyed on. Encoding it with 'vmName'
  -- instead would mint `module__name`, an identity nothing matches.
  let flat = flattenName (Types.qualifiedToName qn)
   in makeTerm "/" [printSExpr (compileSymbol flat), T.pack (show arity)]
-- 'generateDriver' rejects a goal containing a lambda with
-- 'LambdasInSchemeDriver' before any of it reaches here, so this arm
-- is an internal invariant, not a user-facing gap. It is the same
-- shape as the two @LambdaExpr survived lambda lifting@ panics in
-- 'YCHR.Run' and 'YCHR.Internal.Compile', and closes with them when
-- 'R.Expr' grows a phase index.
exprToScheme (R.LambdaExpr _ _) =
  error "SchemeDriver.exprToScheme: goal lambda not rejected by generateDriver"

-- | Every anonymous lambda in an expression tree, outermost first.
-- Used by 'generateDriver' to reject a goal it cannot compile; the
-- first one found is what the diagnostic points at.
exprLambdas :: R.Expr -> [R.Expr]
exprLambdas e@(R.LambdaExpr _ body) = e : concatMap exprLambdas (NE.toList body)
exprLambdas (R.CtorExpr _ args) = concatMap exprLambdas args
exprLambdas (R.CallExpr _ args) = concatMap exprLambdas args
exprLambdas (R.ApplyExpr f args) = exprLambdas f ++ concatMap exprLambdas args
exprLambdas (R.HostExpr _ args) = concatMap exprLambdas args
exprLambdas _ = []

-- | A native Scheme boolean literal.
schemeBool :: Bool -> Text
schemeBool b = if b then "#t" else "#f"

-- | Convert a 'Term' to a Scheme expression. Used for the
-- @quote(...)@ quoting form, which keeps the inner tree opaque.
termToScheme :: Term -> Text
termToScheme (IntTerm n) = T.pack (show n)
termToScheme (FloatTerm n) = printSExpr (SFloat n)
-- Mirrors the native-bool fast path in
-- 'YCHR.Internal.Compile.compileTerm', which maps the canonicalized
-- @prelude:true@ \/ @prelude:false@ to a boolean literal even inside
-- the @quote\/1@ quoting form.
termToScheme (CompoundTerm name [])
  | Just b <- Types.preludeBool name =
      schemeBool b
termToScheme (CompoundTerm (Types.Unqualified s) []) = printSExpr (compileSymbol s)
termToScheme (CompoundTerm name@(Types.Qualified _ _) []) =
  printSExpr (compileAtom (vmName name).unName)
termToScheme (TextTerm s) = printSExpr (SString s)
termToScheme (VarTerm n) = n
-- See 'exprToScheme': a quoted @_@ is a fresh logical variable too.
termToScheme Wildcard = "(make-var %s)"
termToScheme (CompoundTerm (Types.Unqualified ".") [h, t]) =
  "(cons " <> termToScheme h <> " " <> termToScheme t <> ")"
termToScheme (CompoundTerm name@(Types.Qualified _ _) ts) =
  makeTerm (vmName name).unName (map termToScheme ts)
termToScheme (CompoundTerm (Types.Unqualified n) ts) =
  makeTerm n (map termToScheme ts)

-- | A compound with the given functor and already-compiled arguments:
-- a pair for a cons cell, a @make-term@ call otherwise
-- ('makeTermSExpr').
makeTerm :: Text -> [Text] -> Text
makeTerm functor args = printSExpr (makeTermSExpr functor (map SAtom args))

-- | Collect every variable name mentioned anywhere in an expression
-- tree, so each can be declared as a logical variable in the
-- surrounding @let*@ block. Lambda parameter names are excluded
-- (they are bound locally), though a goal containing a lambda never
-- gets this far (see 'generateDriver').
exprVars :: R.Expr -> [Text]
exprVars (R.VarExpr v) = [v]
exprVars (R.CtorExpr _ args) = concatMap exprVars args
exprVars (R.CallExpr _ args) = concatMap exprVars args
exprVars (R.ApplyExpr f args) = exprVars f ++ concatMap exprVars args
exprVars (R.HostExpr _ args) = concatMap exprVars args
exprVars (R.LambdaExpr params body) =
  filter
    (`notElem` [v | HeadVar v <- NE.toList params])
    (concatMap exprVars (NE.toList body))
exprVars _ = []
