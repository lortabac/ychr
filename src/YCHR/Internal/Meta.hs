{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Meta-level host calls, and the bridge between runtime values and
-- terms.
--
-- The host calls here need modules the interpreter does not import,
-- such as the pretty-printer and the term parser
-- (@read_term_from_string@).
module YCHR.Internal.Meta
  ( -- * Host calls
    metaHostCallRegistry,

    -- * Values and terms
    valueToTerm,
    termToValue,
    residualStore,
    decodeName,
    decodeMangled,

    -- * Function references
    FunRefLookup (..),
    lookupFunRef,
    flatToName,
  )
where

import Control.Monad.IO.Class (liftIO)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Reader (ask)
import Control.Monad.Trans.State.Strict (StateT, evalStateT, gets, modify')
import Data.Char (chr)
import Data.Foldable (toList)
import Data.IntMap.Strict qualified as IntMap
import Data.IntSet qualified as IntSet
import Data.List (intercalate)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Numeric (readHex)
import YCHR.Internal.Parser (parseTermWith)
import YCHR.Internal.Pretty (prettyTerm)
import YCHR.Internal.Runtime.Error (instantiationErrorS, runtimeErrorS)
import YCHR.Internal.Runtime.Monad (CallableRegistry, Chr, SessionEnv (..))
import YCHR.Internal.Runtime.Registry
  ( HostCallFn (..),
    HostCallRegistry,
    argError,
    unit,
    valueList,
  )
import YCHR.Internal.Runtime.Store
  ( IndexProbe (..),
    StoredGroup (..),
    Suspension (..),
    candidateSuspensionsAmong,
    getAllStoredConstraints,
    getStoreSnapshot,
    indexedPositionsFor,
    isSuspAlive,
  )
import YCHR.Internal.Runtime.Types (Value (..), VarId)
import YCHR.Internal.Runtime.Var (deref, getVarId, groundKey, newVar, unifiable)
import YCHR.Internal.Types (ConstraintType (..), Term (..), flattenName)
import YCHR.Internal.Types qualified as Types
import YCHR.Internal.VM (CallableKey (..), Name (..), funRefFunctor)

-- | Convert a runtime 'Value' to a surface 'Term', dereferencing logical
-- variables. An unbound variable is rendered as 'VarTerm' carrying the
-- alias name from the supplied map (looked up by 'VarId'), or as
-- 'Wildcard' when the variable has no alias.
valueToTerm :: Map.Map VarId Text -> Value -> Chr Term
valueToTerm aliases v = do
  v' <- deref v
  case v' of
    VInt n -> pure (IntTerm n)
    VFloat n -> pure (FloatTerm n)
    VText s -> pure (TextTerm s)
    VBool True -> pure (CompoundTerm (Types.Unqualified "true") [])
    VBool False -> pure (CompoundTerm (Types.Unqualified "false") [])
    -- 'VAtom' is the runtime form of every 0-arity value (atoms and
    -- declared 0-arity ctors collapse to it; see 'Compile.compileTerm').
    -- Recover the surface name from the mangled functor produced by
    -- 'Compile.Names.vmName': @encodeText m <> "__" <> encodeText n@
    -- for qualified names, @encodeText n@ for unqualified.
    VAtom s -> pure (decodeName s [])
    VTerm "prelude__." ts ->
      CompoundTerm (Types.Unqualified ".") <$> traverse (valueToTerm aliases) ts
    VTerm f ts -> do
      ts' <- traverse (valueToTerm aliases) ts
      pure (decodeName f ts')
    VVar _ -> do
      mvid <- getVarId v'
      case mvid >>= (`Map.lookup` aliases) of
        Just name -> pure (VarTerm name)
        Nothing -> pure Wildcard

-- | Build a 'CompoundTerm' from a mangled functor text and already-decoded
-- argument terms. Splits @s@ into module/base parts (when present) using
-- 'decodeMangled' and turns each @%%u\<6 hex digits\>@ unicode escape
-- back into its source character.
decodeName :: Text -> [Term] -> Term
decodeName s args = case decodeMangled s of
  Just qn ->
    let m = decodeEscapes qn.moduleName
        n = decodeEscapes qn.baseName
     in CompoundTerm (Types.Qualified m n) args
  Nothing -> CompoundTerm (Types.Unqualified (decodeEscapes s)) args

-- | Inverse of 'Compile.Names.vmName'. Returns the module and base
-- parts when the input is a qualified mangled name, @Nothing@ when it
-- is unqualified. Both parts stay mangled.
--
-- The encoding @encodeText m \<\> "__" \<\> encodeText n@ is injective
-- because 'encodeText' never emits @__@ in its output (non-ASCII chars
-- use the @%%u\<6 hex\>@ marker instead) and the lexer rejects @__@
-- in source. So the only @__@ in the mangled form is the module/base
-- separator, and one 'T.breakOn' finds it.
--
-- A leading @__@ (e.g. compiler-internal @__lambda_3@) yields an empty
-- module prefix, which the caller treats as unqualified.
decodeMangled :: Text -> Maybe Types.QualifiedName
decodeMangled s = case T.breakOn "__" s of
  (_, rest) | T.null rest -> Nothing
  (m, _) | T.null m -> Nothing
  (m, rest) -> Just (Types.QualifiedName m (T.drop 2 rest))

-- | The local part of a mangled name: the @n@ of a qualified @m__n@,
-- and the whole thing when there is no module prefix. A type name's
-- prefix and arity ('Types.typeRefAtomParts') come off
-- first, so a type's base is its own name. Escapes are left
-- as they are, so the result stays in the same mangled alphabet as its
-- input and two base names compare equal exactly when their source
-- spellings do ('YCHR.Internal.Compile.Names.encodeText' is injective).
baseOfMangled :: Text -> Text
baseOfMangled s0 = maybe s (.baseName) (decodeMangled s)
  where
    s = maybe s0 fst (Types.typeRefAtomParts s0)

-- | Replace every @%%u\<6 hex digits\>@ escape in @s@ with the
-- corresponding character (inverse of 'Compile.Names.encodeText''s
-- non-ASCII case). 'encodeText' emits exactly six lowercase hex
-- digits per escape and never any closing delimiter; the decoder
-- mirrors that.
decodeEscapes :: Text -> Text
decodeEscapes = T.pack . go . T.unpack
  where
    go [] = []
    go ('%' : '%' : 'u' : a : b : c : d : e : f : rest)
      | all isLowerHexDigit hex,
        [(code, "")] <- readHex hex,
        isValidCodePoint code =
          chr code : go rest
      where
        hex = [a, b, c, d, e, f]
    go (c : cs) = c : go cs

    -- A valid Unicode scalar value is in [0, 0x10FFFF] and not in the
    -- surrogate range [0xD800, 0xDFFF]. 'encodeText' only emits scalar
    -- values, so a malformed input outside this range falls through
    -- as a literal char sequence instead of crashing 'chr'.
    isValidCodePoint code =
      code <= 0x10FFFF && not (code >= 0xD800 && code <= 0xDFFF)

isLowerHexDigit :: Char -> Bool
isLowerHexDigit c = (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')

-- | Pretty-print a 'Value' with the surface pretty-printer, after
-- dereferencing its logical variables. Runs inside 'Chr' because
-- dereferencing reads variable state from the session.
prettyValue :: Value -> Chr String
prettyValue v = prettyTerm <$> valueToTerm Map.empty v

-- | Convert a parsed 'Term' to a runtime 'Value', creating fresh logical
-- variables. The same variable name within a term maps to the same fresh
-- variable (tracked via 'StateT'). An anonymous @_@ is a fresh variable
-- per occurrence, since it has no name to share.
termToValue :: Term -> StateT (Map.Map Text Value) Chr Value
termToValue (VarTerm name) = do
  existing <- gets (Map.lookup name)
  case existing of
    Just v -> pure v
    Nothing -> do
      v <- lift newVar
      modify' (Map.insert name v)
      pure v
termToValue (IntTerm n) = pure (VInt n)
termToValue (FloatTerm n) = pure (VFloat n)
termToValue (TextTerm s) = pure (VText s)
termToValue Wildcard = lift newVar
-- Native-bool bridge: a host-built or freshly parsed term carries the
-- bare @true@ \/ @false@ spelling, having never met the renamer. The
-- rest of the system represents those as 'VBool' (compiled rules,
-- comparison results, goal arguments), so producing a 'VAtom' here
-- would leave the host's boolean unable to match a @true@ pattern,
-- unable to reach @not/1@, and answering 'False' to @boolean/1@.
termToValue (CompoundTerm name [])
  | Just b <- Types.hostBool name =
      pure (VBool b)
termToValue (CompoundTerm name []) = pure (VAtom (flattenName name))
termToValue (CompoundTerm name args) = do
  args' <- traverse termToValue args
  pure (VTerm (flattenName name) args')

-- | The meta-level host calls, which need modules outside the
-- interpreter (e.g. the pretty-printer).
metaHostCallRegistry :: HostCallRegistry
metaHostCallRegistry =
  Map.fromList
    [ ( Name "print",
        HostCallFn $ \args -> do
          strs <- mapM prettyValue args
          liftIO (mapM_ putStrLn strs)
          pure unit
      ),
      ( Name "write_term_to_string",
        HostCallFn $ \case
          [arg] -> do
            s <- prettyValue arg
            pure (VText (T.pack s))
          _ -> runtimeErrorS "write_term_to_string: expected 1 argument"
      ),
      ( Name "read_term_from_string",
        HostCallFn $ \case
          [VText s] -> do
            -- The program's operator table, not the built-in one: a
            -- string read at run time can spell every operator the
            -- program can, exactly like the goal parser
            -- ('CompiledProgram.opTable'). A hand-built session carries
            -- 'YCHR.Internal.Parser.builtinOps'.
            SessionEnv {opTable = ops} <- ask
            case parseTermWith ops "<read_term_from_string>" s of
              Left err -> runtimeErrorS ("read_term_from_string: " ++ show err)
              Right term -> do
                -- @fun name\/arity@ is surface syntax for a first-class
                -- function reference, exactly as in a compiled rule; the
                -- reader has no renamer, so it resolves the name here.
                term' <- resolveFunRefs term
                evalStateT (termToValue term') Map.empty
          args ->
            argError
              "read_term_from_string"
              args
              "read_term_from_string: expected 1 Text argument"
      ),
      ( Name "print_store",
        HostCallFn $ \args -> do
          cs <- reportedConstraints "print_store" args
          lines_ <- traverse renderConstraint cs
          liftIO (mapM_ putStrLn lines_)
          pure unit
      ),
      ( Name "write_store_to_list",
        HostCallFn $ \args -> do
          cs <- reportedConstraints "write_store_to_list" args
          susps <- traverse constraintAsValue cs
          pure (valueList susps)
      ),
      ( Name "name_base",
        HostCallFn $ \case
          [arg] -> do
            arg' <- deref arg
            case arg' of
              VAtom a -> pure (VAtom (baseOfMangled a))
              VVar _ ->
                instantiationErrorS
                  ( "name_base: argument is not sufficiently instantiated"
                      ++ " (unbound variable)"
                  )
              _ -> runtimeErrorS "name_base: expected an atom"
          args ->
            runtimeErrorS $
              "name_base: expected 1 argument, got " ++ show (length args)
      )
    ]
  where
    renderConstraint (tyName, sargs) = do
      argTerms <- traverse (valueToTerm Map.empty) sargs
      pure (prettyTerm (CompoundTerm tyName argTerms))
    constraintAsValue (tyName, sargs) = asValue tyName <$> traverse deepDeref sargs
    asValue (Types.Unqualified t) args' = VTerm t args'
    asValue (Types.Qualified m f) args' =
      VTerm ":" [VAtom m, VTerm f args']

-- | Every alive constraint in the store, in store order: its type's
-- source name and its arguments.
aliveConstraints :: Chr [(Types.Name, [Value])]
aliveConstraints = do
  groups <- getAllStoredConstraints
  concat <$> traverse ofGroup groups
  where
    ofGroup g = fmap concat . traverse (ofSusp g.typeName) . toList $ g.suspensions
    ofSusp tyName susp@Suspension {args = sargs} = do
      alive <- isSuspAlive susp
      pure [(tyName, sargs) | alive]

-- | The constraints a store-listing host call reports: the whole store
-- with no argument, the ones a filter term matches with one.
reportedConstraints :: String -> [Value] -> Chr [(Types.Name, [Value])]
reportedConstraints _ [] = aliveConstraints
reportedConstraints caller [filterTerm] = matchingConstraints caller filterTerm
reportedConstraints caller args =
  argError
    caller
    args
    (caller ++ ": expected at most 1 filter term, got " ++ show (length args))

-- | The alive constraints a filter term matches, in the order
-- 'aliveConstraints' reports them: type index ascending, store order
-- within a type.
--
-- A filter is one constraint term, such as @foo(_)@: its functor names
-- the constraint type, and its whole term is the pattern, so @c(X, X)@
-- only matches suspensions whose two arguments are the same term. Only
-- the types the functor names are visited, and within one the store
-- index answers a ground argument ('typeCandidates'), so a filter does
-- not walk the whole store.
matchingConstraints :: String -> Value -> Chr [(Types.Name, [Value])]
matchingConstraints caller filterTerm = do
  (functor, pats) <- filterShape caller filterTerm
  -- `pattern` is a reserved word in MicroHs, hence `matchTerm`.
  let matchTerm = compoundOf functor pats
  types <- matchingTypes caller functor
  concat <$> traverse (ofType matchTerm functor pats) types
  where
    ofType matchTerm functor pats (cType, tyName) = do
      susps <- typeCandidates cType pats
      concat <$> traverse (ofSusp matchTerm functor tyName) susps
    ofSusp matchTerm functor tyName susp@Suspension {args = sargs} = do
      alive <- isSuspAlive susp
      matches <-
        if alive
          then unifiable matchTerm (compoundOf functor sargs)
          else pure False
      pure [(tyName, sargs) | matches]

-- | The constraint types a filter's functor names, in index order. The
-- name table's domain is the store's, so no type of the store is
-- unreachable (see 'YCHR.Internal.Runtime.Monad.initSessionEnv').
matchingTypes :: String -> Text -> Chr [(ConstraintType, Types.Name)]
matchingTypes caller functor = do
  SessionEnv {storeTypeNames} <- ask
  let types =
        [ (ConstraintType i, n)
        | (i, n) <- IntMap.toAscList storeTypeNames,
          namesType functor n
        ]
  case types of
    [] ->
      runtimeErrorS $
        caller
          ++ ": no constraint type named '"
          ++ T.unpack (flattenName (decodedFunctor functor))
          ++ "'"
    _ -> pure types

-- | A filter functor as source spells it, and as a diagnostic names it:
-- the compiled ('YCHR.Internal.Compile.Names.vmName') alphabet decoded,
-- @m:c@ for a qualified @m__c@ and escapes turned back into characters.
decodedFunctor :: Text -> Types.Name
decodedFunctor functor = case decodeMangled functor of
  Just qn ->
    Types.Qualified (decodeEscapes qn.moduleName) (decodeEscapes qn.baseName)
  Nothing -> Types.Unqualified (decodeEscapes functor)

-- | Does a filter's functor name this constraint type? The rule is the
-- one function references use ('refMatches'): a qualified filter names
-- its module, an unqualified one matches any module's type of that base
-- name.
namesType :: Text -> Types.Name -> Bool
namesType functor name = case decodedFunctor functor of
  Types.Qualified m b -> name == Types.Qualified m b
  Types.Unqualified b -> baseName name == b
  where
    baseName (Types.Unqualified n) = n
    baseName (Types.Qualified _ n) = n

-- | The functor and arguments of a filter term. A nullary constraint
-- reaches a host call as an atom — that is the runtime form of every
-- 0-arity term — so an atom is a nullary filter.
filterShape :: String -> Value -> Chr (Text, [Value])
filterShape caller v = do
  v' <- deref v
  case v' of
    VAtom f -> pure (f, [])
    VTerm f args -> pure (f, args)
    _ ->
      argError
        caller
        [v]
        (caller ++ ": filter must be a compound term naming a constraint type")

-- | A constraint term from its functor and arguments. Arity 0 is the
-- atom form, which is what a nullary constraint's term is.
compoundOf :: Text -> [Value] -> Value
compoundOf f [] = VAtom f
compoundOf f args = VTerm f args

-- | The suspensions of one type that a filter with these argument
-- patterns could match, in store order.
--
-- A ground pattern argument at a position the store indexes drives the
-- lookup ('candidateSuspensionsAmong'; the probe with the fewest
-- candidates wins, and the type's whole bucket is the answer when no
-- probe is left). That answer is a superset of the matches, which the
-- caller's 'unifiable' check narrows. A type the store does not index
-- costs one snapshot, no per-argument key.
typeCandidates :: ConstraintType -> [Value] -> Chr [Suspension]
typeCandidates cType pats = do
  mPositions <- indexedPositionsFor cType
  probes <- case mPositions of
    Nothing -> pure []
    Just positions -> catMaybes <$> traverse (probe positions) (zip [0 ..] pats)
  case probes of
    [] -> toList <$> getStoreSnapshot cType
    p : ps -> candidateSuspensionsAmong cType (p :| ps)
  where
    probe positions (j, pat)
      | IntSet.member j positions = fmap (IndexProbe j <$>) (groundKey pat)
      | otherwise = pure Nothing

-- | Dereference a value all the way down.
deepDeref :: Value -> Chr Value
deepDeref v = do
  v' <- deref v
  case v' of
    VTerm f xs -> VTerm f <$> traverse deepDeref xs
    _ -> pure v'

-- | The alive constraints as terms, for @--show-store@. A variable in the
-- map prints under its name. Every other unbound variable gets a name
-- @_G1@, @_G2@, ... in order of first appearance, so two different
-- variables never print the same (unlike @print_store@, which prints
-- @_@).
residualStore :: Map.Map VarId Text -> Chr [Term]
residualStore names = do
  cs <- aliveConstraints
  cs' <- traverse (\(n, xs) -> (,) n <$> traverse deepDeref xs) cs
  vids <- concat <$> traverse varIdsOf (concatMap snd cs')
  let unnamed = nubOrd [vid | vid <- vids, not (Map.member vid names)]
      names' =
        Map.union names $
          Map.fromList (zip unnamed [T.pack ("_G" ++ show i) | i <- [1 :: Int ..]])
  traverse
    (\(n, xs) -> CompoundTerm n <$> traverse (valueToTerm names') xs)
    cs'
  where
    varIdsOf v = case v of
      VVar _ -> maybe [] pure <$> getVarId v
      VTerm _ xs -> concat <$> traverse varIdsOf xs
      _ -> pure []
    nubOrd = go Set.empty
      where
        go _ [] = []
        go seen (x : xs)
          | Set.member x seen = go seen xs
          | otherwise = x : go (Set.insert x seen) xs

-- ---------------------------------------------------------------------------
-- Function-reference resolution for the reader
-- ---------------------------------------------------------------------------

-- Note [Function-reference resolution in the reader]
--
-- @fun name\/arity@ is surface syntax for a first-class function
-- reference, so a string read at run time must produce the same value a
-- compiled occurrence of that spelling does: the canonical
-- @'\/'("module:name", arity)@ closure the compiler bakes in
-- ('Compile.compileExpr') and @'$call'@ dispatches through
-- ('SessionEnv.callables').
--
-- Without a renamer at run time the module of an unqualified name is not
-- known, so the reader resolves against the whole program, exactly like
-- the synthetic @\<query\>@ module the renamer builds for top-level
-- goals: a bare name matches any loaded module's function of that base
-- and arity, and two matches are the same 'AmbiguousName' situation the
-- compiler reports. A qualified @module:name@ is accepted too, and is
-- the way to disambiguate. (A qualified @fun module:name\/arity@ in
-- source is not supported yet; only the reader takes one.) Both
-- spellings let the reader name a function the /calling/ module could
-- not see; the reader has no module context to narrow that with.
--
-- The reader does not implement @quote\/1@, so @fun@ is resolved in
-- every position, inside a @quote(\...)@ compound included. A
-- hand-built session with no callables has no functions, so every
-- well-formed @fun@ is unknown there.

-- | Rewrite every well-formed surface @fun name\/arity@ in a parsed term
-- into the canonical @'/'("module:name", arity)@ shape, which
-- 'termToValue' then turns into a function-reference closure. Every
-- other term — including a malformed @fun@ shape such as @fun X\/1@ — is
-- left as it is.
resolveFunRefs :: Term -> Chr Term
resolveFunRefs t = case funRefShape t of
  Just ref -> do
    flat <- resolveFunRefName ref.name ref.arity
    pure
      ( CompoundTerm
          (Types.Unqualified "/")
          [CompoundTerm (Types.Unqualified flat) [], IntTerm ref.arity]
      )
  Nothing -> case t of
    CompoundTerm name args -> CompoundTerm name <$> traverse resolveFunRefs args
    _ -> pure t

-- | The name and arity of a well-formed surface @fun name\/arity@, or
-- 'Nothing' for any other term (a malformed @fun@ shape included).
funRefShape :: Term -> Maybe FunRef
funRefShape (CompoundTerm (Types.Unqualified "fun") [inner]) = slashShape inner
funRefShape _ = Nothing

-- | The @name\/arity@ argument of a @fun@: a two-argument @'/'@ whose
-- arity is a non-negative integer literal and whose name is a literal
-- atom, unqualified or qualified.
slashShape :: Term -> Maybe FunRef
slashShape (CompoundTerm (Types.Unqualified "/") [nameTerm, IntTerm refArity])
  | refArity >= 0,
    Just name <- funRefName nameTerm =
      Just FunRef {name = name, arity = refArity}
slashShape _ = Nothing

-- | A surface @fun name\/arity@: the name as written, and its arity.
data FunRef = FunRef
  { name :: Types.Name,
    arity :: Integer
  }

-- | The surface name inside a @fun name\/arity@, when it is a literal
-- atom (unqualified or qualified). A variable, or any other shape, is
-- not a function reference and leaves the @fun@ compound as data.
funRefName :: Term -> Maybe Types.Name
funRefName (CompoundTerm n []) = Just n
funRefName _ = Nothing

-- | The outcome of resolving a surface function name and arity against a
-- callables table. 'FunRefFound' carries the flattened @module:name@
-- identity; the two failures are kept apart so the string reader can
-- diagnose them and the runtime's dynamic @fun@ dispatch can treat both
-- as "not a callable".
data FunRefLookup
  = FunRefFound Text
  | FunRefUnknown
  | FunRefAmbiguous [Name]
  deriving (Show, Eq)

-- | Resolve a surface function name and arity to the callables identity
-- that dispatches it. An unqualified name matches any module's function
-- of that base and arity; a qualified @module:name@ matches exactly.
--
-- The identity is read back off the matching 'CallableKey', never
-- re-derived from the input spelling, so a resolved reference is exactly
-- the key @'$call'@ dispatches with — it cannot name a callable the
-- table lacks.
lookupFunRef :: CallableRegistry -> Types.Name -> Integer -> FunRefLookup
lookupFunRef callables name refArity =
  case [ key.identity
       | key <- Map.keys callables,
         key.functor == funRefFunctor,
         toInteger key.arity == refArity,
         refMatches name key.identity
       ] of
    [ident] -> FunRefFound ident.unName
    [] -> FunRefUnknown
    idents -> FunRefAmbiguous idents

-- | The 'Types.Name' a flat surface atom denotes: @foo@ is unqualified,
-- @module:foo@ is qualified at the first @:@. Used for a dynamically
-- built @fun name\/arity@ term, whose identity is a flat atom rather
-- than a parsed name node, and for the flat @module:name@ identities the
-- callables table is keyed on.
flatToName :: Text -> Types.Name
flatToName s = case T.breakOn ":" s of
  (m, rest) | not (T.null rest) -> Types.Qualified m (T.drop 1 rest)
  _ -> Types.Unqualified s

-- | Resolve a surface function name and arity to the flattened
-- @module:name@ identity the callables table keys function references
-- on. Fails with a runtime error when no function matches, or when
-- several do.
resolveFunRefName :: Types.Name -> Integer -> Chr Text
resolveFunRefName name refArity = do
  SessionEnv {callables} <- ask
  case lookupFunRef callables name refArity of
    FunRefFound ident -> pure ident
    FunRefUnknown ->
      runtimeErrorS $
        "read_term_from_string: unknown function '" ++ refLabel name refArity ++ "'"
    FunRefAmbiguous idents ->
      runtimeErrorS $
        "read_term_from_string: ambiguous function reference '"
          ++ refLabel name refArity
          ++ "' (could be: "
          ++ intercalate ", " (map (candidateLabel refArity) idents)
          ++ ")"

-- | A callable identity rendered as the @module:name/arity@ a diagnostic
-- names it by.
candidateLabel :: Integer -> Name -> String
candidateLabel refArity ident = T.unpack ident.unName ++ "/" ++ show refArity

-- | Does a callable identity name the function a surface name denotes?
-- An unqualified name matches any module's function of that base; a
-- qualified one matches the flattened identity exactly. The base is the
-- text after the first @:@ — module names cannot contain one, a base
-- name can.
refMatches :: Types.Name -> Name -> Bool
refMatches (Types.Unqualified b) ident = baseOfFlat ident.unName == b
refMatches (Types.Qualified m b) ident = ident.unName == m <> ":" <> b

-- | The base (module-less) part of a flattened @module:name@ identity.
baseOfFlat :: Text -> Text
baseOfFlat s = case T.breakOn ":" s of
  (_, rest) | T.null rest -> s
  (_, rest) -> T.drop 1 rest

-- | The surface spelling of a function reference, for diagnostics.
refLabel :: Types.Name -> Integer -> String
refLabel name refArity = T.unpack (flattenName name) ++ "/" ++ show refArity
