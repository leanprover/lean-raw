/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
/-
Raw Lean: a hand-written parser that turns the raw textual format directly into `Expr`.

See `README.md` for the grammar. The parser builds terms with loose bound variables relative to
its own binder stack (no free variables, no `abstract`/`mkLambdaFVars` on the hot path). Free
variables for the binder stack are only created on demand ("materialized"), when a hole has to be
created in the right local context.

The parser does no type inference, unification or normalization, with one exception: a hole
(`?h`, `?[]`, `?(tac)`) without a type annotation gets the type expected at its position, which is
computed by inferring the type of the function it is applied to (see `Exp`). Type correctness is
left to the kernel, or checked right away with `check := true` (see `parse`).
-/
import Lean

open Lean Meta

namespace RawLean

/-- A binder on the parser's binder stack. `type` and `value?` are relative to the stack below. -/
structure Binder where
  name : Name
  type : Expr
  value? : Option Expr := none
  nondep : Bool := false
  bi : BinderInfo := .default
  /-- Stack index previously bound to `name`, restored when this binder is popped. -/
  shadowed? : Option Nat := none
  deriving Inhabited

structure Ctx where
  input : ByteArray
  posRef : IO.Ref Nat
  /-- Byte offset of the input in the source file, for error positions. -/
  srcOffset : Nat
  allowHoles : Bool
  /-- File-level meta-lets (closed terms), see `raw_meta`. -/
  globalMetas : NameMap Expr
  /-- Applied to the types (and values) of materialized binders and to hole types, e.g. Sym's
  `shareCommon`. Since binders are materialized once per depth, holes under the same binders
  share the preprocessed local context. -/
  prep : Expr → MetaM Expr := pure
  /-- Runs the tactic given as source text (and its byte offset) on a goal, for `?(tac)`. -/
  runTac? : Option (MVarId → String → Nat → MetaM Unit) := none
  /-- Record the source position of every parsed subterm (to locate type errors, see `parse`). -/
  record : Bool := false

structure State where
  stack : Array Binder := #[]
  names : Std.HashMap Name Nat := {}
  /-- meta-let name ↦ value and the stack depth it is relative to -/
  metas : Std.HashMap Name (Expr × Nat × Nat) := {}
  /-- unique ids for meta-let definitions -/
  nextMetaId : Nat := 0
  /-- lifted copies of open meta-let values: (meta id, depth) ↦ value, so that all uses of a
  meta-let at the same depth share one `Expr` -/
  metaCopies : Std.HashMap (Nat × Nat) Expr := {}
  /-- free variables for `stack[0:fvars.size]` -/
  fvars : Array Expr := #[]
  /-- `lctxs[i]` is the local context containing `fvars[0:i]`; `lctxs.size = fvars.size + 1` -/
  lctxs : Array LocalContext
  linsts : Array LocalInstances
  holes : Array MVarId := #[]
  /-- the metavariables that occur in the term for the holes (`?m` itself at depth 0, otherwise
  the delayed-assigned `?n` of `?n x₁ … xₙ`), for kernel checking -/
  holeMVars : Array Expr := #[]
  /-- with `record`: source position of parsed subterms, by pointer (`keep` keeps them alive) -/
  positions : Std.HashMap USize Nat := {}
  keep : Array Expr := #[]

abbrev M := ReaderT Ctx (StateRefT State MetaM)

/-! ## Errors -/

def errAt (p : Nat) (msg : MessageData) : M α := do
  let off := (← read).srcOffset
  throwErrorAt (Syntax.ofRange ⟨⟨off + p⟩, ⟨off + p + 1⟩⟩) msg

@[inline] def getPos : M Nat := do (← read).posRef.get
@[inline] def setPos (p : Nat) : M Unit := do (← read).posRef.set p

def err (msg : MessageData) : M α := do errAt (← getPos) msg

/-! ## Lexing -/

@[inline] def byteAt (inp : ByteArray) (i : Nat) : UInt8 :=
  if h : i < inp.size then inp[i] else 0

/-- Decode the UTF-8 character at `i`, returning it and its byte length. -/
def decodeAt (inp : ByteArray) (i : Nat) : Char × Nat :=
  let b0 := byteAt inp i
  if b0 < 0x80 then (Char.ofNat b0.toNat, 1)
  else if b0 < 0xE0 then
    let c := ((b0.toNat &&& 0x1F) <<< 6) ||| (byteAt inp (i+1)).toNat &&& 0x3F
    (Char.ofNat c, 2)
  else if b0 < 0xF0 then
    let c := ((b0.toNat &&& 0x0F) <<< 12) ||| (((byteAt inp (i+1)).toNat &&& 0x3F) <<< 6) |||
      ((byteAt inp (i+2)).toNat &&& 0x3F)
    (Char.ofNat c, 3)
  else
    let c := ((b0.toNat &&& 0x07) <<< 18) ||| (((byteAt inp (i+1)).toNat &&& 0x3F) <<< 12) |||
      (((byteAt inp (i+2)).toNat &&& 0x3F) <<< 6) ||| ((byteAt inp (i+3)).toNat &&& 0x3F)
    (Char.ofNat c, 4)

@[inline] def isDigitB (b : UInt8) : Bool := b ≥ 48 && b ≤ 57

def isIdFirst (c : Char) : Bool := c.isAlpha || c == '_' || isLetterLike c
def isIdRest (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '!' || c == '?' || isLetterLike c || isSubScriptAlnum c

/-- Skip whitespace and comments (`-- …` and non-nesting `/- … -/`). -/
partial def skipWs (inp : ByteArray) (i : Nat) : Nat :=
  let b := byteAt inp i
  if b == 32 || b == 10 || b == 9 || b == 13 then skipWs inp (i+1)
  else if b == 45 && byteAt inp (i+1) == 45 then -- `--`
    skipWs inp (toEol (i+2))
  else if b == 47 && byteAt inp (i+1) == 45 then -- `/-`
    skipWs inp (toEnd (i+2))
  else i
where
  toEol (i : Nat) : Nat :=
    if i ≥ inp.size then i else if byteAt inp i == 10 then i+1 else toEol (i+1)
  toEnd (i : Nat) : Nat :=
    if i ≥ inp.size then i
    else if byteAt inp i == 45 && byteAt inp (i+1) == 47 then i+2 else toEnd (i+1)

/-- Advance by `n` bytes, then skip whitespace. -/
@[inline] def advance (n : Nat) : M Unit := do
  let inp := (← read).input
  setPos (skipWs inp ((← getPos) + n))

@[inline] def peek : M UInt8 := do return byteAt (← read).input (← getPos)

/-- Is the next token exactly the ASCII token `tok`? -/
def nextIsTok (tok : String) : M Bool := do
  let inp := (← read).input
  let p ← getPos
  let mut i := 0
  for b in tok.toUTF8 do
    if byteAt inp (p+i) != b then return false
    i := i + 1
  return true

def expectTok (tok : String) : M Unit := do
  if ← nextIsTok tok then advance tok.utf8ByteSize
  else err m!"expected `{tok}`"

/-- Scan one name component starting at `i`; returns its end, or `i` if there is none. -/
partial def scanComponent (inp : ByteArray) (i : Nat) (allowNum : Bool) : Nat :=
  let b := byteAt inp i
  if b == 0xC2 && byteAt inp (i+1) == 0xAB then -- `«`
    let rec go (j : Nat) : Nat :=
      if j ≥ inp.size then j
      else if byteAt inp j == 0xC2 && byteAt inp (j+1) == 0xBB then j+2 else go (j+1)
    go (i+2)
  else if isDigitB b then
    if allowNum then
      let rec digits (j : Nat) : Nat := if isDigitB (byteAt inp j) then digits (j+1) else j
      digits i
    else i
  else
    let (c, n) := decodeAt inp i
    if b == 0 || !isIdFirst c then i
    else
      let rec rest (j : Nat) : Nat :=
        let b := byteAt inp j
        if b < 0x80 then
          -- ASCII fast path: [A-Za-z0-9_'!?]
          if (b ≥ 97 && b ≤ 122) || (b ≥ 65 && b ≤ 90) || isDigitB b || b == 95 || b == 39 ||
              b == 33 || b == 63 then rest (j+1) else j
        else
          let (c, n) := decodeAt inp j
          if isIdRest c then rest (j+n) else j
      rest (i+n)

/-- Scan a (possibly dotted) name starting at `i`; returns its end (`i` if there is none). -/
partial def scanName (inp : ByteArray) (i : Nat) : Nat :=
  let e := scanComponent inp i false
  if e == i then i else loop e
where
  loop (e : Nat) : Nat :=
    if byteAt inp e == 46 then -- `.`
      let e' := scanComponent inp (e+1) true
      if e' == e+1 then e else loop e'
    else e

def substr (inp : ByteArray) (s e : Nat) : String :=
  String.fromUTF8! (inp.extract s e)

/-- Build the `Name` for the (already scanned) range `[s, e)`. -/
partial def mkNameOf (inp : ByteArray) (s e : Nat) : Name :=
  go .anonymous s
where
  go (acc : Name) (i : Nat) : Name :=
    let ce := scanComponent inp i true
    let acc :=
      if byteAt inp i == 0xC2 then .str acc (substr inp (i+2) (ce-2))
      else if isDigitB (byteAt inp i) then .num acc (substr inp i ce).toNat!
      else .str acc (substr inp i ce)
    if ce < e then go acc (ce+1) else acc

def keywords : List String :=
  ["fun", "forall", "let", "have", "proj", "Sort", "Type", "Prop", "cases", "if_let",
   "as", "with", "return", "then", "else"]

/-- Is the next token the keyword `kw` (and not a longer identifier)? -/
def nextIsKw (kw : String) : M Bool := do
  if !(← nextIsTok kw) then return false
  let inp := (← read).input
  let p := (← getPos) + kw.utf8ByteSize
  let b := byteAt inp p
  if b == 46 then return false
  let (c, _) := decodeAt inp p
  return b == 0 || !isIdRest c

/-- Read a binder name: an identifier or `_` (anonymous). -/
def readBinderName : M Name := do
  let inp := (← read).input
  let p ← getPos
  if byteAt inp p == 95 && !(isIdRest (decodeAt inp (p+1)).1) then
    advance 1; return .anonymous
  let e := scanName inp p
  if e == p then err "expected identifier"
  setPos (skipWs inp e)
  return mkNameOf inp p e

def readNat : M Nat := do
  let inp := (← read).input
  let p ← getPos
  let mut e := p
  let mut n := 0
  while isDigitB (byteAt inp e) do
    n := n * 10 + (byteAt inp e - 48).toNat
    e := e + 1
  if e == p then err "expected numeral"
  setPos (skipWs inp e)
  return n

/-! ## Binder stack and materialization -/

def depth : M Nat := return (← get).stack.size

def pushBinder (b : Binder) : M Unit := do
  modify fun s =>
    let i := s.stack.size
    let shadowed? := if b.name.isAnonymous then none else s.names[b.name]?
    let names := if b.name.isAnonymous then s.names else s.names.insert b.name i
    { s with stack := s.stack.push { b with shadowed? }, names }

def popBinder : M Binder := do
  let s ← get
  let b := s.stack.back!
  let names :=
    if b.name.isAnonymous then s.names
    else match b.shadowed? with
      | some j => s.names.insert b.name j
      | none => s.names.erase b.name
  let stack := s.stack.pop
  if s.fvars.size > stack.size then
    set { s with stack, names, fvars := s.fvars.pop, lctxs := s.lctxs.pop, linsts := s.linsts.pop }
  else
    set { s with stack, names }
  return b

/-- Ensure that free variables exist for `stack[0:d]`. -/
def materialize (d : Nat) : M Unit := do
  let s ← get
  if s.fvars.size ≥ d then return
  let mut fvars := s.fvars
  let mut lctxs := s.lctxs
  let mut linsts := s.linsts
  for i in [s.fvars.size:d] do
    let b := s.stack[i]!
    let prep := (← read).prep
    let ty ← prep (b.type.instantiateRev fvars)
    let fid ← mkFreshFVarId
    let lctx := lctxs.back!
    let name := if b.name.isAnonymous then (Name.mkSimple "x✝") else b.name
    let lctx ← match b.value? with
      | some v => pure <| lctx.mkLetDecl fid name ty (← prep (v.instantiateRev fvars)) b.nondep
      | none => pure <| lctx.mkLocalDecl fid name ty b.bi
    let mut li := linsts.back!
    if b.bi.isInstImplicit then
      if let some className ← withLCtx lctx li (isClass? ty) then
        li := li.push { className, fvar := .fvar fid }
    fvars := fvars.push (.fvar fid)
    lctxs := lctxs.push lctx
    linsts := linsts.push li
  set { s with fvars, lctxs, linsts }

/-- Run `k` in the local context of `stack[0:d]`, passing the free variables. -/
def withAt (d : Nat) (k : Array Expr → MetaM α) : M α := do
  materialize d
  let s ← get
  let xs := s.fvars.extract 0 d
  withLCtx s.lctxs[d]! s.linsts[d]! (k xs)

/-- Infer the type of `e` (relative to depth `d`), result relative to depth `d`. -/
def inferAt (d : Nat) (e : Expr) : M Expr :=
  withAt d fun xs => return (← inferType (e.instantiateRev xs)).abstract xs

def whnfAt (d : Nat) (e : Expr) : M Expr :=
  withAt d fun xs => return (← whnf (e.instantiateRev xs)).abstract xs

/-- Make a hole `?name : ty` (relative to the current stack).

The hole `?m` lives in the local context of the materialized binder stack `xs` (shared by all
holes at that depth). In the term we put `?n x₁ … xₙ` (as bound variables), where `?n : ∀ xs, ty`
lives in the outer context and is delayed-assigned to `?m`. This is what `elimMVarDeps` would
produce for a synthetic opaque `?m`, but we build `?n`'s type directly from the binder stack in
O(depth), without `collectForwardDeps` and `abstract`. -/
def mkHole (name : Name) (ty : Expr) : M Expr := do
  unless (← read).allowHoles do err "holes are not allowed here"
  let d ← depth
  let prep := (← read).prep
  let mvar ← withAt d fun xs => do
    mkFreshExprMVar (← prep (ty.instantiateRev xs)) .syntheticOpaque name
  modify fun s => { s with holes := s.holes.push mvar.mvarId! }
  if d == 0 then
    modify fun s => { s with holeMVars := s.holeMVars.push mvar }
    return mvar
  let s ← get
  -- `∀ xs, ty`, with `let` binders as `∀ x, let x := v; …` (see "Gruesome details" in
  -- `Lean.MetavarContext`)
  let auxType := s.stack.foldr (init := ty) fun b e =>
    match b.value?, b.nondep with
    | some v, false =>
      .forallE b.name b.type ((Expr.letE b.name b.type v e false).liftLooseBVars 0 1) .default
    | some _, true => .forallE b.name b.type e .default
    | none, _ => .forallE b.name b.type e b.bi
  let aux ← mkFreshExprMVarAt s.lctxs[0]! s.linsts[0]! auxType .syntheticOpaque
    (numScopeArgs := d)
  assignDelayedMVar aux.mvarId! (s.fvars.extract 0 d) mvar.mvarId!
  modify fun s => { s with holeMVars := s.holeMVars.push aux }
  return mkAppN aux ((Array.range d).reverse.map mkBVar)

/-! ## Checking -/

/-- Type check `e` with the kernel, in the current local context. The kernel does not support
metavariables, so the hole metavariables `holeMVars` are replaced by free variables of the same
type. -/
def kernelCheck (e : Expr) (holeMVars : Array Expr) : MetaM Unit := do
  let e ← instantiateMVars e
  let mut lctx ← getLCtx
  let mut subst : Std.HashMap MVarId Expr := {}
  for m in holeMVars do
    let fid ← mkFreshFVarId
    let decl ← m.mvarId!.getDecl
    lctx := lctx.mkLocalDecl fid decl.userName (← instantiateMVars decl.type)
    subst := subst.insert m.mvarId! (.fvar fid)
  let e := if subst.isEmpty then e else e.replace fun
    | .mvar m => subst[m]?
    | _ => none
  if e.hasMVar then
    -- e.g. universe metavariables of the surrounding elaboration problem
    withLCtx' lctx (Meta.check e)
    return
  match Kernel.check (← getEnv) lctx e with
  | .ok _ => return
  | .error ex => throwError (ex.toMessageData (← getOptions))

private unsafe def exprPtrImpl (e : Expr) : USize := ptrAddrUnsafe e
@[implemented_by exprPtrImpl] opaque exprPtr (e : Expr) : USize

/-- Locate a type error: check `e` (as built by the parser, with source positions of its
subterms in `positions`) bottom-up, like `Meta.check`, in a single pass. Binder bodies are
instantiated with free variables as we go (`e₁` is `e` with its loose bound variables
instantiated). All `inferType` calls share Meta's cache, so this is about linear. Throws an error
at the position of the innermost ill-typed subterm. -/
partial def locateError (srcOffset : Nat) (positions : Std.HashMap USize Nat) (e : Expr)
    (dflt : Nat) : MetaM Unit :=
  withTransparency .all <|
  withTheReader Core.Context (fun c => { c with options := c.options.setBool `smartUnfolding false }) <|
  go e e dflt
where
  fail (p : Nat) (msg : MessageData) : MetaM Unit :=
    throwErrorAt (Syntax.ofRange ⟨⟨srcOffset + p⟩, ⟨srcOffset + p + 1⟩⟩)
      m!"raw: this term is not type correct:{indentD msg}"
  isTypeAt (p : Nat) (t : Expr) : MetaM Unit := do
    let s ← whnf (← inferType t)
    unless s.isSort do fail p m!"type expected, got{indentExpr t}\nof type{indentExpr s}"
  go (e e₁ : Expr) (p : Nat) : MetaM Unit := do
    let p := positions.getD (exprPtr e) p
    match e, e₁ with
    | .app f a, .app f₁ a₁ =>
      go f f₁ p; go a a₁ p
      let fty ← whnf (← inferType f₁)
      let .forallE _ dom _ _ := fty
        | fail p m!"function expected{indentExpr f₁}\nof type{indentExpr fty}"
      let aty ← inferType a₁
      unless ← isDefEq dom aty do
        fail p m!"application type mismatch{indentExpr e₁}\nargument{indentExpr a₁}\n\
          has type{indentExpr aty}\nbut is expected to have type{indentExpr dom}"
    | .lam n t b bi, .lam _ t₁ b₁ _ | .forallE n t b bi, .forallE _ t₁ b₁ _ =>
      go t t₁ p
      isTypeAt p t₁
      withLocalDecl n bi t₁ fun x => go b (b₁.instantiate1 x) p
    | .letE n t v b nd, .letE _ t₁ v₁ b₁ _ =>
      go t t₁ p; go v v₁ p
      isTypeAt p t₁
      let vty ← inferType v₁
      unless ← isDefEq t₁ vty do
        fail p m!"let value{indentExpr v₁}\nhas type{indentExpr vty}\n\
          but is expected to have type{indentExpr t₁}"
      withLetDecl n t₁ v₁ (nondep := nd) fun x => go b (b₁.instantiate1 x) p
    | .proj _ _ s, .proj _ _ s₁ =>
      go s s₁ p
      try discard <| inferType e₁ catch ex => fail p ex.toMessageData
    | .mdata _ b, .mdata _ b₁ => go b b₁ p
    | _, _ => try discard <| inferType e₁ catch ex => fail p ex.toMessageData

/-! ## Levels -/

partial def parseLevel : M Level := do
  let b ← peek
  let l ←
    if isDigitB b then pure (Level.ofNat (← readNat))
    else if b == 40 then -- `(`
      advance 1
      let l ←
        if ← nextIsKw "max" then advance 3; pure (mkLevelMax (← parseLevel) (← parseLevel))
        else if ← nextIsKw "imax" then advance 4; pure (mkLevelIMax (← parseLevel) (← parseLevel))
        else if ← nextIsKw "succ" then advance 4; pure (mkLevelSucc (← parseLevel))
        else err "expected `max`, `imax` or `succ`"
      expectTok ")"
      pure l
    else
      let inp := (← read).input
      let p ← getPos
      let e := scanName inp p
      if e == p then err "expected universe level"
      setPos (skipWs inp e)
      pure (mkLevelParam (mkNameOf inp p e))
  let mut l := l
  while (← peek) == 43 do -- `+`
    advance 1
    let n ← readNat
    for _ in [0:n] do l := mkLevelSucc l
  return l

/-- After a name, parse an optional `.{l, …}` universe list. -/
def parseLevelsOpt (afterName : Nat) : M (List Level) := do
  let inp := (← read).input
  if byteAt inp afterName == 46 && byteAt inp (afterName+1) == 123 then
    setPos (skipWs inp (afterName+2))
    let mut ls := #[]
    if (← peek) != 125 then
      ls := ls.push (← parseLevel)
      while (← peek) == 44 do
        advance 1
        ls := ls.push (← parseLevel)
    expectTok "}"
    return ls.toList
  else
    setPos (skipWs inp afterName)
    return []

/-! ## Terms -/

/-- An optional, lazily computed expected type, relative to the depth where it is consumed. It is
only ever computed for holes without a type annotation (this is the only place where the parser
does type inference). -/
abbrev Exp := Option (M Expr)

def mkLambdas (bs : Array Binder) (body : Expr) : Expr :=
  bs.foldr (init := body) fun b e => .lam b.name b.type e b.bi

def mkForalls (bs : Array Binder) (body : Expr) : Expr :=
  bs.foldr (init := body) fun b e => .forallE b.name b.type e b.bi

def popBinders (n : Nat) : M (Array Binder) := do
  let mut bs := #[]
  for _ in [0:n] do bs := bs.push (← popBinder)
  return bs.reverse

/-- Look up the constructor named by `n` (short or fully qualified) of inductive `ind`. -/
def resolveCtor (ind : InductiveVal) (n : Name) : M ConstructorVal := do
  let full := if ind.ctors.contains n then n else ind.name ++ n
  unless ind.ctors.contains full do err m!"`{n}` is not a constructor of `{ind.name}`"
  getConstInfoCtor full

/-- Instantiate the leading `∀`s of `e` with `args` (no whnf). -/
def instForall (e : Expr) (args : Array Expr) : Expr := Id.run do
  let mut e := e
  for a in args do e := e.bindingBody!.instantiate1 a
  return e

/-- Information about the major premise of a `cases`/`if_let`. -/
structure MajorInfo where
  ind : InductiveVal
  us : List Level
  params : Array Expr
  idxs : Array Expr
  /-- types of the index binders and the major binder, as a telescope relative to depth `d` -/
  motiveBinders : Array Binder

/-- Read the inductive, its universe levels, parameters and indices off the (explicitly given)
type `ty` of the major premise. This is purely syntactic: `ty` must be an application of an
inductive type constant. -/
def majorInfo (ty : Expr) : M MajorInfo := do
  let .const indName us := ty.getAppFn
    | err m!"cases: the type of the major premise must be an inductive type applied to its \
        parameters and indices, got{indentExpr ty}"
  let some (.inductInfo ind) := (← getEnv).find? indName
    | err m!"cases: `{indName}` is not an inductive type"
  let args := ty.getAppArgs
  unless args.size == ind.numParams + ind.numIndices do
    err m!"cases: `{indName}` expects {ind.numParams} parameters and {ind.numIndices} indices, \
      got {args.size} arguments"
  let params := args.extract 0 ind.numParams
  let idxs := args.extract ind.numParams args.size
  let mut t := instForall (ind.type.instantiateLevelParams ind.levelParams us) params
  let ni := ind.numIndices
  let mut bs := #[]
  for _ in [0:ni] do
    let .forallE n dom body _ := t | err "cases: unexpected inductive type"
    bs := bs.push { name := n, type := dom }
    t := body
  let majorTy := mkAppN (.const indName us)
    ((params.map (·.liftLooseBVars 0 ni)) ++ (Array.range ni).reverse.map mkBVar)
  bs := bs.push { name := `x, type := majorTy }
  return { ind, us, params, idxs, motiveBinders := bs }

/-- The universe levels for `T.casesOn`: the motive's universe (given explicitly as `cases.{u}`,
needed iff `T` has large elimination) followed by `T`'s levels. -/
def casesOnLevels (mi : MajorInfo) (casesInfo : ConstantInfo) (ls : List Level) : M (List Level) := do
  if casesInfo.levelParams.length == mi.us.length + 1 then
    let [u] := ls | err m!"`{casesInfo.name}` needs the motive's universe: `cases.\{u}`"
    return u :: mi.us
  else
    unless ls.isEmpty do err m!"`{mi.ind.name}` only eliminates into `Prop`, omit the universe"
    return mi.us

def ctorIdxApp (mi : MajorInfo) (params idxs : Array Expr) (major : Expr) : M Expr := do
  let n := mkCtorIdxName mi.ind.name
  unless (← getEnv).contains n do err m!"`{n}` does not exist"
  return mkAppN (.const n mi.us) (params ++ idxs ++ #[major])

def natTy : Expr := .const ``Nat []

mutual

partial def parseTerm (exp : Exp) : M Expr := do
  if !(← read).record then return ← parseTermCore exp
  let p ← getPos
  let e ← parseTermCore exp
  -- the innermost (first recorded) position wins
  modify fun s => { s with
    positions := if s.positions.contains (exprPtr e) then s.positions
      else s.positions.insert (exprPtr e) p
    keep := s.keep.push e }
  return e

partial def parseTermCore (exp : Exp) : M Expr := do
  let inp := (← read).input
  let p ← getPos
  let b := byteAt inp p
  if b == 40 then parseApp
  else if b == 64 then parseConst
  else if b == 36 then parseMeta exp
  else if b == 63 then parseHole exp
  else if b == 35 then advance 1; return mkBVar (← readNat)
  else if isDigitB b then return mkRawNatLit (← readNat)
  else if b == 34 then parseStrLit
  else
    let (c, n) := decodeAt inp p
    if c == '∀' then advance n; parseForall
    else if c == 'λ' then advance n; parseFun exp
    else if b != 0 && isIdFirst c then
      let e := scanName inp p
      match substr inp p e with
      | "fun" => advance 3; parseFun exp
      | "forall" => advance 6; parseForall
      | "let" => advance 3; parseLet false exp
      | "have" => advance 4; parseLet true exp
      | "proj" => advance 4; parseProj
      | "Prop" => advance 4; return mkSort .zero
      | "Sort" => let ls ← parseLevelsOpt e; return mkSort (ls.headD .zero)
      | "Type" => let ls ← parseLevelsOpt e; return mkSort (mkLevelSucc (ls.headD .zero))
      | "cases" => let ls ← parseLevelsOpt e; parseCases ls
      | "if_let" => let ls ← parseLevelsOpt e; parseIfLet ls
      | _ =>
        let n := mkNameOf inp p e
        setPos (skipWs inp e)
        let s ← get
        if let some i := s.names[n]? then return mkBVar (s.stack.size - 1 - i)
        if let some decl := s.lctxs[0]!.findFromUserName? n then return decl.toExpr
        errAt p m!"unknown local `{n}` (use `@{n}` for constants)"
    else if b == 0 then err "unexpected end of input"
    else err m!"unexpected character `{c}`"

partial def parseApp : M Expr := do
  advance 1
  let d ← depth
  let headIsMeta := (← peek) == 36
  let f ← parseTerm none
  let mut args := #[]
  while (← peek) != 41 do
    if (← peek) == 0 then err "expected `)`"
    let argsSoFar := args
    let exp : M Expr := do
      let fty ← whnfAt d (← inferAt d (mkAppN f argsSoFar))
      let .forallE _ dom _ _ := fty | err "function expected"
      return dom
    args := args.push (← parseTerm (some exp))
  advance 1
  -- meta-lets whose value is a `fun` are beta-reduced when applied
  return if headIsMeta && f.isLambda then f.beta args else mkAppN f args

partial def parseConst : M Expr := do
  let inp := (← read).input
  let p := (← getPos) + 1
  let e := scanName inp p
  if e == p then err "expected constant name after `@`"
  let n := mkNameOf inp p e
  let ls ← parseLevelsOpt e
  let some ci := (← getEnv).find? n | errAt p m!"unknown constant `{n}`"
  unless ci.levelParams.length == ls.length do
    errAt p m!"constant `{n}` expects {ci.levelParams.length} universe levels, got {ls.length}"
  return .const n ls

partial def parseMeta (exp : Exp) : M Expr := do
  let inp := (← read).input
  let p := (← getPos) + 1
  let e := scanName inp p
  if e == p then err "expected name after `$`"
  let n := mkNameOf inp p e
  setPos (skipWs inp e)
  if let some (v, dv, id) := (← get).metas[n]? then
    let d ← depth
    if !v.hasLooseBVars || d == dv then return v
    if let some c := (← get).metaCopies[(id, d)]? then return c
    let c := v.liftLooseBVars 0 (d - dv)
    modify fun s => { s with metaCopies := s.metaCopies.insert (id, d) c }
    return c
  if let some v := (← read).globalMetas.find? n then return v
  errAt p m!"unknown meta-let `${n}`"

partial def parseHole (exp : Exp) : M Expr := do
  let p ← getPos
  advance 1
  if (← peek) == 40 then return ← parseTacHole p exp
  if (← peek) == 91 then return ← parseInstHole p exp
  let name ← readBinderName
  let ty ←
    if (← nextIsTok ":") && !(← nextIsTok ":=") then
      advance 1; parseTerm none
    else match exp with
      | some e => e
      | none => errAt p "cannot infer the type of this hole, use `?h : T`"
  mkHole name ty

/-- `?(tac) [: T]`: a hole that is solved right away by running the tactic `tac`. The tactic
text extends to the matching `)` (parentheses in strings or comments are not special). -/
partial def parseTacHole (p : Nat) (exp : Exp) : M Expr := do
  let inp := (← read).input
  let start := (← getPos) + 1
  let mut i := start
  let mut lvl := 1
  while lvl > 0 do
    let b := byteAt inp i
    if b == 0 then errAt p "unterminated `?(…)`"
    if b == 40 then lvl := lvl + 1
    if b == 41 then lvl := lvl - 1
    i := i + 1
  let tac := substr inp start (i - 1)
  setPos (skipWs inp i)
  let ty ←
    if (← nextIsTok ":") && !(← nextIsTok ":=") then
      advance 1; parseTerm none
    else match exp with
      | some e => e
      | none => errAt p "cannot infer the type of this hole, use `?(tac) : T`"
  let some runTac := (← read).runTac? | errAt p "`?(tac)` is not supported here"
  let off := (← read).srcOffset + start
  let d ← depth
  let v ← withAt d fun xs => do
    let mvar ← mkFreshExprMVar (ty.instantiateRev xs)
    runTac mvar.mvarId! tac off
    let v ← instantiateMVars mvar
    if v.hasExprMVar then throwError "`?({tac})` did not close the goal{indentExpr v}"
    return v.abstract xs
  return v

/-- `?[] [: T]`: an instance, found by typeclass resolution right away. -/
partial def parseInstHole (p : Nat) (exp : Exp) : M Expr := do
  advance 1
  expectTok "]"
  let ty ←
    if (← nextIsTok ":") && !(← nextIsTok ":=") then
      advance 1; parseTerm none
    else match exp with
      | some e => e
      | none => errAt p "cannot infer the type of this instance, use `?[] : T`"
  let d ← depth
  withAt d fun xs => do
    let inst ← synthInstance (ty.instantiateRev xs)
    return (← instantiateMVars inst).abstract xs

partial def parseStrLit : M Expr := do
  let inp := (← read).input
  let mut i := (← getPos) + 1
  let mut s := ""
  repeat
    let b := byteAt inp i
    if b == 0 then err "unterminated string literal"
    if b == 34 then break
    if b == 92 then
      let c := byteAt inp (i+1)
      if c == 110 then s := s.push '\n'; i := i + 2
      else if c == 116 then s := s.push '\t'; i := i + 2
      else if c == 120 then -- \xHH
        let h := substr inp (i+2) (i+4)
        s := s.push (Char.ofNat (hexVal h)); i := i + 4
      else if c == 117 then -- \u{…}
        let mut j := i + 3
        while byteAt inp j != 125 && byteAt inp j != 0 do j := j + 1
        s := s.push (Char.ofNat (hexVal (substr inp (i+3) j))); i := j + 1
      else s := s.push (Char.ofNat c.toNat); i := i + 2
    else
      let (c, n) := decodeAt inp i
      s := s.push c; i := i + n
  setPos (skipWs inp (i+1))
  return mkStrLit s
where
  hexVal (s : String) : Nat := s.foldl (fun n c =>
    n * 16 + (if c.isDigit then c.toNat - 48 else if c ≥ 'a' then c.toNat - 87 else c.toNat - 55)) 0

/-- Parse binder groups up to (and including) the token `term`, pushing them on the stack. -/
partial def parseBinders (term : String) : M Nat := do
  let mut n := 0
  repeat
    if (← nextIsTok term) then advance term.utf8ByteSize; break
    let inp := (← read).input
    let p ← getPos
    let b := byteAt inp p
    let (c, cl) := decodeAt inp p
    let (bi, close) ←
      if b == 40 then pure (BinderInfo.default, ")")
      else if b == 123 then pure (BinderInfo.implicit, "}")
      else if b == 91 then pure (BinderInfo.instImplicit, "]")
      else if c == '⦃' then pure (BinderInfo.strictImplicit, "⦄")
      else
        -- single binder `x : T`
        let name ← readBinderName
        expectTok ":"
        let ty ← parseTerm none
        pushBinder { name, type := ty }
        n := n + 1
        continue
    if n > 0 && close == "" then err "unreachable"
    advance (if b == 40 || b == 123 || b == 91 then 1 else cl)
    let mut names := #[]
    while !(← nextIsTok ":") do names := names.push (← readBinderName)
    if names.isEmpty then err "expected binder name"
    advance 1
    let ty ← parseTerm none
    expectTok close
    for i in [0:names.size] do
      pushBinder { name := names[i]!, type := ty.liftLooseBVars 0 i, bi }
    n := n + names.size
  return n

partial def parseFun (exp : Exp) : M Expr := do
  let d ← depth
  let n ← parseBinders "=>"
  let bodyExp := exp.map fun ex => do
    let mut t ← ex
    for i in [0:n] do
      unless t.isForall do t ← whnfAt (d+i) t
      let .forallE _ _ b _ := t | err "fun: expected type is not a function type"
      t := b
    return t
  let body ← parseTerm bodyExp
  return mkLambdas (← popBinders n) body

partial def parseForall : M Expr := do
  let n ← parseBinders ","
  let body ← parseTerm none
  return mkForalls (← popBinders n) body

/-- `let $m := v; body` (after `let $`) -/
partial def parseMetaLet (exp : Exp) : M Expr := do
  let inp := (← read).input
  let p := (← getPos) + 1
  let e := scanName inp p
  if e == p then err "expected name after `$`"
  let n := mkNameOf inp p e
  setPos (skipWs inp e)
  expectTok ":="
  let v ← parseTerm none
  expectTok ";"
  let d ← depth
  let old := (← get).metas[n]?
  modify fun s => { s with metas := s.metas.insert n (v, d, s.nextMetaId), nextMetaId := s.nextMetaId + 1 }
  let body ← parseTerm exp
  modify fun s => { s with metas := match old with
    | some o => s.metas.insert n o
    | none => s.metas.erase n }
  return body

partial def parseLet (nondep : Bool) (exp : Exp) : M Expr := do
  if !nondep && (← peek) == 36 then return ← parseMetaLet exp
  let name ← readBinderName
  if (← nextIsTok ":=") then err "`let`/`have` needs a type: `let x : T := v; b`"
  expectTok ":"
  let ty ← parseTerm none
  expectTok ":="
  let val ← parseTerm (some (pure ty))
  expectTok ";"
  pushBinder { name, type := ty, value? := val, nondep }
  let body ← parseTerm (exp.map fun ex => return (← ex).liftLooseBVars 0 1)
  discard popBinder
  return .letE name ty val body nondep

partial def parseProj : M Expr := do
  unless (← peek) == 64 do err "expected `@StructName`"
  let inp := (← read).input
  let p := (← getPos) + 1
  let e := scanName inp p
  let n := mkNameOf inp p e
  setPos (skipWs inp e)
  let i ← readNat
  let t ← parseTerm none
  return .proj n i t

/-- Parse `t : T motive M [with h]` of `cases`/`if_let`: the major premise, its type, the motive
and the optional hypothesis name. Returns the major premise, its info, the name and the motive
applied to the motive binders (relative to the current depth plus the motive binders). -/
partial def parseClauses : M (Expr × MajorInfo × Option Name × Expr) := do
  let major ← parseTerm none
  expectTok ":"
  let ty ← parseTerm none
  let mi ← majorInfo ty
  unless (← nextIsKw "motive") do err "expected `motive`"
  advance 6
  let motive ← parseTerm none
  let nb := mi.motiveBinders.size
  let body := (mkAppN (motive.liftLooseBVars 0 nb) ((Array.range nb).reverse.map mkBVar)).headBeta
  let mut h? := none
  if (← nextIsKw "with") then
    advance 4
    h? := some (← readBinderName)
  return (major, mi, h?, body)

partial def parseCases (ls : List Level) : M Expr := do
  let (major, mi, h?, T) ← parseClauses
  buildCases major mi h? T ls

partial def buildCases (major : Expr) (mi : MajorInfo) (h? : Option Name) (T : Expr)
    (ls : List Level) : M Expr := do
  let nb := mi.motiveBinders.size
  let ni := nb - 1
  for b in mi.motiveBinders do pushBinder b
  let motiveBody ← match h? with
    | none => pure T
    | some h =>
      let lhs ← ctorIdxApp mi mi.params mi.idxs major
      let rhs ← ctorIdxApp mi (mi.params.map (·.liftLooseBVars 0 nb))
        ((Array.range ni).reverse.map (mkBVar ∘ (· + 1))) (mkBVar 0)
      let hyp := mkApp3 (.const ``Eq [1]) natTy (lhs.liftLooseBVars 0 nb) rhs
      pure (Expr.forallE h hyp (T.liftLooseBVars 0 1) .default)
  let motive := mkLambdas (← popBinders nb) motiveBody
  let casesOnName := mkCasesOnName mi.ind.name
  let casesInfo ← getConstInfo casesOnName
  let lvls ← casesOnLevels mi casesInfo ls
  let headArgs := mi.params ++ #[motive] ++ mi.idxs ++ #[major]
  let head := mkAppN (.const casesOnName lvls) headArgs
  let mut cty := instForall (casesInfo.type.instantiateLevelParams casesInfo.levelParams lvls) headArgs
  let nc := mi.ind.ctors.length
  let mut minorTys := #[]
  for j in [0:nc] do
    let .forallE _ dom body _ := cty | err "cases: unexpected casesOn type"
    minorTys := minorTys.push (dom.lowerLooseBVars j j)
    cty := body
  -- alternatives
  expectTok "{"
  let mut minors : Array (Option Expr) := Array.replicate nc none
  if (← peek) == 124 then advance 1
  repeat
    if (← peek) == 125 then advance 1; break
    let p ← getPos
    let ctorName ← if (← peek) == 64 then advance 1; readBinderName else readBinderName
    let ctor ← resolveCtor mi.ind ctorName
    let mut fieldNames := #[]
    while !(← nextIsTok "=>") do fieldNames := fieldNames.push (← readBinderName)
    advance 2
    unless fieldNames.size == ctor.numFields do
      errAt p m!"constructor `{ctor.name}` has {ctor.numFields} fields, got {fieldNames.size} names"
    let mut t := minorTys[ctor.cidx]!
    for fn in fieldNames do
      let .forallE _ dom body _ := t | errAt p "cases: unexpected minor premise type"
      pushBinder { name := fn, type := dom }
      t := body
    t := t.headBeta
    let mut nh := 0
    if let some h := h? then
      let .forallE _ _ body _ := t | errAt p "cases: unexpected minor premise type"
      let nf := fieldNames.size
      let lhs ← ctorIdxApp mi mi.params mi.idxs major
      let hyp := mkApp3 (.const ``Eq [1]) natTy (lhs.liftLooseBVars 0 nf) (mkNatLit ctor.cidx)
      pushBinder { name := h, type := hyp }
      t := body
      nh := 1
    let body ← parseTerm (some (pure t))
    let alt := mkLambdas (← popBinders (fieldNames.size + nh)) body
    if minors[ctor.cidx]!.isSome then errAt p m!"duplicate alternative for `{ctor.name}`"
    minors := minors.set! ctor.cidx (some alt)
    if (← peek) == 124 then advance 1
  let mut ms := #[]
  for j in [0:nc] do
    let some m := minors[j]! | err m!"cases: missing alternative for `{mi.ind.ctors[j]!}`"
    ms := ms.push m
  let e := mkAppN head ms
  match h? with
  | none => return e
  | some _ =>
    let lhs ← ctorIdxApp mi mi.params mi.idxs major
    return mkApp e (mkApp2 (.const ``Eq.refl [1]) natTy lhs)

partial def parseIfLet (ls : List Level) : M Expr := do
  let ctorName ← if (← peek) == 64 then advance 1; readBinderName else readBinderName
  let mut fieldNames := #[]
  while !(← nextIsTok ":=") do fieldNames := fieldNames.push (← readBinderName)
  advance 2
  let (major, mi, h?, T) ← parseClauses
  let h := h?.getD .anonymous
  let ctor ← resolveCtor mi.ind ctorName
  unless fieldNames.size == ctor.numFields do
    err m!"constructor `{ctor.name}` has {ctor.numFields} fields, got {fieldNames.size} names"
  let nb := mi.motiveBinders.size
  let ni := nb - 1
  for b in mi.motiveBinders do pushBinder b
  let k := ctor.cidx
  -- motive' is ys => ((ctorIdx y ≠ k → T) → T)
  let ci ← ctorIdxApp mi (mi.params.map (·.liftLooseBVars 0 nb))
    ((Array.range ni).reverse.map (mkBVar ∘ (· + 1))) (mkBVar 0)
  let ne := mkApp3 (.const ``Ne [1]) natTy ci (mkNatLit k)
  let kTy := Expr.forallE `h ne (T.liftLooseBVars 0 1) .default
  let motiveBody := Expr.forallE `k kTy (T.liftLooseBVars 0 1) .default
  let motive := mkLambdas (← popBinders nb) motiveBody
  let casesOnName := mkCasesOnName mi.ind.name
  let casesInfo ← getConstInfo casesOnName
  let lvls ← casesOnLevels mi casesInfo ls
  let headArgs := mi.params ++ #[motive] ++ mi.idxs ++ #[major]
  let head := mkAppN (.const casesOnName lvls) headArgs
  let mut cty := instForall (casesInfo.type.instantiateLevelParams casesInfo.levelParams lvls) headArgs
  let nc := mi.ind.ctors.length
  let mut minorTys := #[]
  for j in [0:nc] do
    let .forallE _ dom body _ := cty | err "if_let: unexpected casesOn type"
    minorTys := minorTys.push (dom.lowerLooseBVars j j)
    cty := body
  -- then-branch
  expectTok "then"
  let mut t := minorTys[k]!
  for fn in fieldNames do
    let .forallE _ dom body _ := t | err "if_let: unexpected minor premise type"
    pushBinder { name := fn, type := dom }
    t := body
  let .forallE _ kDom tBody _ := t.headBeta | err "if_let: unexpected minor premise type"
  pushBinder { name := (Name.mkSimple "k✝"), type := kDom }
  let a ← parseTerm (some (pure tBody))
  let thenAlt := mkLambdas (← popBinders (fieldNames.size + 1)) a
  -- else-branch
  expectTok "else"
  let lhs ← ctorIdxApp mi mi.params mi.idxs major
  let hTy := mkApp3 (.const ``Ne [1]) natTy lhs (mkNatLit k)
  let Tx := T.instantiateRev (mi.idxs.push major)
  pushBinder { name := h, type := hTy }
  let b ← parseTerm (some (pure (Tx.liftLooseBVars 0 1)))
  let elseFn := mkLambdas (← popBinders 1) b
  -- other alternatives: fun fields kont => kont (proof that j ≠ k)
  let mut ms := #[]
  for j in [0:nc] do
    if j == k then ms := ms.push thenAlt; continue
    let mut mt := minorTys[j]!
    let mut bs := #[]
    for _ in [0:(← getConstInfoCtor mi.ind.ctors[j]!).numFields] do
      let .forallE n dom body bi := mt | err "if_let: unexpected minor premise type"
      bs := bs.push { name := n, type := dom, bi : Binder }
      mt := body
    let .forallE n kDom _ _ := mt.headBeta | err "if_let: unexpected minor premise type"
    bs := bs.push { name := n, type := kDom }
    let proof := mkApp3 (.const ``Nat.ne_of_beq_eq_false []) (mkRawNatLit j) (mkRawNatLit k)
      (mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.false []))
    ms := ms.push (mkLambdas bs (mkApp (mkBVar 0) proof))
  return mkApp (mkAppN head ms) elseFn

end

/-! ## Entry point -/

structure Result where
  expr : Expr
  holes : Array MVarId

/-- Parse `input` into an `Expr` (no type inference, except for holes without a type).

With `check := true`, the result is checked with the kernel. If that fails, the input is parsed
again, recording source positions, and checked once more bottom-up (`locateError`), so that the
error is reported at the innermost ill-typed subterm. -/
def parse (input : String) (srcOffset : Nat := 0) (expectedType? : Option Expr := none)
    (allowHoles := true) (globalMetas : NameMap Expr := {}) (prep : Expr → MetaM Expr := pure)
    (runTac? : Option (MVarId → String → Nat → MetaM Unit) := none) (check := false) :
    MetaM Result := do
  let inp := input.toUTF8
  let run (record : Bool) : MetaM (Expr × State) := do
    let posRef ← IO.mkRef (skipWs inp 0)
    let ctx : Ctx :=
      { input := inp, posRef, srcOffset, allowHoles, globalMetas, prep, runTac?, record }
    let st : State := { lctxs := #[← getLCtx], linsts := #[← getLocalInstances] }
    let go : M Expr := do
      let e ← parseTerm (expectedType?.map pure)
      unless (← peek) == 0 && (← getPos) ≥ inp.size do err "unexpected input after term"
      return e
    (go.run ctx).run st
  let (e, s) ← run false
  if check then
    try kernelCheck e s.holeMVars
    catch ex =>
      -- parse again, recording source positions, and locate the error
      let (e', s') ← run true
      locateError srcOffset s'.positions e' (skipWs inp 0)
      throwError "raw: the term is not type correct:{indentD ex.toMessageData}"
  return { expr := e, holes := s.holes }

end RawLean
