/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
/-
Raw Lean delaborator: prints an `Expr` in the raw format.

Closed subterms that occur more than once are bound by top-level meta-lets (`$name := …;`), so
the output is linear in the size of the expression DAG (as far as closed subterms go).
-/
import RawLean.Parser

open Lean Meta

namespace RawLean.Delab

def keywords : Std.HashSet String := Std.HashSet.ofList
  ["fun", "forall", "let", "have", "proj", "Sort", "Type", "Prop", "cases", "if_let",
   "as", "with", "return", "then", "else", "_"]

def isIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isIdFirst c && cs.all isIdRest

def componentToRaw (s : String) : String :=
  if isIdent s then s else "«" ++ s ++ "»"

def nameToRaw : Name → String
  | .anonymous => "«»"
  | .str .anonymous s => componentToRaw s
  | .str p s => nameToRaw p ++ "." ++ componentToRaw s
  | .num .anonymous n => "«" ++ toString n ++ "»"
  | .num p n => nameToRaw p ++ "." ++ toString n

/-- A local name; keywords must be quoted since they are only recognized unquoted. -/
def localToRaw (n : Name) : String :=
  match n with
  | .str .anonymous s => if keywords.contains s then "«" ++ s ++ "»" else componentToRaw s
  | _ => nameToRaw n

partial def levelToRaw (l : Level) : String :=
  match l.toNat with
  | some n => toString n
  | none =>
    let k := l.getOffset
    let base := match l.getLevelOffset with
      | .param n => nameToRaw n
      | .max a b => "(max " ++ levelToRaw a ++ " " ++ levelToRaw b ++ ")"
      | .imax a b => "(imax " ++ levelToRaw a ++ " " ++ levelToRaw b ++ ")"
      | .mvar _ => "?u"
      | _ => "0"
    if k == 0 then base else base ++ "+" ++ toString k

def strLitToRaw (s : String) : String := Id.run do
  let mut r := "\""
  for c in s.toList do
    if c == '"' then r := r ++ "\\\""
    else if c == '\\' then r := r ++ "\\\\"
    else if c == '\n' then r := r ++ "\\n"
    else if c == '\t' then r := r ++ "\\t"
    else if c.toNat < 32 then r := r ++ "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}"
    else r := r.push c
  return r ++ "\""

/-! ## Common subexpression detection -/

def isAtomic : Expr → Bool
  | .bvar .. | .fvar .. | .mvar .. | .sort .. | .const .. | .lit .. => true
  | _ => false

/-! ## Sharing modulo literals

Closed subterms that only differ in their natural number literals (e.g. Mathlib numerals
`OfNat.ofNat ℝ 865 (instOfNatAtLeastTwo 865 … 864 … 863 …)`) are bound by a parametric meta-let
`let $ofNat := fun (n n_1 n_2 : @Nat) => …;` and printed as `($ofNat 865 864 863)`. Literal
positions that are equal in all uses share a parameter; positions that are constant stay literal.
-/

def litMarker : Expr := .const `_raw_lit []

/-- Replace the natural number literals in `e` by `litMarker` (in a fixed traversal order),
returning the skeleton, the literals and the number of non-literal nodes. Fails if `e` has more
than `budget` nodes or no literals. -/
def abstractLits (e : Expr) (budget := 200) : Option (Expr × Array Nat × Nat) :=
  match (go e).run (#[], budget) with
  | some (e', ls, n) => if ls.isEmpty then none else some (e', ls, budget - n - ls.size)
  | none => none
where
  go (e : Expr) : StateT (Array Nat × Nat) Option Expr := do
    let (ls, n) ← get
    if n == 0 then failure
    set (ls, n - 1)
    match e with
    | .lit (.natVal v) => modify (fun (ls, n) => (ls.push v, n)); return litMarker
    | .app f a => return .app (← go f) (← go a)
    | .lam x t b bi => return .lam x (← go t) (← go b) bi
    | .forallE x t b bi => return .forallE x (← go t) (← go b) bi
    | .letE x t v b nd => return .letE x (← go t) (← go v) (← go b) nd
    | .proj s i e => return .proj s i (← go e)
    | e => return e

/-- A literal position of a pattern: a constant literal or a parameter index. -/
inductive LitPos where
  | const (v : Nat)
  | param (p : Nat)
  deriving Inhabited, BEq

/-- Inverse of `abstractLits`: fill the markers, either with a literal (`.inl v`) or with
parameter `p` (`.inr p`) of `np` parameters bound outside of `sk`. -/
def fillLits (sk : Expr) (pos : Array LitPos) (np : Nat) : Expr :=
  (go sk 0).run' 0
where
  go (e : Expr) (d : Nat) : StateM Nat Expr := do
    match e with
    | .const `_raw_lit [] =>
      let i ← modifyGet fun i => (i, i+1)
      match pos[i]! with
      | .const v => return mkRawNatLit v
      | .param p => return mkBVar (d + np - 1 - p)
    | .app f a => return .app (← go f d) (← go a d)
    | .lam x t b bi => return .lam x (← go t d) (← go b (d+1)) bi
    | .forallE x t b bi => return .forallE x (← go t d) (← go b (d+1)) bi
    | .letE x t v b nd => return .letE x (← go t d) (← go v d) (← go b (d+1)) nd
    | .proj s i e => return .proj s i (← go e d)
    | e => return e

/-- A parametric sharing pattern. -/
structure LitPattern where
  pos : Array LitPos
  nparams : Nat

def mkLitPattern (vs : Array (Array Nat)) : LitPattern := Id.run do
  let len := vs[0]!.size
  let col (i : Nat) : Array Nat := vs.map (·[i]!)
  let mut pos : Array LitPos := #[]
  let mut np := 0
  for i in [0:len] do
    let c := col i
    if c.all (· == c[0]!) then
      pos := pos.push (.const c[0]!)
    else
      match (List.range i).find? (fun j => col j == c) with
      | some j => pos := pos.push pos[j]!
      | none => pos := pos.push (.param np); np := np + 1
  return { pos, nparams := np }

/-! ## Locally nameless traversal

Both the counting and the printing pass instantiate binder bodies with *level markers*: free
variables `_raw_lvl.k` standing for the binder at de Bruijn level `k`. This way, an open subterm
like `instHAdd R inst` is the same `Expr` at every depth below the binders of `R` and `inst`, and
can be shared by a meta-let placed right after the innermost binder it mentions (its *home*).
-/

def markerPrefix : Name := `_raw_lvl

def mkMarker (k : Nat) : Expr := .fvar ⟨.num markerPrefix k⟩

def markerLevel? : Expr → Option Nat
  | .fvar ⟨.num p k⟩ => if p == markerPrefix then some k else none
  | _ => none

/-- The innermost (highest) binder level mentioned by `e`, if any. -/
def homeLevel? (e : Expr) : Option Nat := Id.run do
  if !e.hasFVar then return none
  let mut r : Option Nat := none
  for x in (Lean.collectFVars {} e).fvarIds do
    if let some k := markerLevel? (.fvar x) then
      r := some (max k (r.getD 0))
  return r

structure CountState where
  counts : Std.HashMap Expr Nat := {}
  /-- literal vectors per skeleton -/
  skeletons : Std.HashMap Expr (Std.HashSet (Array Nat)) := {}

/-- Count occurrences of subterms (with binder bodies instantiated by level markers; `d` is the
current level). Repeated subterms are only descended into once. Also records the literal
skeletons of small subterms. -/
partial def countOcc (e : Expr) (d : Nat) : StateM CountState Unit := do
  if isAtomic e then return
  let c := (← get).counts.getD e 0
  modify fun s => { s with counts := s.counts.insert e (c+1) }
  if c > 0 then return
  if let some (sk, ls, nodes) := abstractLits e then
    -- only for skeletons that mention no binder: open ones differ per binder level, so they
    -- would rarely be reused, and their bodies could not use other patterns
    if nodes ≥ 4 && (homeLevel? sk).isNone then
      let vs := ((← get).skeletons.getD sk {}).insert ls
      modify fun s => { s with skeletons := s.skeletons.insert sk vs }
  match e with
  | .app f a => countOcc f d; countOcc a d
  | .lam _ t b _ | .forallE _ t b _ => countOcc t d; countOcc (b.instantiate1 (mkMarker d)) (d+1)
  | .letE _ t v b _ =>
    countOcc t d; countOcc v d; countOcc (b.instantiate1 (mkMarker d)) (d+1)
  | .mdata _ e => countOcc e d
  | .proj _ _ e => countOcc e d
  | _ => return

/-! ## Printing -/

/-- Output of one scope: the top level, or the body of the binder at some level. Meta-lets whose
home is this scope are collected in `defOut` and printed before `out`. -/
structure Frame where
  out : String := ""
  defOut : String := ""
  defs : Std.HashMap Expr String := {}
  deriving Inhabited

structure PState where
  /-- `frames[0]` is the top level, `frames[k+1]` the body of the binder at level `k` -/
  frames : Array Frame := #[{}]
  /-- printed names of the binders, by level -/
  names : Array String := #[]
  /-- names currently in use (binder stack and local context) -/
  used : Std.HashMap String Nat := {}
  counts : Std.HashMap Expr Nat := {}
  defNames : Std.HashSet String := {}
  patterns : Std.HashMap Expr LitPattern := {}
  /-- total output size so far (approximately), for `maxBytes` -/
  size : Nat := 0
  /-- abort when the output exceeds this many bytes (0: unlimited) -/
  maxBytes : Nat := 0

abbrev PM := StateT PState MetaM

/-- Append `s` to the current frame. Text that was already emitted once and is only moved
(captured binder types, popped frames) is not `counted` again towards `maxBytes`. -/
def emit (s : String) (counted := true) : PM Unit := do
  modify fun st =>
    let fs := st.frames
    let i := fs.size - 1
    let f := fs[i]!
    let fs := fs.set! i {}
    { st with frames := fs.set! i { f with out := f.out ++ s },
              size := if counted then st.size + s.utf8ByteSize else st.size }
  let st ← get
  if st.maxBytes != 0 && st.size > st.maxBytes then
    throwError "raw delab: output exceeds {st.maxBytes} bytes"

def baseName (n : Name) : String :=
  let n := n.eraseMacroScopes
  match n with
  | .str _ s => if isIdent s && !keywords.contains s then s else "x"
  | _ => "x"

/-- Push a binder name (made unique), returning the level marker of the new binder. -/
def pushName (n : Name) : PM (String × Expr) := do
  let base := baseName n
  let st ← get
  let mut cand := base
  let mut i := 1
  while st.used.contains cand do
    cand := base ++ "_" ++ toString i
    i := i + 1
  modify fun st => { st with names := st.names.push cand, used := st.used.insert cand 1 }
  return (cand, mkMarker st.names.size)

def popName : PM Unit := modify fun st =>
  { st with used := st.used.erase st.names.back!, names := st.names.pop }

def pushFrame : PM Unit := modify fun st => { st with frames := st.frames.push {} }

/-- Pop the current frame, returning its text (meta-lets first). -/
def popFrame : PM String := do
  let st ← get
  let f := st.frames.back!
  set { st with frames := st.frames.pop }
  return f.defOut ++ f.out

/-- Run `act` and return the text it emits into the current frame (instead of emitting it).
Meta-lets it defines still go to their home frames. -/
def capture (act : PM Unit) : PM String := do
  let saved := (← get).frames.back!.out
  modify fun st => { st with frames := st.frames.modify (st.frames.size - 1) ({ · with out := "" }) }
  act
  let st ← get
  let i := st.frames.size - 1
  let text := st.frames[i]!.out
  set { st with frames := st.frames.modify i ({ · with out := saved }) }
  return text

def shareBase (e : Expr) : String :=
  match e.getAppFn with
  | .const n _ => match n with | .str _ s => if isIdent s then s else "s" | _ => "s"
  | .lam .. => "fn"
  | .forallE .. => "ty"
  | _ => "s"

def shareName (e : Expr) (base? : Option String := none) : PM String := do
  let base := base?.getD (shareBase e)
  let st ← get
  let mut cand := base
  let mut i := 1
  while st.defNames.contains cand do
    cand := base ++ "_" ++ toString i
    i := i + 1
  modify fun st => { st with defNames := st.defNames.insert cand }
  return cand

def isShared (e : Expr) : PM Bool := do
  if isAtomic e || e.hasLooseBVars then return false
  return (← get).counts.getD e 0 ≥ 2

mutual

partial def pr (e : Expr) : PM Unit := do
  if (← isShared e) then emit ("$" ++ (← defOf e)) else
  if !(← get).patterns.isEmpty && !isAtomic e && !e.hasLooseBVars then
    if let some (sk, ls, _) := abstractLits e then
      if let some pat := (← get).patterns[sk]? then
        if let some args := patArgs pat ls then
          let fn := (List.range pat.nparams).foldr (init := fillLits sk pat.pos pat.nparams)
            fun _ b => .lam `n (.const ``Nat []) b .default
          emit ("($" ++ (← defOf fn (base? := shareBase e)))
          for a in args do emit (" " ++ toString a)
          emit ")"
          return
  prCore e
where
  /-- the parameter values for literals `ls`, if they fit the pattern -/
  patArgs (pat : LitPattern) (ls : Array Nat) : Option (Array Nat) := Id.run do
    let mut args : Array (Option Nat) := Array.replicate pat.nparams none
    for i in [0:ls.size] do
      match pat.pos[i]! with
      | .const v => if v != ls[i]! then return none
      | .param p => match args[p]! with
        | some v => if v != ls[i]! then return none
        | none => args := args.set! p (some ls[i]!)
    return args.mapM id

/-- Return the meta-let name for the shared term `e`, emitting its definition in its home scope
if needed. -/
partial def defOf (e : Expr) (base? : Option String := none) : PM String := do
  let fi := match homeLevel? e with | some k => k + 1 | none => 0
  if let some n := (← get).frames[fi]!.defs[e]? then return n
  let name ← shareName e base?
  -- print the definition at its home: only the binders up to `fi` are visible
  let saved ← get
  modify fun st => { st with
    frames := (st.frames.extract 0 fi).push { (st.frames[fi]!) with out := "" }
    names := st.names.extract 0 fi }
  prCore e
  let st ← get
  let home := st.frames[fi]!
  let defText := "let $" ++ name ++ " := " ++ home.out ++ ";\n"
  let savedOut := saved.frames[fi]!.out
  let home : Frame :=
    { out := savedOut, defOut := home.defOut ++ defText, defs := home.defs.insert e name }
  set { st with
    frames := ((st.frames.extract 0 fi).push home) ++ saved.frames.extract (fi+1) saved.frames.size
    names := saved.names }
  return name

/-- Arguments that are binders are parenthesized for readability (`(t)` is just `t`). -/
partial def prArg (e : Expr) : PM Unit := do
  match e with
  | .lam .. | .forallE .. | .letE .. | .proj .. =>
    if (← isShared e) then pr e else emit "("; pr e; emit ")"
  | _ => pr e

/-- Print a `fun`/`∀`. Consecutive binders are grouped unless a meta-let has to be placed
between them. -/
partial def prBinder (isLam : Bool) (n : Name) (t b : Expr) (bi : BinderInfo) : PM Unit := do
  let (o, c) := match bi with
    | .default => ("(", ")") | .implicit => ("{", "}")
    | .instImplicit => ("[", "]") | .strictImplicit => ("⦃", "⦄")
  let kw := if isLam then "fun " else "∀ "
  emit kw
  emit o
  -- the type is printed before the name is pushed
  let tyStr ← capture (pr t)
  let (nm, x) ← pushName n
  emit (nm ++ " : "); emit tyStr (counted := false); emit c
  let body := b.instantiate1 x
  pushFrame
  pr body
  let st ← get
  let f := st.frames.back!
  set { st with frames := st.frames.pop }
  popName
  -- group with a directly following binder of the same kind if no meta-let sits in between
  let sameKind := match isLam, b with
    | true, .lam .. | false, .forallE .. => true
    | _, _ => false
  if f.defOut.isEmpty && sameKind && f.out.startsWith kw && !(← isShared body) then
    emit " "
    emit (f.out.drop kw.length).toString (counted := false)
  else
    emit (if isLam then " => " else ", ")
    emit (f.defOut ++ f.out) (counted := false)

partial def prCore (e : Expr) : PM Unit := do
  match e with
  | .bvar i => emit ("#" ++ toString i)
  | .fvar fid =>
    if let some k := markerLevel? e then
      let names := (← get).names
      if h : k < names.size then emit names[k] else throwError "raw delab: unbound level {k}"
    else
      let some decl := (← getLCtx).find? fid | throwError "raw delab: unknown free variable"
      emit (localToRaw decl.userName)
  | .mvar _ => prHole e
  | .sort l =>
    match l with
    | .zero => emit "Prop"
    | .succ .zero => emit "Type"
    | .succ l => emit ("Type.{" ++ levelToRaw l ++ "}")
    | l => emit ("Sort.{" ++ levelToRaw l ++ "}")
  | .const n ls =>
    emit ("@" ++ nameToRaw n)
    unless ls.isEmpty do
      emit (".{" ++ ", ".intercalate (ls.map levelToRaw) ++ "}")
  | .lit (.natVal n) => emit (toString n)
  | .lit (.strVal s) => emit (strLitToRaw s)
  | .mdata _ e => pr e
  | .proj s i e =>
    emit ("proj @" ++ nameToRaw s ++ " " ++ toString i ++ " ")
    pr e
  | .app .. =>
    if e.getAppFn.isMVar then return ← prHole e
    -- find the longest shared proper prefix of the application spine
    let mut f := e.appFn!
    let mut nargs := 1
    while f.isApp && !(← isShared f) do
      f := f.appFn!
      nargs := nargs + 1
    let args := e.getBoundedAppArgs nargs
    emit "("
    -- a shared `fun` in head position would be beta-reduced by the parser
    if f.isLambda then emit "("; prCore f; emit ")" else pr f
    for a in args do
      emit " "
      prArg a
    emit ")"
  | .lam n t b bi => prBinder true n t b bi
  | .forallE n t b bi => prBinder false n t b bi
  | .letE n t v b nondep =>
    emit (if nondep then "have " else "let ")
    let tStr ← capture (pr t)
    let vStr ← capture (pr v)
    let (nm, x) ← pushName n
    emit (nm ++ " : "); emit tStr (counted := false)
    emit " := "; emit vStr (counted := false); emit "; "
    pushFrame
    pr (b.instantiate1 x)
    let bStr ← popFrame
    popName
    emit bStr (counted := false)

/-- Print an unassigned metavariable `?m`, or `?m a₁ … aₙ` as built by `elimMVarDeps` under
binders, as a typed hole. A delayed-assigned `?m` is named after its pending goal. -/
partial def prHole (e : Expr) : PM Unit := do
  let .mvar m := e.getAppFn | unreachable!
  let goal := match (← getDelayedMVarAssignment? m) with
    | some d => d.mvarIdPending
    | none => m
  let userName := (← goal.getDecl).userName
  let ty ← instantiateForall (← instantiateMVars (← m.getDecl).type) e.getAppArgs
  let nm := if userName.isAnonymous || userName.hasMacroScopes then "_" else localToRaw userName
  emit ("(?" ++ nm ++ " : ")
  pr ty
  emit ")"

end

/-- Replace the constants that are in the current environment but not in `oldEnv` (e.g.
matchers and abstracted proofs created while elaborating a term) by their values, so that the
term only mentions constants that exist independently of that elaboration. Applications of
such constants are beta-reduced. -/
partial def inlineNewConsts (oldEnv : Environment) (e : Expr) : CoreM Expr := do
  let cache ← IO.mkRef ({} : Std.HashMap Expr Expr)
  go cache e
where
  go (cache : IO.Ref (Std.HashMap Expr Expr)) (e : Expr) : CoreM Expr := do
    let env ← getEnv
    let isNew (n : Name) := !oldEnv.contains n && env.contains n
    if (e.find? fun | .const n _ => isNew n | _ => false).isNone then return e
    -- `pre`, so that the head constant is not replaced before its application is seen
    Core.transform e (pre := fun e => do
      let c@(.const n ls) := e.getAppFn | return .continue
      unless isNew n do return .continue
      let v ← match (← cache.get)[c]? with
        | some v => pure v
        | none =>
          let ci ← getConstInfo n
          let some v := ci.value? (allowOpaque := true)
            | throwError "raw delab: cannot inline auxiliary declaration `{n}`"
          let v ← go cache (v.instantiateLevelParams ci.levelParams ls)
          cache.modify (·.insert c v)
          pure v
      return .done (betaArgs v (← e.getAppArgs.mapM (go cache))))
  /-- `v a₁ … aₙ`, beta-reducing where an argument lands in head position. -/
  betaArgs (v : Expr) (args : Array Expr) : Expr := Id.run do
    let mut b := v
    let mut k := 0
    while k < args.size do
      let .lam _ _ b' _ := b | break
      b := b'
      k := k + 1
    return mkAppN (b.instantiateBetaRevRange 0 k args) (args.extract k args.size)

/-- Remove all `mdata` nodes (raw syntax has no metadata). -/
partial def stripMData (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ b => some (stripMData b)
    | _ => none

/-- Print `e` in raw syntax. With `share := true`, repeated subterms become meta-lets, placed
after the innermost binder they mention. -/
def exprToRaw (e : Expr) (share := true) (maxBytes := 0) (litPatterns := true) : MetaM String := do
  let e := stripMData e
  let cs := if share then (countOcc e 0 |>.run {}).2 else {}
  let counts := cs.counts
  let mut patterns := {}
  for (sk, vs) in cs.skeletons do
    if litPatterns && vs.size ≥ 2 then patterns := patterns.insert sk (mkLitPattern vs.toArray)
  let mut used : Std.HashMap String Nat := {}
  for decl in (← getLCtx) do
    used := used.insert (localToRaw decl.userName) 1
  let ((), st) ← (pr e).run { counts, used, maxBytes, patterns }
  let f := st.frames[0]!
  return f.defOut ++ f.out

end RawLean.Delab
