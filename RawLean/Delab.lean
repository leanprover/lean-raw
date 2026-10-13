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

structure CountState where
  counts : Std.HashMap Expr Nat := {}
  visitedOpen : Std.HashSet Expr := {}
  /-- literal vectors per skeleton -/
  skeletons : Std.HashMap Expr (Std.HashSet (Array Nat)) := {}

/-- Count occurrences of closed subterms. Open subterms are visited only once (by structural
equality), which keeps this linear in the DAG size; closed terms below a repeated open term then
count once. Also records the literal skeletons of small closed terms. -/
partial def countOcc (e : Expr) : StateM CountState Unit := do
  if isAtomic e then return
  if !e.hasLooseBVars then
    let c := (← get).counts.getD e 0
    modify fun s => { s with counts := s.counts.insert e (c+1) }
    if c > 0 then return
    if let some (sk, ls, nodes) := abstractLits e then
      if nodes ≥ 4 then
        let vs := ((← get).skeletons.getD sk {}).insert ls
        modify fun s => { s with skeletons := s.skeletons.insert sk vs }
  else
    if (← get).visitedOpen.contains e then return
    modify fun s => { s with visitedOpen := s.visitedOpen.insert e }
  match e with
  | .app f a => countOcc f; countOcc a
  | .lam _ t b _ | .forallE _ t b _ => countOcc t; countOcc b
  | .letE _ t v b _ => countOcc t; countOcc v; countOcc b
  | .mdata _ e => countOcc e
  | .proj _ _ e => countOcc e
  | _ => return

/-! ## Printing -/

structure PState where
  out : String := ""
  /-- printed names of the binder stack -/
  names : Array String := #[]
  /-- names currently in use (binder stack and local context) -/
  used : Std.HashMap String Nat := {}
  counts : Std.HashMap Expr Nat := {}
  defs : Std.HashMap Expr String := {}
  defOut : String := ""
  defNames : Std.HashSet String := {}
  patterns : Std.HashMap Expr LitPattern := {}
  /-- abort when the output exceeds this many bytes (0: unlimited) -/
  maxBytes : Nat := 0

abbrev PM := StateT PState MetaM

def emit (s : String) : PM Unit := do
  modify fun st => { st with out := st.out ++ s }
  let st ← get
  if st.maxBytes != 0 && st.out.utf8ByteSize + st.defOut.utf8ByteSize > st.maxBytes then
    throwError "raw delab: output exceeds {st.maxBytes} bytes (open shared subterms?)"

def baseName (n : Name) : String :=
  let n := n.eraseMacroScopes
  match n with
  | .str _ s => if isIdent s && !keywords.contains s then s else "x"
  | _ => "x"

def pushName (n : Name) : PM String := do
  let base := baseName n
  let st ← get
  let mut cand := base
  let mut i := 1
  while st.used.contains cand do
    cand := base ++ "_" ++ toString i
    i := i + 1
  modify fun st => { st with names := st.names.push cand, used := st.used.insert cand 1 }
  return cand

def popName : PM Unit := modify fun st =>
  { st with used := st.used.erase st.names.back!, names := st.names.pop }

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

/-- Return the meta-let name for the shared closed term `e`, emitting its definition if needed. -/
partial def defOf (e : Expr) (base? : Option String := none) : PM String := do
  if let some n := (← get).defs[e]? then return n
  let name ← shareName e base?
  let saved ← get
  modify fun st => { st with out := "", names := #[] }
  prCore e
  let body := (← get).out
  modify fun st => { st with
    out := saved.out, names := saved.names,
    defs := st.defs.insert e name,
    defOut := st.defOut ++ "let $" ++ name ++ " := " ++ body ++ ";\n" }
  return name

/-- Arguments that are binders are parenthesized for readability (`(t)` is just `t`). -/
partial def prArg (e : Expr) : PM Unit := do
  match e with
  | .lam .. | .forallE .. | .letE .. | .proj .. =>
    if (← isShared e) then pr e else emit "("; pr e; emit ")"
  | _ => pr e

partial def prBinderGroup (isLam : Bool) (e : Expr) : PM Unit := do
  -- collect consecutive binders of the same kind
  let mut bs : Array (Name × Expr × BinderInfo) := #[]
  let mut b := e
  repeat
    match isLam, b with
    | true, .lam n t body bi | false, .forallE n t body bi =>
      bs := bs.push (n, t, bi); b := body
      -- stop at shared subterms, they must be printed as such
      if (← isShared b) then break
    | _, _ => break
  emit (if isLam then "fun" else "∀")
  let single := bs.size == 1 && bs[0]!.2.2 == .default
  for (n, t, bi) in bs do
    let (o, c) := match bi with
      | .default => ("(", ")") | .implicit => ("{", "}")
      | .instImplicit => ("[", "]") | .strictImplicit => ("⦃", "⦄")
    emit " "
    unless single do emit o
    -- the type is printed before the name is pushed
    let st ← get
    let saveOut := st.out
    modify fun st => { st with out := "" }
    pr t
    let tyStr := (← get).out
    modify fun st => { st with out := saveOut }
    let nm ← pushName n
    emit (nm ++ " : " ++ tyStr)
    unless single do emit c
  emit (if isLam then " => " else ", ")
  pr b
  for _ in bs do popName

partial def prCore (e : Expr) : PM Unit := do
  match e with
  | .bvar i =>
    let names := (← get).names
    if i < names.size then emit names[names.size - 1 - i]! else emit ("#" ++ toString i)
  | .fvar fid =>
    let some decl := (← getLCtx).find? fid | throwError "raw delab: unknown free variable"
    emit (localToRaw decl.userName)
  | .mvar _ => throwError "raw delab: unexpected metavariable in{indentExpr e}"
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
  | .lam .. => prBinderGroup true e
  | .forallE .. => prBinderGroup false e
  | .letE n t v b nondep =>
    emit (if nondep then "have " else "let ")
    let saveOut := (← get).out
    modify fun st => { st with out := "" }
    pr t; let tStr := (← get).out
    modify fun st => { st with out := "" }
    pr v; let vStr := (← get).out
    modify fun st => { st with out := saveOut }
    let nm ← pushName n
    emit (nm ++ " : " ++ tStr ++ " := " ++ vStr ++ "; ")
    pr b
    popName

end

/-- Remove all `mdata` nodes (raw syntax has no metadata). -/
partial def stripMData (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ b => some (stripMData b)
    | _ => none

/-- Print `e` in raw syntax. With `share := true`, repeated closed subterms become meta-lets. -/
def exprToRaw (e : Expr) (share := true) (maxBytes := 0) (litPatterns := true) : MetaM String := do
  let e := stripMData e
  let cs := if share then (countOcc e |>.run {}).2 else {}
  let counts := cs.counts
  let mut patterns := {}
  for (sk, vs) in cs.skeletons do
    if litPatterns && vs.size ≥ 2 then patterns := patterns.insert sk (mkLitPattern vs.toArray)
  let mut used : Std.HashMap String Nat := {}
  for decl in (← getLCtx) do
    used := used.insert (localToRaw decl.userName) 1
  let ((), st) ← (pr e).run { counts, used, maxBytes, patterns }
  return st.defOut ++ st.out

end RawLean.Delab
