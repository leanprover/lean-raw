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
  ["fun", "forall", "let", "have", "proj", "Sort", "Type", "Prop", "cases", "iflet",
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

/-- Count occurrences of closed subterms. Open subterms are visited only once (by structural
equality), which keeps this linear in the DAG size; closed terms below a repeated open term then
count once. -/
partial def countOcc (e : Expr) : StateM (Std.HashMap Expr Nat × Std.HashSet Expr) Unit := do
  if isAtomic e then return
  if !e.hasLooseBVars then
    let c := (← get).1.getD e 0
    modify fun (m, s) => (m.insert e (c+1), s)
    if c > 0 then return
  else
    if (← get).2.contains e then return
    modify fun (m, s) => (m, s.insert e)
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

def shareName (e : Expr) : PM String := do
  let base := match e.getAppFn with
    | .const n _ => match n with | .str _ s => if isIdent s then s else "s" | _ => "s"
    | .lam .. => "fn"
    | .forallE .. => "ty"
    | _ => "s"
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
  if (← isShared e) then emit ("$" ++ (← defOf e)) else prCore e

/-- Return the meta-let name for the shared closed term `e`, emitting its definition if needed. -/
partial def defOf (e : Expr) : PM String := do
  if let some n := (← get).defs[e]? then return n
  let name ← shareName e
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
def exprToRaw (e : Expr) (share := true) (maxBytes := 0) : MetaM String := do
  let e := stripMData e
  let counts := if share then (countOcc e |>.run ({}, {})).2.1 else {}
  let mut used : Std.HashMap String Nat := {}
  for decl in (← getLCtx) do
    used := used.insert (localToRaw decl.userName) 1
  let ((), st) ← (pr e).run { counts, used, maxBytes }
  return st.defOut ++ st.out

end RawLean.Delab
