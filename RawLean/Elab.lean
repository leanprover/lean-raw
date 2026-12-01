/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
/-
Raw Lean: syntax, term elaborator and commands.
-/
import RawLean.Parser
import RawLean.Delab

open Lean Elab Term Meta Parser PrettyPrinter

namespace RawLean

/-- The body of a raw block: everything up to the next `⟧`, as a single atom. -/
def rawBody : Parser where
  fn := rawFn (takeUntilFn (· == '⟧')) (trailingWs := false)

@[combinator_formatter rawBody] def rawBody.formatter : Formatter := Formatter.visitAtom .anonymous
@[combinator_parenthesizer rawBody] def rawBody.parenthesizer : Parenthesizer :=
  Parenthesizer.visitToken

/-- `raw⟦ … ⟧` elaborates a term in the raw Lean format. -/
@[term_parser] def rawTerm := leading_parser "raw⟦" >> rawBody >> "⟧"

/-- Internal: the node `raw⟦ … ⟧` expands to, see `expandRawTerm`. -/
@[term_parser] def rawTermCore := leading_parser "raw_core⟦" >> rawBody >> "⟧"

/-- File-level meta-lets defined with `raw_meta`. -/
initialize rawMetaExt : EnvExtension (NameMap Expr) ←
  registerEnvExtension (pure {}) (asyncMode := .sync)

def getGlobalMetas : CoreM (NameMap Expr) := return rawMetaExt.getState (← getEnv)

register_option raw.check : Bool := {
  defValue := false
  descr := "kernel-check each raw term right away (on failure, locate the ill-typed subterm)"
}

/-- The tactic runner for `?(tac)` holes: parses the tactic text and runs it in the current
term elaboration context. -/
def mkRunTac : TermElabM (MVarId → String → Nat → MetaM Unit) := do
  let ctx ← read
  let st ← get
  return fun mvarId src off => do
    let env ← getEnv
    let stx ← match Parser.runParserCategory env `tactic src with
      | .ok stx => pure stx
      | .error e => throwError "cannot parse tactic `{src}`: {e}"
    -- report errors at the `?(…)` in the source
    let ref := Syntax.ofRange ⟨⟨off⟩, ⟨off + src.utf8ByteSize⟩⟩
    let (gs, _) ← withRef ref <| (Term.withoutErrToSorry <|
      Tactic.run mvarId (Tactic.evalTactic stx)).run ctx st
    unless gs.isEmpty do throwErrorAt ref "`?({src})` left goals open"

/-- Parse the raw block `stx` (a `rawTerm`). -/
def parseRawStx (stx : Syntax) (allowHoles := true)
    (prep : Expr → MetaM Expr := pure) (bodyIdx := 1) : TermElabM Result := do
  let body := stx[bodyIdx]
  let some pos := body.getPos? | throwError "raw block without position"
  parse body.getAtomVal pos.byteIdx allowHoles (← getGlobalMetas) prep
    (some (← mkRunTac)) (check := raw.check.get (← getOptions))

/-- Implicit lambdas are decided on the syntax kind before an elaborator runs, but after macro
expansion, so we wrap the raw block in `no_implicit_lambda%` (raw terms are fully explicit). -/
@[macro rawTerm] def expandRawTerm : Macro := fun stx =>
  return mkNode ``Lean.Parser.Term.noImplicitLambda
    #[mkAtom "no_implicit_lambda%", stx.setKind ``rawTermCore]

@[term_elab rawTermCore] def elabRawTerm : TermElab := fun stx _ => do
  let r ← parseRawStx stx
  return r.expr

/-- `raw_meta $m := raw⟦ … ⟧` defines a meta-let `$m` that is available in all later raw blocks
of the current file. -/
syntax (name := rawMeta) "raw_meta " "$" ident " := " rawTerm : command

@[command_elab rawMeta] def elabRawMeta : Command.CommandElab := fun stx => do
  let n := stx[2].getId
  Command.liftTermElabM do
    let r ← parseRawStx stx[4] (allowHoles := false)
    let e ← instantiateMVars r.expr
    if e.hasFVar || e.hasMVar || e.hasLooseBVars then
      throwError "raw_meta: value must be closed"
    modifyEnv fun env => rawMetaExt.modifyState env (·.insert n e)

/-- Print `e` as a raw block. Constants created since `oldEnv` (matchers, abstracted proofs, …)
are inlined, since the raw block replaces the code that created them. -/
def toRawBlock (oldEnv : Environment) (e : Expr) : MetaM String := do
  let e ← Delab.inlineNewConsts oldEnv (← instantiateMVars e).headBeta
  return "raw⟦ " ++ (← Delab.exprToRaw e) ++ " ⟧"

/-- `show_raw_term e` elaborates `e` and suggests replacing it by the result in raw syntax. -/
syntax (name := showRawTerm) "show_raw_term " term : term

/-- Implementation of the `show_raw_term` term elaborator. -/
syntax (name := showRawTermImpl) "show_raw_term_elab " term : term

macro_rules (kind := showRawTerm)
  | `(show_raw_term%$tk $t) => `(no_implicit_lambda% (show_raw_term_elab%$tk $t))

@[term_elab showRawTermImpl] def elabShowRawTerm : TermElab := fun stx ty => do
  let oldEnv ← getEnv
  -- the annotation from `no_implicit_lambda%` is meant for this node, not for `stx[1]`
  let ty := ty.map fun ty => (annotation? `noImplicitLambda ty).getD ty
  let e ← elabTermEnsuringType stx[1] ty
  synthesizeSyntheticMVarsNoPostponing
  Meta.Tactic.TryThis.addSuggestion stx[0] (← toRawBlock oldEnv e) (origSpan? := ← getRef)
  return e

/-- `show_raw_term tac` runs `tac` and suggests replacing it by `exact raw⟦ … ⟧` (or
`refine raw⟦ … ⟧`, with the remaining goals as typed holes). -/
syntax (name := showRawTermTac) "show_raw_term " tacticSeq : tactic

@[tactic showRawTermTac] def evalShowRawTerm : Tactic.Tactic := fun stx =>
  Tactic.withMainContext do
    let g ← Tactic.getMainGoal
    let oldEnv ← getEnv
    Tactic.evalTactic stx[1]
    let e ← instantiateMVars (mkMVar g)
    let tac := if e.hasExprMVar then "refine" else "exact"
    Meta.Tactic.TryThis.addSuggestion stx[0] (tac ++ " " ++ (← toRawBlock oldEnv e))
      (origSpan? := stx)

/-- `#print raw c` shows the type and value of the constant `c` in raw syntax, for debugging.
Attributes and other properties of `c` are not shown. -/
syntax (name := printRaw) "#print " &"raw " ident : command

@[command_elab printRaw] def elabPrintRaw : Command.CommandElab := fun stx =>
  Command.liftTermElabM do
    let n ← realizeGlobalConstNoOverload stx[2]
    let ci ← getConstInfo n
    let mut msg := "type:\n" ++ (← Delab.exprToRaw ci.type)
    if let some v := ci.value? (allowOpaque := true) then
      msg := msg ++ "\nvalue:\n" ++ (← Delab.exprToRaw v)
    logInfo msg

/-- Find a smallest pair of differing subterms. -/
partial def findDiff (a b : Expr) : Option (Expr × Expr) :=
  if a == b then none else
  let sub := match a, b with
    | .app f a, .app g b => (findDiff f g).orElse fun _ => findDiff a b
    | .lam _ t a _, .lam _ s b _ | .forallE _ t a _, .forallE _ s b _ =>
      (findDiff t s).orElse fun _ => findDiff a b
    | .letE _ t v a _, .letE _ s w b _ =>
      (findDiff t s).orElse fun _ => (findDiff v w).orElse fun _ => findDiff a b
    | .proj _ _ a, .proj _ _ b => findDiff a b
    | _, _ => none
  sub.orElse fun _ => some (a, b)

def describeNode : Expr → String
  | .lam n _ _ bi => s!"lam {n} {repr bi}"
  | .forallE n _ _ bi => s!"forall {n} {repr bi}"
  | .letE n _ _ _ nd => s!"let {n} nondep={nd}"
  | e => ((toString e).take 300).toString

/-- Delaborate `e`, parse it again, and compare. Returns an error description on failure. -/
def roundtrip (e : Expr) (share := true) (maxBytes := 0) : MetaM (Option String) := do
  let s ← try Delab.exprToRaw e share maxBytes catch ex => return some s!"delab: {← ex.toMessageData.toString}"
  let r ← try parse s (allowHoles := false) catch ex =>
    return some s!"parse: {← ex.toMessageData.toString}\n{s.take 2000}"
  if r.expr == Delab.stripMData e then return none
  let e := Delab.stripMData e
  let some (x, y) := findDiff e r.expr | return some "mismatch (?)"
  return some s!"mismatch: {describeNode x} vs. {describeNode y}\n{s.take 2000}"

/-- `#raw_roundtrip c₁ c₂ …` checks that the types and values of the given constants survive
delaboration to raw syntax and parsing back. -/
syntax (name := rawRoundtrip) "#raw_roundtrip " ident+ : command

@[command_elab rawRoundtrip] def elabRawRoundtrip : Command.CommandElab := fun stx =>
  Command.liftTermElabM do
    for id in stx[1].getArgs do
      let n ← realizeGlobalConstNoOverload id
      let ci ← getConstInfo n
      if let some err ← roundtrip ci.type then logErrorAt id m!"{n} (type): {err}"
      if let some v := ci.value? (allowOpaque := true) then
        if let some err ← roundtrip v then logErrorAt id m!"{n} (value): {err}"
      logInfoAt id m!"{n}: roundtrip ok"

end RawLean
