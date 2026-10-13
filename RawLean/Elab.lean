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

/-- File-level meta-lets defined with `raw_meta`. -/
initialize rawMetaExt : EnvExtension (NameMap Expr) ←
  registerEnvExtension (pure {}) (asyncMode := .sync)

def getGlobalMetas : CoreM (NameMap Expr) := return rawMetaExt.getState (← getEnv)

/-- Parse the raw block `stx` (a `rawTerm`). -/
def parseRawStx (stx : Syntax) (expectedType? : Option Expr) (allowHoles := true) :
    MetaM Result := do
  let body := stx[1]
  let some pos := body.getPos? | throwError "raw block without position"
  parse body.getAtomVal pos.byteIdx expectedType? allowHoles (← getGlobalMetas)

@[term_elab rawTerm] def elabRawTerm : TermElab := fun stx expectedType? => do
  let expectedType? ← expectedType?.mapM instantiateMVars
  let r ← parseRawStx stx expectedType?
  return r.expr

/-- `raw_meta $m := raw⟦ … ⟧` defines a meta-let `$m` that is available in all later raw blocks
of the current file. -/
syntax (name := rawMeta) "raw_meta " "$" ident " := " rawTerm : command

@[command_elab rawMeta] def elabRawMeta : Command.CommandElab := fun stx => do
  let n := stx[2].getId
  Command.liftTermElabM do
    let r ← parseRawStx stx[4] none (allowHoles := false)
    let e ← instantiateMVars r.expr
    if e.hasFVar || e.hasMVar || e.hasLooseBVars then
      throwError "raw_meta: value must be closed"
    modifyEnv fun env => rawMetaExt.modifyState env (·.insert n e)

/-- `#show_raw t` elaborates `t` as a normal term and shows it in raw syntax. -/
syntax (name := showRaw) "#show_raw " term : command

@[command_elab showRaw] def elabShowRaw : Command.CommandElab := fun stx =>
  Command.liftTermElabM do
    let e ← Term.elabTerm stx[1] none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    logInfo (← Delab.exprToRaw e)

/-- `#show_raw_decl c` shows the type and value of constant `c` in raw syntax. -/
syntax (name := showRawDecl) "#show_raw_decl " ident : command

@[command_elab showRawDecl] def elabShowRawDecl : Command.CommandElab := fun stx =>
  Command.liftTermElabM do
    let n ← realizeGlobalConstNoOverload stx[1]
    let ci ← getConstInfo n
    let mut msg := "type:\n" ++ (← Delab.exprToRaw ci.type)
    if let some v := ci.value? (allowOpaque := true) then
      msg := msg ++ "\nvalue:\n" ++ (← Delab.exprToRaw v)
    logInfo msg

/-- Delaborate `e`, parse it again, and compare. Returns an error description on failure. -/
def roundtrip (e : Expr) (share := true) : MetaM (Option String) := do
  let s ← try Delab.exprToRaw e share catch ex => return some s!"delab: {← ex.toMessageData.toString}"
  let r ← try parse s (allowHoles := false) catch ex =>
    return some s!"parse: {← ex.toMessageData.toString}\n{s.take 2000}"
  if r.expr == e then return none
  return some s!"mismatch:\n{s.take 2000}"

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
