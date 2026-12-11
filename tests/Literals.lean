import RawLean
/-! Tests string and byte array literals in raw terms: escapes, printing, and malformed literals. -/

open Lean Meta Elab
























































/-! ## String literals -/

example : raw⟦ "a\rb\'c\x41\u03bb\u03BB" ⟧ = "a\rb'cAλλ" := rfl

-- an actual NUL character inside a literal is part of it
#eval show MetaM Unit from do
  let r ← RawTerm.parse "\"a\x00b\""
  unless r.expr == mkStrLit "a\x00b" do throwError "unexpected: {r.expr}"



-- control characters and `⟧` are printed as `\uHHHH`, and read back
/-- info: Try this:
  [apply] raw⟦ "a\u0001\u27e7\r\n" ⟧ -/
#guard_msgs in
example : String := show_raw_term "a\x01⟧\r\n"

#eval show MetaM Unit from do
  let e := mkStrLit (String.ofList ((List.range 128).map Char.ofNat ++ ['⟧', 'λ', '𝔸']))
  if let some err ← RawTerm.roundtrip e then throwError err

/-- error: invalid escape sequence, expected one of `\n`, `\t`, `\r`, `\\`, `\"`, `\'`, `\xHH`, `\uHHHH` -/
#guard_msgs in
example : String := raw⟦ "a\qb" ⟧

/-- error: invalid escape sequence: `\x` must be followed by two hexadecimal digits -/
#guard_msgs in
example : String := raw⟦ "a\xg0" ⟧

/-- error: invalid escape sequence: `\uD800` is not a Unicode scalar value -/
#guard_msgs in
example : String := raw⟦ "a\uD800" ⟧

/-- error: invalid escape sequence: `\u` must be followed by four hexadecimal digits -/
#guard_msgs in
example : String := raw⟦ "a\u{41}" ⟧
