#!/usr/bin/env python3
"""Copy the raw-term implementation and tests from a lean4 checkout into this package.

usage: script/sync_from_core.py LEAN4_CHECKOUT

The files shared with core are copied with their module headers turned into package imports;
they keep core's namespace `Lean.Elab.RawTerm`, so that they stay identical to core apart from
the header. Package-specific parts (the syntax, which core declares as builtin parsers, and the
`sym =>` integration) live in `RawLean/Elab.lean` and `RawLean/Sym.lean` and are not copied.
Tests are copied to `tests/` with `import RawLean` added.
"""
import os, re, sys

CORE = sys.argv[1]
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

LIB = {  # core file → package file
    "src/Lean/Elab/RawTerm/Subst.lean": "RawLean/Subst.lean",
    "src/Lean/Elab/RawTerm/Case.lean": "RawLean/Case.lean",
    "src/Lean/Elab/RawTerm/Lexer.lean": "RawLean/Lexer.lean",
    "src/Lean/Elab/RawTerm/Check.lean": "RawLean/Check.lean",
    "src/Lean/Elab/RawTerm/Roundtrip.lean": "RawLean/Roundtrip.lean",
    "src/Lean/Elab/RawTerm/Parser.lean": "RawLean/Parser.lean",
    "src/Lean/Elab/RawTerm/Delab.lean": "RawLean/Delab.lean",
    "src/Lean/Elab/Tactic/Grind/RawRefine.lean": "RawLean/RawRefine.lean",
}
TESTS = {  # core test → package test
    "tests/elab/rawTermLiterals.lean": "tests/Literals.lean",
    "tests/elab/rawTermCase.lean": "tests/Case.lean",
    "tests/elab/rawTermTacHole.lean": "tests/TacHole.lean",
    "tests/elab/rawTermBasic.lean": "tests/Basic.lean",
    "tests/elab/rawTermCheck.lean": "tests/Check.lean",
    "tests/elab/rawTermExamples.lean": "tests/Examples.lean",
    "tests/elab/rawTermSym.lean": "tests/Sym.lean",
    "tests/elab/rawTermSharing.lean": "tests/Sharing.lean",
    "tests/elab/rawTermRoundtrip.lean": "tests/Roundtrip.lean",
    "tests/elab/showRawTerm.lean": "tests/ShowRawTerm.lean",
    "tests/elab_bench/rawTermListLiterals.lean": "tests/bench/ListLiterals.lean",
    "tests/elab_bench/rawTermRoundtrip.lean": "tests/bench/Roundtrip.lean",
}

# Adaptations to the Lean release this package targets, which lacks byte array literals
# (`Literal.byteArrayVal`, `ByteArray.quote`) and `findSparseCasesOn?`, and names `Nat.IsValidChar`
# `Nat.isValidChar`.
# Each replacement must apply exactly once, so that changes in core are noticed.
COMPAT = {
    "src/Lean/Elab/RawTerm/Parser.lean": [
        ("  let bs ← liftLex (scanByteArrayLit (← read).input (← getPos))",
         "  discard <| liftLex (scanByteArrayLit (← read).input (← getPos))"),
        ("  return .lit (.byteArrayVal (← finishLexed bs))",
         '  err "byte array literals need a newer Lean version"'),
    ],
    "src/Lean/Elab/RawTerm/Lexer.lean": [
        ("v.IsValidChar", "v.isValidChar"),
    ],
    "src/Lean/Elab/RawTerm/Roundtrip.lean": [
        ('    | .lit (.byteArrayVal v) => s!"byte array literal of size {v.size}"\n', ""),
    ],
    "src/Lean/Elab/RawTerm/Delab.lean": [
        ("  | .lit (.byteArrayVal bs) => emit bs.quote\n", ""),
    ],
    "src/Lean/Elab/RawTerm/Case.lean": [
        # no `findSparseCasesOn?`: a sparse `casesOn` of the current module is the cached one
        # (except when one exists for both a private and an exported context)
        ("findSparseCasesOn? info.indName info.insterestingCtors",
         "(do return if (← getEnv).getModuleIdxFor? c |>.isNone then some c else none : MetaM (Option Name))"),
    ],
}

def compat(core_file, src):
    for old, new in COMPAT.get(core_file, []):
        assert src.count(old) == 1, f"{core_file}: {old!r} occurs {src.count(old)} times"
        src = src.replace(old, new)
    return src

def lib(src):
    lines = src.split("\n")
    out, imports, in_header = [], [], True
    for l in lines:
        if in_header and l in ("module", "prelude"):
            continue
        m = re.match(r"(public )?import (\S+)$", l)
        if in_header and m:
            imports.append(m.group(2))
            continue
        if in_header and l.startswith("/-!"):
            # the module doc ends the import block
            pkg = sorted({"RawLean." + i.split(".")[-1] for i in imports
                          if i.startswith("Lean.Elab.RawTerm.")}
                         | ({"RawLean.Elab"} if "Lean.Elab.RawTerm" in imports else set()))
            out += ["import Lean"] + [f"import {i}" for i in pkg] + [""]
            in_header = False
        if not in_header and l == "public section":
            continue
        out.append(l)
    s = "\n".join(out)
    s = re.sub(r"\n\n\n+", "\n\n", s)
    s = s.replace("register_builtin_option ", "register_option ")
    s = s.replace("builtin_initialize ", "initialize ")
    return s

# modules renamed in core since the Lean release this package targets
RENAMES = {"Std.Internal.Sat": "Std.Sat", "Lean.HasNotBit": "Nat.hasNotBit",
           "$HasNotBit": "$hasNotBit"}

def test(src):
    """Add `import RawLean` without changing line numbers (tests mention some in messages)."""
    # byte array literals need a newer Lean (see `COMPAT`)
    if "/-! ## Byte array literals -/" in src:
        i = src.index("/-! ## Byte array literals -/")
        j = src.index("/-! ## String literals -/")
        src = src[:i] + "\n" * src[i:j].count("\n") + src[j:]
        src = "\n".join("" if "byteArrayVal" in l or 'RawTerm.parse "b\\"' in l else l
                        for l in src.split("\n"))
    for new, old in RENAMES.items():
        src = src.replace(new, old)
    lines = src.split("\n")
    if "import Lean" in lines:
        lines[lines.index("import Lean")] = "import RawLean"
        return "\n".join(lines)
    # drop the first empty line instead (the one after the module docstring)
    i = lines.index("")
    return "\n".join(["import RawLean"] + lines[:i] + lines[i + 1:])

for c, p in LIB.items():
    with open(os.path.join(HERE, p), "w") as f:
        f.write(lib(compat(c, open(os.path.join(CORE, c)).read())))
    print(f"{c} -> {p}")
for c, p in TESTS.items():
    os.makedirs(os.path.dirname(os.path.join(HERE, p)), exist_ok=True)
    with open(os.path.join(HERE, p), "w") as f:
        f.write(test(open(os.path.join(CORE, c)).read()))
    print(f"{c} -> {p}")
