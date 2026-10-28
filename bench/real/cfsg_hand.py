#!/usr/bin/env python3
"""Hand-style raw version of the CFSG benchmark (real/cfsg_nt44.lean), for comparison with the
mechanical export of the delaborator.

usage: cfsg_hand.py [--nc] SURFACE.lean OUT.lean

This is the raw file one would write (or generate) directly:
* file-level `raw_meta`s for the operations, list cells take the literal and the tail
  (`($n 248 tl)`);
* the signatures stay surface Lean (`def f (_ : Unit := ()) : Array Nat := raw⟦…⟧`);
* list literals are plain `cons` chains (the surface elaborator chunks long list literals with
  `have`s, so the terms are not identical, only definitionally equal).
"""
import re, sys

nc = "--nc" in sys.argv
src, out = [a for a in sys.argv[1:] if a != "--nc"]
text = open(src).read()
prelude, body = text.split("-- RAW-PRELUDE-END")
body = body.split("-- EXPORT:")[0].split("\nend CFSG")[0]
NS = "CFSG.GH74.GLS.NT44.PermutationNative"

# The raw spelling of the types that occur, and the per-type operations as meta-lets.
TY = {"Nat": "@Nat", "Int": "@Int",
      "ArrNat": "(@Array.{0} @Nat)", "ListInt": "(@List.{0} @Int)",
      "NW": f"@{NS}.NormalizerWords", "Inputs": f"@{NS}.NT44Inputs"}
TY["ArrArrNat"] = f"(@Array.{{0}} {TY['ArrNat']})"
TY["ArrListInt"] = f"(@Array.{{0}} {TY['ListInt']})"
TY["ArrNW"] = f"(@Array.{{0}} {TY['NW']})"
ELEM = {"ArrNat": "Nat", "ArrArrNat": "ArrNat", "ArrListInt": "ListInt", "ArrNW": "NW", "ListInt": "Int"}
SURF = {"Array Nat": "ArrNat", "Array (Array Nat)": "ArrArrNat", "Array (List Int)": "ArrListInt",
        "Array NormalizerWords": "ArrNW", "NT44Inputs": "Inputs", "List Int": "ListInt"}
# short meta names per element type: cons, nil, toArray, and append for the array type
SHORT = {"Nat": "N", "ArrNat": "A", "ListInt": "L", "NW": "W", "Int": "I"}

metas = [
    "raw_meta $n := raw⟦ fun (n : @Nat) (tl : (@List.{0} @Nat)) =>\n"
    "  (@List.cons.{0} @Nat (@OfNat.ofNat.{0} @Nat n (@instOfNatNat n)) tl) ⟧",
    "raw_meta $p := raw⟦ fun (n : @Nat) (tl : (@List.{0} @Int)) =>\n"
    "  (@List.cons.{0} @Int (@OfNat.ofNat.{0} @Int n (@instOfNat n)) tl) ⟧",
    "raw_meta $m := raw⟦ fun (n : @Nat) (tl : (@List.{0} @Int)) =>\n"
    "  (@List.cons.{0} @Int (@Neg.neg.{0} @Int @Int.instNegInt (@OfNat.ofNat.{0} @Int n (@instOfNat n))) tl) ⟧",
    "raw_meta $lit := raw⟦ fun (n : @Nat) => (@OfNat.ofNat.{0} @Nat n (@instOfNatNat n)) ⟧",
]
for e, s in SHORT.items():
    t = TY[e]
    metas.append(f"raw_meta $nil{s} := raw⟦ (@List.nil.{{0}} {t}) ⟧")
    if e != "Int":
        metas.append(f"raw_meta $c{s} := raw⟦ (@List.cons.{{0}} {t}) ⟧")
        metas.append(f"raw_meta $arr{s} := raw⟦ (@List.toArray.{{0}} {t}) ⟧")
        a = f"(@Array.{{0}} {t})"
        metas.append(f"raw_meta $app{s} := raw⟦ (@HAppend.hAppend.{{0, 0, 0}} {a} {a} {a} "
                     f"(@instHAppendOfAppend.{{0}} {a} (@Array.instAppend.{{0}} {t}))) ⟧")

TOK = re.compile(r"\s*(#\[|\+\+|:=|-?\d+|[A-Za-z_][A-Za-z_0-9]*|\(\)|[()\[\]{},:])")

def tokenize(s):
    toks, i = [], 0
    while True:
        m = TOK.match(s, i)
        if not m:
            assert s[i:].strip() == "", s[i:i+50]
            return toks
        toks.append(m.group(1)); i = m.end()

STRUCT = {"NW": ["liftIndex", "left", "inverse"],
          "Inputs": ["ks", "p0", "lifts", "sk", "sp", "pts", "bk", "bp", "ag", "inn", "fwd",
                     "rev", "wk", "wp", "parent", "pw", "tr", "sep", "nw"]}
FIELD_TY = {"liftIndex": "Nat", "left": "ArrListInt", "inverse": "ArrListInt",
            "ks": "ArrArrNat", "p0": "ArrArrNat", "lifts": "ArrArrNat", "sk": "ArrArrNat",
            "sp": "ArrArrNat", "tr": "ArrArrNat", "sep": "ArrArrNat", "nw": "ArrNW",
            **{f: "ArrNat" for f in ["pts", "bk", "bp", "ag", "inn"]},
            **{f: "ArrListInt" for f in ["fwd", "rev", "wk", "wp", "parent", "pw"]}}

class P:
    def __init__(self, toks): self.t, self.i = toks, 0
    def peek(self): return self.t[self.i] if self.i < len(self.t) else None
    def next(self): self.i += 1; return self.t[self.i - 1]
    def expect(self, x): assert self.next() == x, (x, self.t[self.i-1:self.i+5])

    def expr(self, ty):
        e = self.term(ty)
        while self.peek() == "++":
            self.next()
            e = f"($app{SHORT[ELEM[ty]]} {e} {self.term(ty)})"
        return e

    def items(self, close, ety):
        xs = []
        while self.peek() != close:
            xs.append(self.expr(ety))
            if self.peek() == ",": self.next()
        self.next()
        return xs

    def list_lit(self, close, lty):
        ety = ELEM[lty]
        xs = self.items(close, ety)
        s = SHORT[ety]
        out = f"$nil{s}"
        for x in reversed(xs):
            if ety == "Nat": out = f"($n {x} {out})"
            elif ety == "Int": out = f"(${'m' if x.startswith('-') else 'p'} {x.lstrip('-')} {out})"
            else: out = f"($c{s} {x} {out})"
        return out

    def term(self, ty):
        t = self.next()
        if t == "(":
            e = self.expr(ty)
            if self.peek() == ":":  # type ascription, e.g. `([…] : List Int)`
                while self.next() != ")": pass
            else:
                self.expect(")")
            return e
        if t == "#[":
            return f"($arr{SHORT[ELEM[ty]]} {self.list_lit(']', ty)})"
        if t == "[":
            return self.list_lit("]", ty)
        if t == "{":
            fs = {}
            while self.peek() != "}":
                f = self.next(); self.expect(":=")
                fs[f] = self.expr(FIELD_TY[f])
                if FIELD_TY[f] == "Nat": fs[f] = f"($lit {fs[f]})"
                if self.peek() == ",": self.next()
            self.next()
            name = "NormalizerWords" if ty == "NW" else "NT44Inputs"
            return f"(@{NS}.{name}.mk " + " ".join(fs[f] for f in STRUCT[ty]) + ")"
        if re.fullmatch(r"-?\d+", t):
            return t  # a list element (see `list_lit`) or the `liftIndex` field
        self.expect("()")
        return f"(@{NS}.{t} @Unit.unit)"

DEF = re.compile(r"^(?:noncomputable )?def (\S+) \(_ : Unit := \(\)\) : (.*) :=\n", re.M)
parts = DEF.split(body)
defs = []
for k in range(1, len(parts), 3):
    name, sty, val = parts[k], parts[k+1], parts[k+2]
    ty = SURF[sty]
    p = P(tokenize(val))
    e = p.expr(ty)
    assert p.peek() is None
    defs.append(f"{'noncomputable ' if nc else ''}def {name} (_ : Unit := ()) : {sty} := raw⟦ {e} ⟧")

with open(out, "w") as f:
    f.write("import RawLean\n" + prelude.strip() + "\n\n" + "\n".join(metas) + "\n\n")
    f.write(f"namespace {NS}\n\n" + "\n\n".join(defs) + f"\n\nend {NS}\n")
print(f"wrote {out}: {len(defs)} definitions")
