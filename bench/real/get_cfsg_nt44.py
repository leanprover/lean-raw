#!/usr/bin/env python3
"""Download and prepare the CFSG `NT44Model/Inputs.lean` benchmark (not committed: 4.7 MB).

Source: https://github.com/AxiomMath/CFSG, Certificates/Data/NT44Model/Inputs.lean, pinned to
commit 69cb972f. A self-contained module (no imports) with two structures and 5911 definitions,
almost all large `Array Nat` literals.

Writes real/cfsg_nt44.lean for `bench.py`:
* the `module` header, `public section` and `@[expose]` attributes are dropped (the benchmark
  files import RawLean, which is not a module; `@[expose]` has no effect outside modules);
* the two structures go before `-- RAW-PRELUDE-END`, so the raw variant contains them verbatim;
* all definitions are listed in `-- EXPORT:`.

Also writes real/cfsg_nt44_nc.lean (every definition `noncomputable`, to separate the cost of code
generation) and the hand-style raw files gen/cfsg_nt44{,_nc}_hand.lean (see `cfsg_hand.py`),
which `bench.py` runs as a fourth variant.
"""
import os, re, subprocess, sys, urllib.request

URL = ("https://raw.githubusercontent.com/AxiomMath/CFSG/"
       "69cb972f587a3ecc035e092253167ff2e303c962/Certificates/Data/NT44Model/Inputs.lean")
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "cfsg_nt44.lean")

src = urllib.request.urlopen(URL).read().decode()
lines = src.splitlines()
assert lines[0] == "module", lines[0]
ns = next(l.split()[1] for l in lines if l.startswith("namespace "))
first_def = next(i for i, l in enumerate(lines) if l.startswith("@[expose] def "))
last_end = max(i for i, l in enumerate(lines) if l == f"end {ns}")
structures = [l for l in lines[:first_def]
              if l not in ("module", "public section") and not l.startswith("namespace ")]
defs = [l.removeprefix("@[expose] ") for l in lines[first_def:last_end]]
names = [f"{ns}." + re.match(r"def (\S+)", l).group(1) for l in defs if l.startswith("def ")]
with open(OUT, "w") as f:
    f.write(f"namespace {ns}\n" + "\n".join(structures).strip() + f"\nend {ns}\n\n")
    f.write("-- RAW-PRELUDE-END\n\n")
    f.write(f"namespace {ns}\n\n" + "\n".join(defs).strip() + f"\n\nend {ns}\n\n")
    f.write("-- EXPORT: " + " ".join(names) + "\n")
print(f"wrote {OUT}: {len(names)} definitions")

nc = os.path.join(HERE, "cfsg_nt44_nc.lean")
with open(nc, "w") as f:
    f.write(re.sub(r"^def ", "noncomputable def ", open(OUT).read(), flags=re.M))
os.makedirs(os.path.join(HERE, "gen"), exist_ok=True)
hand = os.path.join(HERE, "cfsg_hand.py")
subprocess.check_call([sys.executable, hand, OUT, os.path.join(HERE, "gen", "cfsg_nt44_hand.lean")])
subprocess.check_call([sys.executable, hand, "--nc", nc, os.path.join(HERE, "gen", "cfsg_nt44_nc_hand.lean")])
