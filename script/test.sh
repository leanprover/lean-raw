#!/usr/bin/env bash
# Run the tests (copied from core by `script/sync_from_core.py`) with the precompiled package;
# fails if any test reports an error. Run `lake build` first.
set -u
root="$(cd "$(dirname "$0")/.." && pwd)"
lib="$root/.lake/build/lib/lean"
# in dependency order, so that each library's symbols are defined when it is loaded
dynlibs=()
for m in Subst Lexer Case Check Parser Delab Roundtrip Elab RawRefine Sym; do
  dynlibs+=("--load-dynlib=$lib/RawLean_RawLean_$m.so")
done
status=0
for t in "$root"/tests/*.lean "$root"/tests/bench/*.lean; do
  out=$(cd "$root" && LEAN_PATH="$lib" lake env lean "${dynlibs[@]}" "$t" 2>&1)
  if grep -q "error" <<<"$out"; then
    echo "FAILED: ${t#$root/}"; grep "error" <<<"$out" | head -5; status=1
  else
    echo "ok: ${t#$root/}"
  fi
done
exit $status
