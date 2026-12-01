#!/usr/bin/env bash
# usage: bench/list/run.sh [SIZES]   e.g. bench/list/run.sh 1000,10000,100000,1000000
# Runs ListBench.lean with the precompiled RawLean (run `lake build` in the repository root first).
set -e
root="$(cd "$(dirname "$0")/../.." && pwd)"
lib="$root/.lake/build/lib/lean"
dynlibs=(); for f in "$lib"/*.so; do dynlibs+=("--load-dynlib=$f"); done
LIST_BENCH_SIZES="${1:-1000,10000,100000}" LEAN_PATH="$lib" \
  lean "${dynlibs[@]}" "$root/bench/list/ListBench.lean"
