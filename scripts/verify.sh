#!/usr/bin/env bash
# Rebuild all project modules in a fresh temporary directory; reusable dependency cache only.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
work="${PRODUCT_LEAN_CACHE:-$root/.cache}"
mkdir -p "$work"
work="$(realpath "$work")"
cd "$work"
bash "$root/scripts/bootstrap.sh"
export PATH="$work/LeanCycleToolchain/lean-4.36.0-linux/bin:$PATH"
cd CycleMathlib
lake exe cache get Mathlib.Analysis.Normed.Algebra.MatrixExponential \
    Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex Mathlib.NumberTheory.Real.Irrational \
    Mathlib.LinearAlgebra.Matrix.Kronecker Mathlib.Tactic Mathlib.RingTheory.Idempotents \
    Mathlib.Analysis.SpecialFunctions.Exponential
project="$(mktemp -d "$work/product-clean.XXXXXX")"
trap 'rm -rf "$project"' EXIT
cp "$root/lean/"*.lean "$project/"
! grep -nE '\b(sorry|admit|native_decide|axiom)\b' "$project/"*.lean
export PROJECT="$project" ROOT="$root"
lake env bash -c 'set -euo pipefail; export LEAN_PATH="$LEAN_PATH:$PROJECT"; cd "$PROJECT"; while read -r m; do echo "BUILD $m"; lean -o "$m.olean" "$m.lean"; echo "CHECK $m"; leanchecker --verbose "$m"; done < "$ROOT/MODULES.txt"' | tee "$work/product-clean.log"
python3 - "$work/product-clean.log" <<'PYVERIFY'
import re,sys
t=open(sys.argv[1]).read()
assert len(re.findall(r'^BUILD ',t,re.M))==49
assert len(re.findall(r'^CHECK ',t,re.M))==49
assert len(re.findall(r'^replaying ',t,re.M))==49
r=re.findall(r'depends on axioms: \[([^]]*)\]',t)
assert len(r)==154
for x in r: assert set(filter(None,(z.strip() for z in x.split(',')))) <= {"propext","Classical.choice","Quot.sound"}, x
print("PASS 49 fresh module builds, 49 checker replays, 154 explicit standard-only axiom reports")
PYVERIFY
cd "$project"
python3 "$root/scripts/verify_bernstein.py" "$root/lean/RobustExceptions.lean"
python3 "$root/scripts/verify_classification_table.py"
