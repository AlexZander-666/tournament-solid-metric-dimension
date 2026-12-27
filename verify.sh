#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
cd "$(dirname "$0")/lean"
lean --version
lake --version
python3 -IB - <<'PY'
from pathlib import Path
import json,subprocess
for pkg in json.load(open('lake-manifest.json'))['packages']:
 d=Path('.lake/packages')/pkg['name']
 oid=subprocess.check_output(['git','-C',d,'rev-parse','HEAD'],text=True).strip()
 if oid!=pkg['rev'] or subprocess.check_output(['git','-C',d,'--no-optional-locks','status','--porcelain','-uno']):
  raise SystemExit('dependency mismatch '+str(d))
 print(pkg['name'],oid)
PY
test ! -e .lake/build/lib/lean/Theorem.olean
export LEAN_PATH="$PWD/.lake/build/lib/lean"
mkdir -p "$LEAN_PATH"
for p in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$p"; done
modules=(Defs Base Minima Logs Bound Count Upper Theorem)
for mod in "${modules[@]}"; do
  echo "compile $mod"
  test ! -e ".lake/build/lib/lean/$mod.olean"
  lean -j1 -DwarningAsError=true -o ".lake/build/lib/lean/$mod.olean" "$mod.lean"
done
python3 -IB ../audit_types.py | lean -j1 -DwarningAsError=true --stdin
for mod in "${modules[@]}"; do
  echo "kernel $mod"
  leanchecker -v "$mod"
done
