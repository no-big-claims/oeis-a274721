#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
[[ -d "$HOME/.elan/bin" ]] && export PATH="$HOME/.elan/bin:$PATH"
unset LEAN_PATH
[[ -d "$ROOT/OAI" ]] || { echo "ERROR: OAI/ not found. Run ./scripts/setup.sh first." >&2; exit 1; }
lean --version | grep -q 'version 4\.34\.1' || { echo "ERROR: Expected Lean 4.34.1" >&2; exit 1; }
if grep -rnE '\b(sorry|axiom|native_decide)\b' TwoBand/A274721/ Proofs/ --exclude='A274721Audit.lean'; then
  echo "ERROR: Forbidden keyword found!" >&2; exit 1
fi
lake build TwoBand.A274721.Unconditional Proofs.A274721
lake env lean -DautoImplicit=false -DwarningAsError=true Proofs/A274721Audit.lean
if [[ "${1:-}" != "--no-checker" ]]; then
  lake env leanchecker -v Proofs.A274721
fi
echo "ALL A274721 CHECKS PASSED."
