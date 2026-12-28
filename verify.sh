#!/usr/bin/env bash
# Use via "lake env bash verify.sh" after fetching the Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
mkdir -p "$out/HilbertAudit"
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
for name in Grid Exponents Upper Combined Concrete Separation Slicing Fubini Density Remainder; do
  echo "Checking HilbertAudit.$name"
  lean -DwarningAsError=true -o "$out/HilbertAudit/$name.olean" "HilbertAudit/$name.lean"
done
lean -DwarningAsError=true -o "$out/HilbertAudit.olean" HilbertAudit.lean
echo "Checked all modules successfully."
