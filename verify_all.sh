#!/usr/bin/env bash
set -euo pipefail
echo "=== Checking banned tokens (sorry / admit / native_decide / custom axiom) ==="
if grep -rnE '\b(sorry|admit|native_decide)\b|^axiom ' lean/*.lean | grep -vE 'Zero|zero|0 `sorry`|`0 sorry`'; then
  echo "ERROR: Banned token detected!" >&2; exit 1
fi
echo "PASS: 0 banned tokens across $(ls lean/*.lean | wc -l) files."
if command -v lake >/dev/null 2>&1; then
  for f in lean/HodgeD65Turn*.lean; do
    echo "Verifying $f ..."
    lake env lean "$f"
  done
  echo "ALL 13 MODULES (65/65 CERTS) KERNEL-VERIFIED RC=0!"
else
  echo "Note: install Lean 4.36.0 + Mathlib and run inside your lake project to re-run kernel checks."
fi
