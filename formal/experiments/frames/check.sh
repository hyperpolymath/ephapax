#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
agda --version
for mode in cubical-compatible cubical; do
  mkdir "$work/$mode"
  cp FreshFrames.agda "$work/$mode/"
  (
    cd "$work/$mode"
    flags=(--safe --without-K --double-check -W error --no-libraries "--$mode")
    echo "Checking $mode"
    agda "${flags[@]}" FreshFrames.agda
    # Reject an actual forged parent ticket for the intended reason.
    cat > Wrong.agda <<'NEG'
module Wrong where
open import FreshFrames
open import Agda.Builtin.List
open import Agda.Builtin.Equality
bad : run 2 1 [] (frame 0 [] ∷ []) finish (back 0 finish stop) ⇒ run 2 0 [] [] finish stop
bad = leave refl
NEG
    if agda "${flags[@]}" Wrong.agda > log 2>&1; then
      echo 'Wrong ticket was accepted' >&2
      exit 1
    fi
    cat log
    grep -Eq '1 != 0|0 != 1|1 ≠ 0|0 ≠ 1' log
    echo "Rejected wrong owner ($mode)"
  )
done
