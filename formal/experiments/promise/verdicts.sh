#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
# Asks formal/PromiseCheck.v about each program on standard input, one on each
# line, and prints "<verdict> <program>". Needs the compiled .vo files.
#   verdicts.sh < programs.txt > verdicts.txt
#   verdicts.sh --check          recomputes the committed verdicts.txt
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
formal=$(cd "$here/../.." && pwd)

ask() {
  local work status=0 part
  work=$(mktemp -d)
  cat > "$work/programs"
  # Parts run side by side.
  split -l 1500 -d -a 4 "$work/programs" "$work/part"
  # shellcheck disable=SC2016 # $1 and $2 belong to the inner shell
  printf '%s\n' "$work"/part* | xargs -P "$(nproc)" -I{} bash -c '
    set -euo pipefail
    v="$1/$(basename "$2" | tr -d .)_v.v"
    { echo "From Ephapax Require Import PromiseCheck."
      echo "Require Import Coq.Lists.List. Import ListNotations."
      echo "Set Printing Depth 1000000. Set Printing Width 20."
      echo "Definition programs : list atm := ["
      sed "\$!s/\$/;/" "$2"
      echo "]."
      echo "Eval vm_compute in map verdict programs."; } > "$v"
    coqc -q -R "$3" Ephapax "$v" > "$2.out"
    grep -oE "Typed|Loses|Refused" "$2.out" > "$2.verdicts"
    [[ "$(wc -l < "$2.verdicts")" -eq "$(wc -l < "$2")" ]]
  ' _ "$work" {} "$formal" || status=1
  if [[ "$status" -eq 0 ]]; then
    for part in "$work"/part????; do paste -d ' ' "$part.verdicts" "$part"; done
  else
    echo "verdicts.sh: a part failed" >&2
  fi
  rm -rf "$work"
  return "$status"
}

if [[ "${1:-}" = --check ]]; then
  now=$(mktemp)
  trap 'rm -f "$now"' EXIT
  cut -d ' ' -f 2- "$here/verdicts.txt" | ask > "$now"
  [[ -s "$now" ]]
  diff "$here/verdicts.txt" "$now"
  echo "verdicts.txt matches PromiseCheck.v ($(wc -l < "$now") programs)"
else
  ask
fi
