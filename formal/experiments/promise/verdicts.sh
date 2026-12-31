#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
# Asks formal/PromiseCheck.v about each program on standard input, one on each
# line, and prints "<verdict> <program>". Needs the compiled .vo files.
#   verdicts.sh < programs.txt > verdicts.txt
#   verdicts.sh --check          recomputes the committed verdicts.txt
# With "secret" as the last argument: formal/SecretCheck.v, secret-verdicts.txt.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
formal=$(cd "$here/../.." && pwd)
model=PromiseCheck
file=$here/verdicts.txt
say=verdict
words='Typed|Loses|Refused'
if [[ "${*: -1}" = secret ]]; then
  model=SecretCheck
  file=$here/secret-verdicts.txt
  say='(fun e => show (verdict e))'
  words='"[^"]*"'
fi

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
    { echo "From Ephapax Require Import $4."
      echo "Require Import Coq.Lists.List Coq.Strings.String. Import ListNotations."
      echo "Open Scope string_scope. Open Scope list_scope."
      echo "Set Printing Depth 1000000. Set Printing Width 20."
      echo "Definition programs : list atm := ["
      sed "\$!s/\$/;/" "$2"
      echo "]."
      echo "Eval vm_compute in map $5 programs."; } > "$v"
    coqc -q -R "$3" Ephapax "$v" > "$2.out"
    grep -oE "$6" "$2.out" | tr -d "\"" > "$2.verdicts"
    [[ "$(wc -l < "$2.verdicts")" -eq "$(wc -l < "$2")" ]]
  ' _ "$work" {} "$formal" "$model" "$say" "$words" || status=1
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
  cut -d ' ' -f 2- "$file" | ask > "$now"
  [[ -s "$now" ]]
  diff "$file" "$now"
  echo "$(basename "$file") matches $model.v ($(wc -l < "$now") programs)"
else
  ask
fi
