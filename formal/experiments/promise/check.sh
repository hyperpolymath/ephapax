#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
# Checks Promise.agda, Secret.agda, Noninterference.agda and ExactlyOnce.agda
# in both profiles, side by side, on fresh copies. Each profile must also reject a program that loses a `let!` value,
# and one that loses a secret.
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C.UTF-8
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
agda --version

check() {
  local mode=$1
  mkdir "$work/$mode"
  cp Promise.agda Secret.agda Noninterference.agda ExactlyOnce.agda "$work/$mode/"
  cd "$work/$mode"
  # UnsupportedIndexedMatch says that a match may not compute under a cubical
  # transport. It is about evaluation, not about what is proved. See README.md.
  local flags=(--safe --without-K --double-check -W error
    -W noUnsupportedIndexedMatch --no-libraries "--$mode")
  echo "Checking $mode"
  agda "${flags[@]}" Promise.agda || return 1
  agda "${flags[@]}" Secret.agda || return 1
  agda "${flags[@]}" Noninterference.agda || return 1
  agda "${flags[@]}" ExactlyOnce.agda || return 1
  # The first is `let! x = 5 in x`, used once. The second never uses x.
  cat > Good.agda <<'POS'
module Good where
open import Promise
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
good : S.Ht [] (LetB (Num 5) (Var 0)) S.TNum true []
good = S.t-letb {m = true} (S.t-num {q = true}) (λ l h → h) refl (S.t-once refl (λ l h → h))
POS
  sed -e 's/module Good/module Wrong/' -e 's/(LetB (Num 5) (Var 0))/(LetB (Num 5) (Num 0))/' \
    -e 's/(S.t-once refl (λ l h → h))/S.t-num/' Good.agda > Wrong.agda
  agda "${flags[@]}" Good.agda || return 1
  if agda "${flags[@]}" Wrong.agda > log 2>&1; then
    echo "A lost let! value was accepted ($mode)" >&2
    return 1
  fi
  cat log
  # Rejected for the intended reason: the entry is still unused.
  grep -Eq 'true != false|false != true' log || return 1
  echo "Rejected a lost let! value ($mode)"
  # The first is `let! k = key() in erase(k)`. The second never uses k.
  cat > GoodSecret.agda <<'POS'
module GoodSecret where
open import Secret
open import Agda.Builtin.List
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
good : Ht [] (LetB Host (Erase (Var 0))) TUnit []
good = t-letb t-host (t-erase (t-once refl))
POS
  sed -e 's/module Good/module Wrong/' -e 's/(LetB Host (Erase (Var 0)))/(LetB Host Unit)/' \
    -e 's/(t-erase (t-once refl))/t-unit/' GoodSecret.agda > WrongSecret.agda
  agda "${flags[@]}" GoodSecret.agda || return 1
  if agda "${flags[@]}" WrongSecret.agda > log 2>&1; then
    echo "A lost secret was accepted ($mode)" >&2
    return 1
  fi
  cat log
  grep -Eq 'true != false|false != true' log || return 1
  echo "Rejected a lost secret ($mode)"
}

check cubical-compatible > "$work/a.log" 2>&1 & a=$!
check cubical > "$work/b.log" 2>&1 & b=$!
status=0
wait "$a" || status=1
wait "$b" || status=1
cat "$work/a.log" "$work/b.log"
exit "$status"
