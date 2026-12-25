#!/bin/sh
# SPDX-License-Identifier: MPL-2.0
#
# check-affine-totality.sh — totality gate for idris2/src/Main.idr, the
# entry module of the Idris2 affine front end (issue #380).
#
# Four checks, each of which fails the script:
#   1. Main.idr is total by default and holds no escape hatch.
#   2. The `covering` definitions in Main.idr are exactly the documented
#      five. Adding, removing or renaming one needs a change here.
#   3. Controls: a deliberately non-total pure file is rejected by the
#      totality checker, and a total one is accepted.
#   4. idris2 --build ephapax-affine.ipkg succeeds.
#
# Needs idris2 on PATH and the `proven` package installed. If PROVEN_SRC
# names a checkout of hyperpolymath/proven, the three modules that
# Ephapax.Proven needs are installed from it first.
#
# Check 4 is a type and totality check of the Idris2 sources. It does not
# run the executable.
set -eu

ROOT_DIR="$(cd "$(dirname "$0")/.." && pwd)"
MAIN="$ROOT_DIR/idris2/src/Main.idr"
FIXTURES="$ROOT_DIR/idris2/totality-fixtures"

# The documented `covering` boundary of Main.idr, one name per line, sorted.
EXPECTED_COVERING="handleSexpr
handleToks
main
parseConcreteInput
parseSexprInput"

fail() {
  echo "check-affine-totality: FAIL: $*" >&2
  exit 1
}
note() { echo "check-affine-totality: $*"; }

command -v idris2 >/dev/null 2>&1 || fail "idris2 is not on PATH"
note "$(idris2 --version)"

# --- 1. total by default, no escape hatch ---------------------------------
# Comment lines (`--`) are documentation and are not scanned.
code="$(grep -v '^[[:space:]]*--' "$MAIN")"

defaults="$(printf '%s\n' "$code" | grep '^%default' || true)"
[ "$defaults" = "%default total" ] ||
  fail "Main.idr must hold exactly one %default line, '%default total'; found: ${defaults:-none}"

for word in partial assert_total assert_smaller believe_me idris_crash; do
  if printf '%s\n' "$code" | grep -qw "$word"; then
    fail "Main.idr uses '$word'"
  fi
done
note "1/4 Main.idr is total by default with no partial/assert_total/assert_smaller/believe_me/idris_crash"

# --- 2. the covering boundary is the documented one ------------------------
actual="$(printf '%s\n' "$code" | awk '
  want && NF { print $1; want = 0 }
  $0 == "covering" { want = 1 }' | sort)"
[ "$actual" = "$EXPECTED_COVERING" ] ||
  fail "covering definitions in Main.idr differ from the documented list.
expected:
$EXPECTED_COVERING
actual:
$actual"
note "2/4 covering boundary matches: $(printf '%s' "$actual" | tr '\n' ' ')"

# --- 3. controls -----------------------------------------------------------
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$FIXTURES/NonTotalPure.idr" "$FIXTURES/TotalPure.idr" "$work/"

(cd "$work" && idris2 --check TotalPure.idr >"$work/total.log" 2>&1) ||
  { cat "$work/total.log" >&2; fail "positive control TotalPure.idr was rejected"; }

if (cd "$work" && idris2 --check NonTotalPure.idr >"$work/nontotal.log" 2>&1); then
  fail "negative control NonTotalPure.idr was ACCEPTED: the gate detects nothing"
fi
grep -q "spin is not total" "$work/nontotal.log" ||
  { cat "$work/nontotal.log" >&2; fail "NonTotalPure.idr failed for a reason other than totality"; }
note "3/4 controls: TotalPure.idr accepted, NonTotalPure.idr rejected (spin is not total)"

# --- 4. build ---------------------------------------------------------------
if [ -n "${PROVEN_SRC:-}" ]; then
  [ -d "$PROVEN_SRC/src/Proven" ] || fail "PROVEN_SRC=$PROVEN_SRC has no src/Proven"
  mkdir -p "$work/proven/src/Proven/SafeString" "$work/proven/src/Proven/SafeSQL"
  cp "$PROVEN_SRC/src/Proven/Core.idr" "$work/proven/src/Proven/"
  cp "$PROVEN_SRC/src/Proven/SafeString/Escape.idr" "$work/proven/src/Proven/SafeString/"
  cp "$PROVEN_SRC/src/Proven/SafeSQL/Literal.idr" "$work/proven/src/Proven/SafeSQL/"
  cat >"$work/proven/proven.ipkg" <<'IPKG'
package proven
version = 1.1.0
sourcedir = "src"
depends = base
modules = Proven.SafeString.Escape, Proven.Core, Proven.SafeSQL.Literal
IPKG
  (cd "$work/proven" && idris2 --install proven.ipkg >"$work/proven.log" 2>&1) ||
    { cat "$work/proven.log" >&2; fail "could not install the proven modules from PROVEN_SRC"; }
  note "installed Proven.SafeString.Escape and its imports from $PROVEN_SRC"
fi

(cd "$ROOT_DIR/idris2" && idris2 --build ephapax-affine.ipkg) ||
  fail "idris2 --build ephapax-affine.ipkg failed"
note "4/4 ephapax-affine.ipkg builds with Main total by default"
note "PASS"
