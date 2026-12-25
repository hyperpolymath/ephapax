-- SPDX-License-Identifier: MPL-2.0
--
-- Negative control for scripts/check-affine-totality.sh (issue #380).
-- This file MUST be rejected: `spin` is pure and never terminates. If the
-- checker accepts it, the totality gate is not detecting anything.
module NonTotalPure

%default total

spin : Nat -> Nat
spin n = spin (S n)
