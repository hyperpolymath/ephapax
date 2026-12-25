-- SPDX-License-Identifier: MPL-2.0
--
-- Positive control for scripts/check-affine-totality.sh (issue #380).
-- This file MUST be accepted: it shows that the rejection of
-- NonTotalPure.idr comes from the totality checker and not from a broken
-- toolchain.
module TotalPure

%default total

count : Nat -> Nat
count Z = Z
count (S n) = S (count n)
