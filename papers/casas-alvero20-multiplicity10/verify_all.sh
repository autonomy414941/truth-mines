#!/bin/sh
set -eu
cd "$(dirname "$0")"
for check in check_masks weighted_descent check_resultants padic_lift check_deep_lifts check_ramified_lifts check_shallow_initial check_shallow_digits check_boundary_m1 check_boundary_m2 check_inner_forms check_residue_coverage check_outer_zero check_outer_double check_outer_111; do
    printf '\n== %s ==\n' "$check"
    python3 "$check.py"
done
printf '\nAll numerical modules passed. This does not replace a proof audit.\n'
