# three-dim-kreiss-constant

Status: open
Target: Determine the exact three-dimensional arbitrary-norm Kreiss matrix constant C(3) = 27/4 = 6.75 < 3e.
PR: https://github.com/tomato414941/truth-mines/pull/783 (Ready PR, commit 983c498a07 on fork branch three-dim-kreiss-constant)

## Verified Results

- **Lean 4 (`Lean`)**: `TruthMines.ArbitraryNormCubicKreiss.{Defs,SecondPower,NilpotentLowerBounds,LargeU,CubicSharpBanach,Main}` compile cleanly (`standard` axioms only, zero `sorry`). Unconditionally proves `k <= 2` (`SecondPower.lean`), supremum lower bound `27/4` on every finite-dimensional complex normed space with `finrank >= 3` via `A_b = b N` as `b -> infty` (`NilpotentLowerBounds.lean`), cubic-annihilated `u >= 28` (`LargeU.lean`), and reduces the entire remaining regime (`k >= 3`, `0 < u < 28`) to `BoundedCubicResolventCoverHolds` (`CubicSharpBanach.lean`, `Main.lean`).
- **Computation (`computation`)**: `certificates/three-dim-kreiss-constant/verify.cpp` (IEEE-754 `FE_UPWARD` interval + four-branch scalar metric pre-filter + `TM1` Taylor-model branch-and-bound) and `verify_rational.py` (exact `Fraction` audit of `grid.json`, all 2,610 `DeepInterior` cells with `max_deep = 6.5199 <= 6.75`, and 42 `Q(i)` benchmark evaluations of Lean's exact envelopes) pass both `standard` and `heavy` certificate verification tiers (0 errors) and the static submission gate (0 errors, 0 warnings).
- **Second-Round Review Fixes (`computation` / `argument`)**: Resolved all blocking and non-blocking items from the second-round review on PR #783:
  1. Fixed `metric_compact_box_hi` 2-RAY Lagrange `p`-term (`up_div_pos(z2p, S.dpr0)` instead of `z2r_dpr`) and symmetric `phi1_z2r` Newton candidate.
  2. Fixed `metric_compact_box_hi` 3-RAY Lagrange denominators (`dc0` on `psi23` `c`-term and `psi12` `a`-term, enforcing `db1 <= dc1` and `dc0 >= db0`) and `check_T3_box` (`D0` on `psi23` `c`-term and `1 + wa / D0` in `wc_z1b_ov_dc_dbc`).
  3. Guarded `midpoint_ray_p_hi` in `metric_compact_box_hi` `M1` by `S.vp1 <= S.vq0` (with dynamic `(b, c; a)` ordering when `vc1 < vb0` and universal `wm_hi + 0.5 * dpq1` fallback otherwise).
  4. Fixed `check_T2_box` 3-RAY `psi13_dd` and `psi12_dd` (`d_xa_dd`, `d_ya_dd` with denominator `db_min` instead of `D0`) and `M1` `phi_a` (`r1_far` and `yx`).
  5. Applied exact Peano-kernel 5th-derivative remainder integrals (`wv_hi + 0.5 * db1` in `pq_cancel_pyth_hi` with `k_lo >= 5` guard; `wm_hi + dpq1 / 12` and `wjm_hi + dpq1 / 12` in `Cm_tay` and `Cj_tay`) and removed positive lower-bound clamps.
  6. Rewrote `DERIVATION.md` with complete derivations of all four `metric_compact_box_hi` branches, Peano-kernel midpoint remainders, `EBandBounds::m012`, `tm1_ek_single`, and 2+1 / 18-term centroid tails, and updated READMEs, `verify_rational.py`, and `manifest.toml` digests.

## Next Steps

- Monitor GitHub Actions CI and re-review on PR #783 until merge (do not close PR #783 without explicit human approval); mark `solved` once merged.
