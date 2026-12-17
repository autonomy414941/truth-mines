# three-dim-kreiss-constant

Status: open
Target: Determine the exact three-dimensional arbitrary-norm Kreiss matrix constant C(3) = 27/4 = 6.75 < 3e.
PR: https://github.com/tomato414941/truth-mines/pull/783 (Ready PR, commit 5a862764ab on fork branch three-dim-kreiss-constant)

## Verified Results

- **Lean 4 (`Lean`)**: `TruthMines.ArbitraryNormCubicKreiss.{Defs,SecondPower,NilpotentLowerBounds,LargeU,CubicSharpBanach,Main}` compile cleanly (`lake build` + `verify_lean.py --compiled --require-compiled`, standard axioms only, zero `sorry`). Unconditionally proves `k <= 2` (`SecondPower.lean`), supremum lower bound `27/4` on every finite-dimensional complex normed space with `finrank >= 3` (`NilpotentLowerBounds.lean`), cubic-annihilated `u >= 28` (`LargeU.lean`), and reduces the entire remaining regime (`k >= 3`, `0 < u < 28`) to `BoundedCubicResolventCoverHolds` (`CubicSharpBanach.lean`, `Main.lean`). Unused lemmas `conjCLM_add` and `mono4_le_one_add_pow` removed.
- **Computation (`computation`)**: `certificates/three-dim-kreiss-constant/verify.cpp` (IEEE-754 `FE_UPWARD` interval + `TM1` Taylor-model branch-and-bound) and `verify_rational.py` (exact `Fraction` audit of `grid.json`, all 2,610 `DeepInterior` cells with `max_deep = 6.5199 <= 6.75`, and 42 `Q(i)` benchmark evaluations of Lean's exact envelopes) both pass `verify_certificates.py --tier all` (both `standard` and `heavy` claims, 0 errors) and `check_submission.py --diff upstream/main` (0 errors, 0 warnings) on commit `5a862764ab`.
- **Review Fixes Addressed (`computation` / `argument` / `Lean`)**: Resolved all blocking and non-blocking items from the 2/2 `REQUEST_CHANGES` review on PR #783:
  1. Added `dn_abs_diff` for outward-rounded lower bounds on `|a - b|` under `FE_UPWARD` in `try_compact_3pt`, `try_compact_2pt`, `check_T1_box`, `check_T2_box`, and `metric_compact_box_hi`.
  2. Fixed radial probe distance formula in `check_T2_box` and `metric_compact_box_hi` (`2*vq1 - vp0`).
  3. Removed artificial `0.01` clamp on `dmr_lo` in `metric_compact_box_hi` (`M1` now guarded by `S.vr1 < kl - 0.15 && dmr_sq_lo > 0.01`).
  4. Removed unsynchronized global counter `g_met_calls`.
  5. Added self-contained mathematical derivation `certificates/three-dim-kreiss-constant/DERIVATION.md`, cleaned stale comments, fixed verifier-scope descriptions and external attributions (`LeVeque-Trefethen 1984`, `Spijker 1991`), and fixed `manifest.toml` `lean_reduction` module paths and SHA-256 digests.

## Next Steps

- Wait for GitHub Actions CI (`Static checks and unit tests`, `Lean 4 verification`, `Verify heavy certificate families`, `CI Gate`) and re-review on PR #783 at commit `5a862764ab`.
- Address any follow-up review comments if raised; do not close PR #783 without explicit human approval.
