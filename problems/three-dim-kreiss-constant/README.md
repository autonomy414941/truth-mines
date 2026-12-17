# three-dim-kreiss-constant

Status: open
Target: Determine the exact three-dimensional arbitrary-norm Kreiss matrix constant C(3) = 27/4 = 6.75 < 3e.
PR: https://github.com/tomato414941/truth-mines/pull/783 (Ready PR, commit b0668c1f4c on fork branch three-dim-kreiss-constant)

## Verified Results

- **Lean 4 (`Lean`)**: `TruthMines.ArbitraryNormCubicKreiss.{Defs,SecondPower,NilpotentLowerBounds,LargeU,CubicSharpBanach,Main}` compile cleanly (`standard` axioms only, zero `sorry`, zero unused declarations). Unconditionally proves `k <= 2` (`SecondPower.lean`), supremum lower bound `27/4` on every finite-dimensional complex normed space with `finrank >= 3` via `A_b = b N` as `b -> infty` (`NilpotentLowerBounds.lean`), cubic-annihilated `u >= 28` (`LargeU.lean`), and reduces the entire remaining regime (`k >= 3`, `0 < u < 28`) to `BoundedCubicResolventCoverHolds` (`CubicSharpBanach.lean`, `Main.lean`).
- **Computation (`computation`)**: `certificates/three-dim-kreiss-constant/verify.cpp` (IEEE-754 `FE_UPWARD` interval + four-branch scalar metric pre-filter + `TM1` Taylor-model branch-and-bound) and `verify_rational.py` (exact `Fraction` audit of `grid.json`, all 2,610 `DeepInterior` cells with `max_deep = 6.5199 <= 6.75`, and 42 `Q(i)` benchmark evaluations of Lean's exact envelopes) pass both `standard` and `heavy` certificate verification tiers (0 errors) and the static submission gate (0 errors, 0 warnings).
- **Review Rounds 2-5 Fixes (`computation` / `argument` / `Lean`)**: Resolved all blocking and non-blocking items through Review #5 in commit `b0668c1f4c` (`claude` `APPROVE`; remaining two `codex` items resolved):
  1. Added complete derivation of `DeepInterior` Case 3 (`verify.cpp:809-858`, `verify_rational.py:381-415`) in `DERIVATION.md` Section 4A Case 3 (`vm_ov_dc_hi`, `c0j_3`, `zja_ov_z0j`, `27/7` and `30/7` ratio identity for `wx_ov_A`/`B_ov_A`/`zb_zc_ov_2st`, strict logarithmic monotonicity on `[V_0, k]` for `k >= 17` justifying `B_at_V0`, and exact Newton remainder decompositions `(a - b)(a - c)[a, b, c; F] = F(a) - F(b) - (a - b)[b, c; F]` for `rem0`, `T0`, `psi_02`, and `T12`).
  2. Removed unused `dividedDiff3_two` from `TruthMines/ArbitraryNormCubicKreiss/Defs.lean` and re-verified `lake build TruthMines.ArbitraryNormCubicKreiss.Main` and `verify_lean.py --compiled --require-compiled`.
  3. Cleaned up comments and documented the `(r_near, r_far)` decomposition of `phi_a` in `check_T2_box` `M1` (`verify.cpp`, `DERIVATION.md` Section 4B), `ray_dist_rho_hi`'s `(w_{p,hi} + 2 v_{q,1})/k` bound (`DERIVATION.md` Section 3.1), Hahn-Banach norm duality for Spijker's `e d` bound (`README.md`), and `FE_UPWARD` / exact-`Fraction` trust boundaries (`README.md`, `verify_rational.py`), syncing `manifest.toml` SHA-256 digests.

## Next Steps

- Monitor GitHub Actions CI and Review #6 on PR #783 (`b0668c1f4c`) until merge (do not close PR #783 without explicit human approval); mark `solved` and clean up worktree once merged.
