# three-dim-kreiss-constant

Status: open
Target: Determine the exact three-dimensional arbitrary-norm Kreiss matrix constant C(3) = 27/4 = 6.75 < 3e.
PR: https://github.com/tomato414941/truth-mines/pull/783 (Ready PR, commit 7e39da0b07c1 on fork branch three-dim-kreiss-constant)

## Verified Results

- **Lean 4 (`Lean`)**: `TruthMines.ArbitraryNormCubicKreiss.{Defs,SecondPower,NilpotentLowerBounds,LargeU,CubicSharpBanach,Main}` compile cleanly (`standard` axioms only, zero `sorry`, and **0 unused public or private declarations** across all 6 Lean modules verified by compiled kernel proof-term reachability from `Main.lean`). Unconditionally proves `k <= 2` (`SecondPower.lean`), supremum lower bound `27/4` on every finite-dimensional complex normed space with `finrank >= 3` via `A_b = b N` as `b -> infty` (`NilpotentLowerBounds.lean`), cubic-annihilated `u >= 28` (`LargeU.lean`), and reduces the entire remaining regime (`k >= 3`, `0 < u < 28`) to `BoundedCubicResolventCoverHolds` (`CubicSharpBanach.lean`, `Main.lean`).
- **Computation (`computation`)**: `certificates/three-dim-kreiss-constant/verify.cpp` (IEEE-754 `FE_UPWARD` interval + four-branch scalar metric pre-filter + `TM1` Taylor-model branch-and-bound) and `verify_rational.py` (exact `Fraction` audit of `grid.json`, all 2,610 `DeepInterior` cells with `max_deep = 6.5199 <= 6.75`, and 42 `Q(i)` benchmark evaluations of Lean's exact envelopes) pass both `standard` and `heavy` certificate verification tiers (0 errors) and the static submission gate (0 errors, 0 warnings).
- **Review Rounds 2-6 Fixes (`computation` / `argument` / `Lean`)**: Resolved all blocking and non-blocking items through Review #6 in commit `7e39da0b07c1` (`claude` `APPROVE`; all `codex` documentation & unused-lemma items resolved):
  1. Derived `DeepInterior` Case 3 (`DERIVATION.md` Section 4A Case 3), `MSYM` (`mid_err`, `phi_zjr`, `h_sq`, `psi_s` in `DERIVATION.md` Section 3), and the exact `T2` `M1` divided-difference identities `Phi_k(z_a) = ((r_far - z_a) D_k(b, c) - (a - z_a) D_k(a, r_near)) / (r_far - a)` and `Psi_k(z_a, z_m) = [x, y; (zeta - z_m) zeta^k] + (a - z_a) Phi_k(z_m)` (`DERIVATION.md` Section 4B, `verify.cpp:1487-1499`).
  2. Removed all unused `ConjSpace` simp lemmas in `Defs.lean` and deduplicated `factor_comm_local` -> `linear_factor_comm` in `LargeU.lean` (verified `TOTAL_UNUSED_PUBLIC = 0` and 0 unused `private` declarations via compiled kernel proof-term reachability).
  3. Added the `k_lo > D0` non-singleton compact band check directly to `validate_grid_invariants` (`verify.cpp:428-430`), clarified `DERIVATION.md` Section 6 diagnostic `float` formatting, and synced `manifest.toml` SHA-256 digests.

## Next Steps

- Monitor GitHub Actions CI and Review #7 on PR #783 (`7e39da0b07c1`) until merge (do not close PR #783 without explicit human approval); mark `solved` and clean up worktree once merged.
