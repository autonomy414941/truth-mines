# Shifted Mixed Lonely Runner Parameter Spaces (Jensen 2026, Open Question 5)

Status: open
Branch: shifted-mixed-lonely-runner

## Target

Alathea Jensen, *Mixed thresholds in the Lonely Runner Conjecture*, `arXiv:2605.27941v1` (May 27, 2026), Section 5, Open Question 5 (p. 21):
adapting zonotopal covering-radius methods (Henze & Malikiosis 2017; Alcantara, Criado & Santos `arXiv:2506.13379v1`, 2025) to mixed thresholds (`shiftedMixedLonelinessParamSpace k`, `SMLPS_k`) and determining how Questions 2, 3, and 4 transform under arbitrary initial runner positions.

## Verified Prior-Art Status

All 13 live prior-art venues checked (`complete=true`, zero hits on Question 5 / `SMLPS_k`; external miners only cover unshifted Questions 2 and 4).

## Complete Mathematical Proofs Ready for Lean 4 Implementation

1. **Zonotope Covering Equivalence & Upper-Face Collapse (`ShiftedZonotope.lean`)**:
   - Scale invariance under `g > 0`: `HoldsShiftedMixedLRCOn d (g • s) ↔ HoldsShiftedMixedLRCOn d s`.
   - For primitive `s : Fin k → ℕ` (`gcd = 1`) and any surjective integer matrix `U : ℤ^k → ℤ^{k-1}` with `ker_ℤ U = ℤ s` (constructed explicitly by iterated extended-gcd reduction), `HoldsShiftedMixedLRCOn d s` holds iff `Z(U, d) = {∑ λ_i u_i : |λ_i| ≤ (1 - 2 d_i)/2}` covers `ℝ^{k-1} / ℤ^{k-1}`.
   - Upper-face collapse for `k ≥ 2`: `d ∈ SMLPS_k → ∀ i, d i < 1/2`.
   - 2D shift-invariance: `SMLPS_2 = MLPS_2 = {d ∈ (0, 1/2]^2 : 2 d_0 + d_1 ≤ 1 ∧ d_0 + 2 d_1 ≤ 1}`.

2. **Reversal of Question 3 at `k = 3` & Strict Inclusion `SMLPS_k ⊂ MLPS_k` (`k ≥ 3`)**:
   - Unconditional membership `c_3 = (1/4, 1/4, 1/4) ∈ SMLPS_3` (via Bezout periodic grid when `gcd(s_i, s_j) ≥ 2`, coprime 2-interval overlap `L_ov ≥ min(1/(2 s_1), (s_0 + s_1 - 2)/(4 s_0 s_1)) ≥ 1/(2 s_2)` for all pairwise-coprime `1 ≤ s_0 < s_1 < s_2` except `(1, 2, 3)`, plus direct check on `(1, 2, 3)`), together with `IsShiftedCoordUpperBoundary c_3` and `c_3 ∈ frontier (SMLPS_3)`.
   - Two explicit-shift necessary inequalities on `(1, 2, 3)` for sorted `d_0 ≥ d_1 ≥ d_2` in `SMLPS_3`:
     (i) `6 d_0 + 3 d_1 + 2 d_2 ≤ 3` (adjacent single bad arcs of speeds 2 and 3 covering `[0, 1 - 2 d_0]`);
     (ii) `3 d_1 + 2 d_2 > 1 → 3 d_0 + d_2 ≤ 1` (1-gap bridge of two speed-3 bad arcs by one speed-2 bad arc).
   - Coordinate-sum bound: if `3 d_1 + 2 d_2 > 1`, then `d_2 ≤ 1/4` and `d_0 + d_1 + d_2 ≤ (2/3)(3 d_0 + d_2) + (1/3) d_2 ≤ 3/4` with equality iff `d = (1/4, 1/4, 1/4)`; if `3 d_1 + 2 d_2 ≤ 1`, then `d_0 + d_1 + d_2 = (1/6)(6 d_0 + 3 d_1 + 2 d_2) + (7/30)(3 d_1 + 2 d_2) - (1/5)(d_1 - d_2) ≤ 11/15 < 3/4`.
   - Immediate consequences: `c_3 ∉ convexHull ℝ (SMLPS_3 \ {c_3})` (reversing unshifted Question 3 at `k = 3`), and `SMLPS_k ⊂neq MLPS_k` for all `k ≥ 3`.

3. **Non-Convexity of `SMLPS_k` for All `k ≥ 3` (`smlps_not_convex`)**:
   - Endpoints `P_1' = (17/50, 1/25, 19/100)` and `P_2' = (31/125, 31/125, 31/125)` (or `(6/25, 6/25, 6/25)` with `P_1'' = (7/20 - 1/500, 1/25, 1/5 - 1/500)`), padded with `ε_k = η / (4 k)` on coordinates `≥ 3`:
     - For `P_1' = (17/50, 1/25, 19/100)`: `|A_0 ∩ A_2| ≥ 31/300 > 2/25 = 2 d_1` across all distinct `(s_0, s_2)` (`sum_ovLen_multi_unit_ge` handles all `a ≥ 2` and all `a = 1, b ≥ 4`, leaving only `(1, 2)` and `(1, 3)`), giving uniform 3-runner safe Lebesgue measure `≥ 7/300` on `[0, 1)`.
     - For `P_2' = (31/125, 31/125, 31/125)` (and `(6/25, 6/25, 6/25)`): 4-case uniform 3-runner safe Lebesgue measure bound combining `c_3 ∈ SMLPS_3` + Lipschitz for bounded `s_2`, `(1/3, 1/3) ∈ SMLPS_2` + Lipschitz + `sum_ovLen_multi_unit_ge` when `b_{01}` or `b_{02}` is bounded, and inclusion-exclusion inside `A_0` via `sum_ovLen_multi_unit_ge` when both `b_{01}, b_{02}` are large.
     - Their convex combination `(1/3) P_1' + (2/3) P_2'` has sorted first three coordinates `(209/750, 171.5/750, 134/750) = (418/1500, 343/1500, 268/1500)`, satisfying `3 y_1 + 2 y_2 = 1565/1500 > 1` and `3 y_0 + y_2 = 1522/1500 > 1`, hence `∉ SMLPS_k` by the `(1, 2, 3)` 1-gap bridge lemma.

4. **Finite Determination Contrast at `k = 3` (Open Frontier)**:
   - Unlike `MLPS_3`, numerical tests across all primitive triples up to `10` show points passing all triples `≤ 5` (`{1,2,3}, {1,2,4}, {1,2,5}, {1,3,4}, {2,3,5}`) suffer zero new exclusions on `6..10` (whereas `(0.391, 0.182, 0.05)` passes `{1,2,3}` and `{1,2,4}` but fails `{1,2,5}`). Record finite determination of `SMLPS_3` as an open frontier question in `Questions.lean`.

## Immediate Next Step

Write `Defs.lean` additions, `ShiftedZonotope.lean`, `ShiftedThreeDimAndNonConvex.lean`, `Questions.lean`, and `README.md` on `shifted-mixed-lonely-runner`, run `lake build`, `verify_lean.py`, `check_submission.py`, and live `check_prior_art.py`, and open a Ready PR.
