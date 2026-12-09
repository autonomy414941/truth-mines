# Four-Dimensional Hadwiger Covering Problem (`hadwiger-covering-d4`)

## Standing External Records (Checked December 2026)

- **General 4D convex bodies (`H_4`)**: Peer-reviewed record `H_4 <= 96` (A. Prymak and
  V. Shepelska, *J. Geom.* 111, 2020, article 42); unrefereed Lean 4.34.0 preprint `H_4 <= 92`
  (A. Uyar, December 5, 2026, Zenodo `10.5281/zenodo.24852143`). Target breakthrough: `H_4 <= 91`.
- **Centrally symmetric 4D convex bodies (`H_4^s`)**: Unconditional `H_4^s <= 32` (A. Prymak,
  December 2, 2026, `hexagonmath.org/2612.00234v1`); conditional `H_4^s <= 30` outside
  `2 + 10^{-26} < L < 14/5` (Q. Peng and P. Wu, December 6, 2026, Zenodo `10.5281/zenodo.24898215`).

## Verified Lean 4 Theorems on `wip/hadwiger-covering-d4`

All 10 modules in `TruthMines/HadwigerCoveringFourDim/` (9,885 lines; `0 sorry`, `0 native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]`) establish:

1. **Unconditional `H_4 <= 92`** (`coveredBySmallerHomothets_ninety_two`) and unconditional
   **`91`-homothet covering** for every body with `<= 3` exceptional upper facets, every Case-2
   Subcase-2a body, and every Free-Tip Case-2 body (`PartialRetreatAndReductions.lean`).
2. **Pure Finite-Dimensional Polar Master Reduction** (`SubcaseTwoBAlgebraicObstruction.lean`):
   - Uniqueness of Case-2 upper contacts forces `a_k = c_k - e_k`, collapsing `(a, c)` from 24
     parameters to the 12 off-diagonal entries `c in (0, 1)^{12}`, with exact open-orthotope
     interior decomposition `int Q_gamma(c) subseteq int K` for all simplex weights `gamma`.
   - `exists_blocking_diffPolar_of_not_illuminates` eliminates all topological predicates from
     `coveredBySmallerHomothets_ninety_one_pure_polar_reduction`, reducing `H_4 <= 91` to refuting
     `HasSubcaseTwoBPolarCertificate c`.
3. **Unconditional `H_4 <= 91` Across Three Major Subcase-2b Regimes**:
   - `coveredBySmallerHomothets_ninety_one_of_outer_corner_contact`: any Case-2 body with at least
     one contact `c_i` having off-diagonal entries in `(0, 1/4) union (3/4, 1)`.
   - `coveredBySmallerHomothets_ninety_one_near_midpoint`: the 12-dimensional open hypercube
     `|c_j(k) - 1/2| < 1 / 16384` (`k != j`) around the symmetric midpoint `C_{1/2}`, refuted by
     the 14-vector polar family `{e_k} union {w^{(0,j)}} union {u^{(0,1)}}` (`max |det| >= 6/5 - O(eps) > 1`).
   - `coveredBySmallerHomothets_ninety_one_of_symmetric_contacts`: **100% of symmetric-contact
     Case-2 bodies** (`c_j(k) = t` for every `t in (0, 1)`), combining `(0, 1/4)` corner
     illumination, `t = 1/4` polar determinant `256/189 > 1`, `(1/4, 1/3)` box-68 orthotope
     illumination, `t = 1/3` polar determinant `27/16 > 1`, `(1/3, 1/2)` box-54 orthotope
     illumination, `t = 1/2` midpoint obstruction `6/5 > 1`, and `(1/2, 1)` Subcase-2a shared tip.

4. **`S_4` 232-Box Master Polar Reduction, `2 x 2`-Minor Pinching & `< 1 / 256` Hypercube** (`SymmetricGroupAndPinchingObstructions.lean`):
   - `coveredBySmallerHomothets_ninety_one_symmetricGroup_polar_reduction`: lifts the 88-box blocking constraint simultaneously across all `24` coordinate permutations `sigma in S_4` (`232` distinct quarter-grid boxes) inside a single shared `(PointPool, PolarPool)`.
   - `polar_pair_sum_le_one_add_sq_near_midpoint` & `polar_total_offDiag_sum_le_six_near_midpoint`: `2 x 2` determinant pinching forces `c_{i,j} + c_{j,i} <= 1 + 384 * eps^2` (`24 * eps <= 1`) and `sum_{i != j} c_{i,j} <= 6` (`34 * eps <= 1`).
   - `coveredBySmallerHomothets_ninety_one_near_midpoint_wide`: combines two-round `2 x 2` pinching, active-positive cofactor selection (`<= -5/6`), and `Q_K` witness cross-truncation to expand the machine-verified 12D open midpoint hypercube from `1 / 16384` to `1 / 256` (`2^{72}` volume gain).
   - **Exact Hub-Pinching Blueprint for the Asymmetric `3`-vs-`1` Cone**: Numerical LP and adversarial polar diagnostics establish that the `3`-vs-`1` family (`c_{i,j} = 1/2 - eps` for `i in {0,1,2}`, `c_{3,j} = 1/2 + alpha * eps`) ceases to evade the `232` boxes by `eps = 0.125..0.130` (`evading alphas = []`), while across `eps in [1/256, 0.115]` the 6 hub pair vectors `{w^{(i,3)}, w^{(3,i)} : i = 0,1,2}` coupled with the `S_3`-symmetric triple of source-`3` central diagonal-face blockers `(d3_z0, d3_z1, d3_z2)` plus `corner_3` force `max |det| >= 1.027..1.232 > 1` without relying on the loose inner-triangle pairs.
