# Four-Dimensional Hadwiger Covering Problem (`hadwiger-covering-d4`)

## Standing External Records (Checked December 2026)

- **General 4D convex bodies (`H_4`)**: Peer-reviewed record `H_4 <= 96` (A. Prymak and
  V. Shepelska, *J. Geom.* 111, 2020, article 42); unrefereed Lean 4.34.0 preprint `H_4 <= 92`
  (A. Uyar, December 5, 2026, Zenodo `10.5281/zenodo.24852143`). Target breakthrough: `H_4 <= 91`.
- **Centrally symmetric 4D convex bodies (`H_4^s`)**: Unconditional `H_4^s <= 32` (A. Prymak,
  December 2, 2026, `hexagonmath.org/2612.00234v1`); conditional `H_4^s <= 30` outside
  `2 + 10^{-26} < L < 14/5` (Q. Peng and P. Wu, December 6, 2026, Zenodo `10.5281/zenodo.24898215`).

## Verified Lean 4 Theorems on `wip/hadwiger-covering-d4`

All 16 modules in `TruthMines/HadwigerCoveringFourDim/` (20,648 lines; `0 sorry`, `0 native_decide`,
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

5. **Pair-Sum-`>= 1` / Skew-Symmetric `<= 1 / 48` Hypercube, Global `3`-vs-`1` Orthotope Branches & Hub-`diagFace` Determinant Machinery** (`ThreeVsOneConeObstruction.lean`):
   - `coveredBySmallerHomothets_ninety_one_pair_sum_ge_one_near_midpoint` & `coveredBySmallerHomothets_ninety_one_skew_symmetric_near_midpoint`: four-round `2 x 2` pinching (`d_four <= 1 / 100`, `o_four <= 1 / 49`, cofactor `>= 23 / 25`) proves unconditional `H_4 <= 91` across `|c p q - 1 / 2| <= 1 / 48` whenever `c p q + c q p >= 1` (`5.3x` wider per coordinate than `1 / 256`, covering all skew-symmetric perturbations `c p q + c q p = 1`).
   - `coveredBySmallerHomothets_ninety_one_of_threeVsOne_global_branches`: closed-form boundary-perturbation witnesses on `diagFace`, `adjFace`, `(2 3)`-permuted `adjFace`, and `outer_corner` prove unconditional `H_4 <= 91` on the asymmetric `3`-vs-`1` cone across `(0, 1 / 256) union (1 / 8, 1 / 6) union (1 / 6, 1 / 4) union (1 / 4, 1 / 2)` for all `0 <= alpha <= 1`, and across all `0 < eps < 1 / 6` whenever `alpha * (3 - 12 * eps) < 1` (in particular for all `0 <= alpha < 1 / 3`).
   - `threeVsOne_inner_ring_deficit_eq`, `threeVsOne_hub_offDiag_sum_abs_le`, `threeVsOne_corner_three_active_positive_sum_le` & `coveredBySmallerHomothets_ninety_one_of_threeVsOne_high_alpha_small_eps`: exact off-diagonal-free inner-ring deficit `(4 * eps) / (1 + 2 * eps)`, zero-round off-diagonal sum pinching `|w p + w q| <= 1 + (4 * eps) / (1 + 2 * eps)`, and `corner_3` + hub `6`-pair coupling closing the high-`alpha` cone `0 <= eps <= 1 / 80, 7 / 8 <= alpha <= 1`.
   - `threeVsOne_hub_diagFace_avg_det_le_one`, `threeVsOne_symmetric_hub_avg_det_eq`, `threeVsOne_hub_diagFace_active_avg_sum_le` & `threeVsOne_extract_diagFace_triplet_blockers`: formalizes the `S_3`-symmetric tip-`3` `diagFace` triplet average determinant bound `|det(rZero, rOne, rTwo, (uZero + uOne + uTwo) / 3)| <= 1`, exact `(q + bp)^2` cofactor factorization, and non-symmetric averaged active-positive bound.

6. **Critical Hyperplanes `{1 / 8, 1 / 6, 1 / 4}`, Full `[1 / 8, 1 / 2) x [0, 1]` Closure & General `12`D Partition** (`ThreeVsOneCriticalAndGlobalPartition.lean`):
   - `coveredBySmallerHomothets_ninety_one_of_threeVsOne_sharp_adjFace_branch` & `coveredBySmallerHomothets_ninety_one_of_threeVsOne_eighth_to_sixth`: sharp quadratic `adjFace` orthotope boundary `1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps)` overlaps `alpha * (3 - 12 * eps) < 1` via `(8 * eps - 1) * (10 * eps - 3) < 0` to close 100% of `1 / 8 < eps < 1 / 6, 0 <= alpha <= 1`.
   - `coveredBySmallerHomothets_ninety_one_of_threeVsOne_quarter_critical`, `coveredBySmallerHomothets_ninety_one_of_threeVsOne_sixth_critical` & `coveredBySmallerHomothets_ninety_one_of_threeVsOne_eighth_critical`: closes all three critical hyperplanes across `0 <= alpha <= 1` — `(2 3)`-permuted `adjFace` (`0 <= alpha < 1`) + `corner` (`alpha = 1`) at `eps = 1 / 4`; five-box Farkas-rigid ray uniqueness (`det >= 9 / 8 > 1` across `0 <= alpha < 1`) + `corner` (`alpha = 1`) at `eps = 1 / 6`; and `diagFace` (`alpha < 2 / 3`), sharp `adjFace` (`alpha > 2 / 3`), plus a non-symmetric `3 x 3` + `4 x 4` multilinear determinant contradiction (`1024 / 875 > 1` and `58 / 2625 > 0`) at the double-critical apex `(1 / 8, 2 / 3)`.
   - `coveredBySmallerHomothets_ninety_one_of_threeVsOne_ge_eighth` & `coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window`: unifies unconditional `H_4 <= 91` across 100% of `[1 / 8, 1 / 2) x [0, 1]` and reduces the entire `3`-vs-`1` cone `(0, 1 / 2) x [0, 1]` to the compact sub-eighth triangle `1 / 256 <= eps < 1 / 8`, `1 / (3 - 12 * eps) <= alpha <= 1`, `6 * eps + 4 * alpha * eps * (1 - 2 * eps) <= 1` (minus `[1 / 256, 1 / 80] x [7 / 8, 1]`).
   - `polar_pair_parallel_slab_bounds`, `polar_exists_outer_tilted_row_near_midpoint` & `coveredBySmallerHomothets_ninety_one_of_general_corner_cone`: establishes universal `12`D parallel-slab trapping `w . c_q <= w . y <= w . c_p`, the near-midpoint outer-tilted row dichotomy (`sum_{j != i} c_{i,j} <= 3 / 2`, `< 3 / 2` whenever any row exceeds `3 / 2`), and unconditional `H_4 <= 91` on four disjoint `12`-dimensional open asymmetric corner hypercubes (`|c_{i,j} - 1 / 4| < 1 / 20`, `|c_{h,j} - 3 / 4| < 1 / 20`).

7. **Sub-Eighth `3`-vs-`1` Staircase (`0 < eps <= 1 / 48` Universal, `1 / 40`, `1 / 36`, `1 / 32`) & General `12`D Open Diagonal Tubes** (`ThreeVsOneSubEighthAndGlobalTubes.lean`):
   - `threeVsOne_diagFaceUpperThree_blocker_structure` & `threeVsOne_diagFaceUpperThree_active_positive_ge`: unpermuted tip-`3` upper-facet box `[1 / 4, 3 / 4] x {0} x [1 / 4, 3 / 4] x {1}` forces `0 < u 1`, `0 <= u 0 + u 2`, and `68 / 67 <= max (u 0) 0 + u 1 + max (u 2) 0 + u 3` across `0 < eps <= 1 / 8, 0 <= alpha <= 1` without `S_4` permutations or `Q_K` cross-truncation.
   - `threeVsOne_hub_inner_ring_linear_pinch`, `threeVsOne_hub_offDiag_sum_init_le` & `threeVsOne_asymmetric_active_positive_det_bounds`: couples zero-round hub-vs-inner-ring linear `2 x 2` pinching `((1 - 2 * eps) / (1 + 2 * eps)) * (-w i) - w k <= 1` with a sign-aware two-branch `4 x 4` / `3 x 3` cofactor determinant obstruction.
   - `coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_forty_eighth`, `coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_third_fortieth`, `coveredBySmallerHomothets_ninety_one_of_threeVsOne_high_alpha_thirty_sixth`, `coveredBySmallerHomothets_ninety_one_of_threeVsOne_top_alpha_thirty_second` & `coveredBySmallerHomothets_ninety_one_of_threeVsOne_expanded_master`: proves unconditional `H_4 <= 91` across `100%` of `0 < eps <= 1 / 48, 0 <= alpha <= 1` (`5.33x` wider than `< 1 / 256`), `0 < eps <= 1 / 40` on `2 / 3 <= alpha <= 1`, `0 < eps <= 1 / 36` on `7 / 8 <= alpha <= 1`, and `0 < eps <= 1 / 32` on `15 / 16 <= alpha <= 1`, compressing the remaining open `3`-vs-`1` window to `1 / 48 < eps < 1 / 8`.
   - `diagonalOpenTubeRadius_pos`, `coveredBySmallerHomothets_ninety_one_of_general_diagonal_open_tube` & `coveredBySmallerHomothets_ninety_one_of_general_adjFace_cone`: promotes the `1`D symmetric-contact closures to explicit `12`-dimensional open `l_infty`-tubes in `(0, 1)^{12}` around every `t in (0, 1) \ {1 / 4, 1 / 3}`, and closes four `S_4`-hub-indexed `12`-dimensional open asymmetric `adjFace` hypercubes around `(3 / 10, 7 / 10)`.

8. **Critical `12`D Open Balls at `t = 1 / 4` & `t = 1 / 3`, Unbroken `t in (0, 1)` `12`D Open Diagonal Tube & Global `12`D High-Pair / `diagFace` Cones** (`CriticalBallsAndFullDiagonalTube.lean`):
   - `polar_coord_abs_le_one` & `abs_det_four_sub_le`: proves `|w k| <= 1` for every `w in PolarPool` and a universal `4 x 4` row-telescoping determinant Lipschitz bound `|det(row) - det(ideal)| <= 2592 * eta` for vectors bounded by `3`.
   - `not_hasSubcaseTwoBPolarCertificate_of_general_quarter_ball`, `coveredBySmallerHomothets_ninety_one_of_general_quarter_ball`, `not_hasSubcaseTwoBPolarCertificate_of_general_third_ball` & `coveredBySmallerHomothets_ninety_one_of_general_third_ball`: perturbs the five-box `256 / 189 > 1` obstruction at `t = 1 / 4` and the six-box `27 / 16 > 1` obstruction at `t = 1 / 3` across explicit `12`-dimensional open `l_infty`-balls `|c_{j,k} - 1 / 4| < 1 / 4194304` and `|c_{j,k} - 1 / 3| < 1 / 4194304` without `S_4` permutations.
   - `fullDiagonalOpenTubeRadius_pos` & `coveredBySmallerHomothets_ninety_one_of_general_full_diagonal_open_tube`: removes both critical exceptions `{1 / 4, 1 / 3}` to establish an unbroken `12`-dimensional open `l_infty`-neighborhood around **every** diagonal parameter `t in (0, 1)`.
   - `coveredBySmallerHomothets_ninety_one_of_general_high_pair_cone` & `coveredBySmallerHomothets_ninety_one_of_general_diagFace_cone`: closes six large `12`-dimensional open high-pair polyhedral cones (`1 < c_{i,j} + c_{j,i} - sum_{r != i, j} |c_{i,r} - c_{j,r}|`) and four `S_4`-hub-indexed `12`-dimensional open asymmetric `diagFace` hypercubes around `(3 / 8, 1 / 2)` (`|c_{i,j} - 3 / 8| < 1 / 1024`, `|c_{h,j} - 1 / 2| < 1 / 1024`).

9. **Four `S_4`-Hub `12`D Open Polar Balls Around `(3 / 8, 7 / 12)` & Universal Near-Eighth Band Closure** (`DoubleCriticalApexBallsAndNearEighthBand.lean`):
   - `not_hasSubcaseTwoBPolarCertificate_of_general_double_critical_apex_hub_three`, `not_hasSymmetricGroupPolarCertificate_of_general_double_critical_apex_ball` & `coveredBySmallerHomothets_ninety_one_of_general_double_critical_apex_ball`: perturbs the non-symmetric `(wZero, wOne, wTwo, uDF)` determinant contradiction across four `S_4`-hub-indexed `12`-dimensional open `l_infty`-balls (`|c_{i,j} - 3 / 8| < 1 / 1073741824`, `|c_{h,j} - 7 / 12| < 1 / 1073741824`) without `S_3` symmetry.
   - `coveredBySmallerHomothets_ninety_one_of_threeVsOne_near_eighth_band`: glues `diagFace_branch`, `sharp_adjFace_branch`, and the `12`D apex open ball to close `100%` of `0 <= alpha <= 1` across `1 / 8 - 1 / 2147483648 < eps <= 1 / 8`, eliminating the singular `eps -> 1 / 8` corner of the `3`-vs-`1` window.

10. **Critical `diagFace` Boundary Arc (`255 / 2048 <= eps <= 1 / 8`) & Two-Variable Coupled-Cofactor Staircase (`1 / 45` Universal, `1 / 36`, `1 / 32`, `1 / 29`)** (`CriticalDiagFaceArcAndCoupledStaircase.lean`):
    - `not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_critical_diagFace_curve` & `coveredBySmallerHomothets_ninety_one_of_threeVsOne_critical_diagFace_curve`: closes the continuous critical lower boundary curve `alpha = 1 / (3 - 12 * eps)` across `255 / 2048 <= eps <= 1 / 8` without `S_4` permutations.
    - `coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_forty_fifth`, `coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_third_thirty_sixth`, `coveredBySmallerHomothets_ninety_one_of_threeVsOne_high_alpha_thirty_second`, `coveredBySmallerHomothets_ninety_one_of_threeVsOne_top_alpha_twenty_ninth` & `coveredBySmallerHomothets_ninety_one_of_threeVsOne_coupled_master`: introduces separate `(dP, dQ)` hub/diagonal deficit pinching, coupled hub-sum `4 x 4` cofactors, and the `(wOne, u)` `2 x 2` column-`(1, 3)` minor to close `0 < eps <= 1 / 45` for all `0 <= alpha <= 1`, `0 < eps <= 1 / 36` on `[2 / 3, 1]`, `0 < eps <= 1 / 32` on `[7 / 8, 1]`, and `0 < eps <= 1 / 29` on `[15 / 16, 1]`, compressing the remaining open `3`-vs-`1` region to `1 / 45 < eps <= 1 / 8 - 1 / 2147483648` outside those closed strips and arc.
