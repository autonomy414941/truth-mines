# Four-Dimensional Hadwiger Covering and Illumination (`hadwiger-covering-d4`)

## Verified Landscape (2026-12-09)

- **General 4D convex bodies (`H_4 <= 92`)**: Ali Uyar (2026-12-05, `doi:10.5281/zenodo.24852143`) improves the published Prymak-Shepelska bound `H_4 <= 96` (`doi:10.1007/s00022-020-00554-3`) to `H_4 <= 92` via an extreme maximum-determinant width frame (`<= 4` exceptional facets), 2-skeleton facet filling, an 89-box strict cover (`89 + 3 = 92` for `<= 3` exceptional facets), and an 88-box quarter-grid retreat (`88 + 4 = 92` for `4` exceptional facets).
- **Centrally symmetric 4D convex bodies (`H_4^s <= 32`)**: Andriy Prymak (2026-12-02, `hexagon:2612.00234v1`) proves `H_4^s <= 32` using a centre-preprocessed minimum-volume circumscribed parallelotope `[-1, 1]^4`, showing `C^* = {x : ||x||_1 <= 1} \ {+-e_i} subset int(K)` so the 32 cube-edge midpoints illuminate `[-1, 1]^4 \ {+-1}^4`, then tilting 7 antipodal pairs along a spanning tree rooted at an exterior cube vertex. Qian Peng and Peiwei Wu (2026-12-06, `doi:10.5281/zenodo.24898215`) prove `I(K) <= 30` for `L <= 2 + 10^{-26}` and `L >= 14/5`, leaving `2 + 10^{-26} < L < 14/5` open and exhibiting bodies near `L = 2` with indispensable exterior edge-midpoint directions.

## Verified Structural Results and Obstructions

1. **Sharp 88-box area lower bound for 2-skeleton axis-box covers**:
   The 24 unit-square 2-faces of `[0, 1]^4` have total 2D area `24`. Any axis-parallel box `prod_{k=1}^4 [l_k, r_k] subset [0, 1]^4` of side-sum `sum_{k=1}^4 s_k <= 1` covers at most `sum_{1 <= a < b <= 4} s_a s_b <= 3/8` area if it contains one of the 16 cube vertices (equality uniquely at `s_1 = s_2 = s_3 = s_4 = 1/4`, at most one box per vertex when `s_k < 1/2`) and at most `s_4 (s_1 + s_2 + s_3) <= 1/4` area otherwise. Hence any side-sum-`<= 1` axis-box cover of the 2-skeleton of `[0, 1]^4` requires at least `16 + ceil((24 - 16 * 3/8) / (1/4)) = 88` boxes, with zero 2D area slack.

2. **Closed-form 64-fold symmetric 88-box quarter-grid cover**:
   Assigning `omit_axis(f) = (f + 1) mod 4` to each edge of `[0, 1]^4` with free coordinate `f in Z/4` gives an explicit 4-family 88-box cover of all 24 unit squares with nominal side-sum `1` (`16` corner `(1/4)^4` boxes, `32` edge boxes of widths `(1/2, 1/4, 1/4, 0)`, `8` central `[1/4, 3/4]^2` boxes on the diagonal 2-face pairs `{0, 2}` and `{1, 3}`, and `32` half-strip `[0, 1/2] x [1/4, 3/4]` / `[1/2, 1] x [1/4, 3/4]` boxes on the adjacent 2-face pairs `{f, (f + 1) mod 4}`), invariant under `Z/4 |x (Z/2)^4` of order 64. This eliminates the 89-box `StrictBoxes` table completely.

3. **Unconditional Case-1 reduction (`<= 3` exceptional facets) from 92 to 91**:
   Every box in the 88-box cover has at least two side lengths `>= 1/4`, so for any three coordinates `{i_1, i_2, i_3}`, `w_{i_1} + w_{i_2} + w_{i_3} >= 1/4`. When at most three facets (reflected to `x_1 = 1, x_2 = 1, x_3 = 1`) are exceptional, retreating only along those three axes to `[0, 1 - delta]^3 x [0, 1]` scales every box's side-sum to `1 - delta * (w_1 + w_2 + w_3) <= 1 - delta / 4 < 1` while keeping the compact contact sets on all five unretreated facets intact (disjoint from `{x_1 = 1} U {x_2 = 1} U {x_3 = 1}` because exceptional contacts lie in facet relative interiors). Adding at most 3 inward cap directions covers `K` with `88 + 3 = 91` smaller homothets.

4. **Non-optimality of Uyar's Remark 2.3 witness and true max-determinant 25-vertex replacement**:
   The 36-vertex rational polytope in Uyar's Remark 2.3 (`c_i = (12, 4, 4, 4)/12`, lower boxes `{0} x [3/12, 5/12]^3`) has `max_{u_1..u_4 in (K - K)^o} |det(u_1, u_2, u_3, u_4)| approx 5.8413 > 1`, and in its true extreme maximum-determinant width frame has zero singleton facet contacts. A genuine extreme maximum-determinant width-frame witness with four pairwise incompatible sharp upper contacts is the 25-vertex rational polytope
   `K_tips = { x in [0, 1]^4 : x_1 + x_2 + x_3 + x_4 <= 2 and |x_i - x_j| <= 2/3 for all 1 <= i < j <= 4 }`,
   which satisfies `max_{u_1..u_4 in (K_tips - K_tips)^o} |det| = 1`, `K_tips cap {x_i = 1} = {c_i}` at `c_i = (1/3)(1, 1, 1, 1) + (2/3) e_i`, and `(3/4)(e_i - e_j) in (K_tips - K_tips)^o` witnessing `(3/4)(e_i - e_j) . (c_i - c_j) = 1` for all 6 pairs `i < j`.

5. **Obstructions on Case-2 (`4` exceptional facets) free-tip arguments**:
   - *Single-tip evasion*: A single tip can strictly evade all 88 quarter-grid box directions in a true `max_det((K - K)^o) = 1` Case-2 body (shaving `[0, 1]^4` at one tip `c_i = (1/2)(1, 1, 1, 1) + (1/2) e_i` by the active cross-polytope cone keeps `max_det = 1`), blocking `H_4 <= 88` via fixed-cover free tips.
   - *Two-Hadamard insufficiency*: At `c_i = (1/2)(1, 1, 1, 1) + (1/2) e_i`, bilinear optimization over supporting cones blocking all 88 box directions at all 4 tips simultaneously achieves `prod_{r=1}^4 width_{h_r}(K) > 24.7 > 16` for both the even-parity and odd-parity `4 x 4` Hadamard matrices `H_even` and `H_odd`, so fixed Hadamard 4-tuples alone cannot certify `max_det((K - K)^o) > 1`.

## Open Hypothesis for Next Turn (`H_4 <= 91`)

- **Case-2 Free-Tip Conjecture**: For every Case-2 convex body `K subset [0, 1]^4` in an extreme maximum-determinant width frame (`max_det((K - K)^o) = 1`) with four relative-interior upper contacts `c_1, c_2, c_3, c_4` and full unit chords `[c_i - e_i, c_i] subset K`, at least one `c_i` is illuminated at `delta = 0` by one of the 88 directions `d_m(0) = q_{center, m} - sum_{k=1}^4 w_{m, k} (c_k - (1/2) e_k)` of the 64-fold symmetric 88-box cover (which by openness of illumination and `d_m(delta) -> d_m(0)` eliminates the fourth cap light and yields `H_4 <= 91`).
- **Evidence**: By lossless `K_max` monotonicity (`K subset K_max = [0, 1]^4 cap bigcap {u . x <= u . c_i}` implies `max_det((K_max - K_max)^o) <= 1`), testing `K_max` is necessary and sufficient. On the 8-point chord hull `P_0(c) = {c_i, c_i - e_i}` alone (without using `max_det = 1`), `0 / 5000` uniform samples in `(0, 1)^{12}` evade all 88 boxes at all 4 tips (analytically for symmetric `t > 3/4` via `[3/4, 1]^4`), leaving only a small interior region `S_0 subset [0.26, 0.70]^{12}` around `c_i[j] = 1/2` plus isolated boundary points `t in {1/4, 1/3, 3/4}`. Inside `S_0`, `max_det((K_max - K_max)^o) >= 1.4428 > 1` across all tested configurations, and 12-round cutting-plane column generation at `t = 1/2` produces a 13-matrix (`52`-direction) polar minimax certificate with lower bound `1.181 > 1`.
- **Concrete next-turn tasks**: Either (a) compress and certify a finite polar-minor Positivstellensatz / interval branch-and-bound certificate over `S_0` (`TruthMines/Core/IntervalBnB.lean`) together with clean-room Lean 4.35.0 formalization of the maximum-determinant width frame, 2-skeleton facet filling, 3-axis partial retreat, and 64-fold symmetric 88-box cover to prove `H_4 <= 91`, or (b) formalize `H_4^s <= 32` / attack the `2 + 10^{-26} < L < 14/5` gap for `H_4^s <= 30`.

## Lean 4.35.0 Formalization Checkpoint (2026-12-09)

Six clean-room Lean 4.35.0 modules (`3,313` lines, zero `sorry`, zero `native_decide`, standard axioms only) are formalized and compiled under `TruthMines/HadwigerCoveringFourDim/`:
1. `IlluminationAndHomothets.lean` (`coveredBySmallerHomothets_of_illuminatedBy`, `illuminatedBy_of_affineEquiv`, `no_common_illuminating_direction_of_width_one`).
2. `SymmetricQuarterBoxCover.lean` (`symmetricQuarterBox`, `symmetricQuarterBox_threeAxis_width_ge_quarter`, `scaled_symmetricQuarterBox_covers_twoSkeleton`).
3. `TwoSkeletonAreaObstruction.lean` (`box_twoSkeletonArea_bounds`, `eighty_eight_boxes_area_lower_bound`, `symmetricQuarterBox_unique_vertex_cover`).
4. `MaxDetIncompatibleTipsWitness.lean` (`K_tips`, `unitBall_subset_K_tips_sub_K_tips`, `abs_det_le_one_on_polar_K_tips`, `four_tips_need_four_distinct_directions` — upgrading the 25-vertex polar witness to an algebraic 30-vertex Euclidean-ball-containing witness).
5. `SkeletonFacetFilling.lean` (`chordBoxDir_illuminates_box`, `facet_illuminated_of_twoSkeleton_cover`, `orthotope_illuminated_of_boundary_cover`).
6. `MaxDetWidthFrame.lean` (`exists_extreme_maxDet_frame`, `not_both_opposite_facets_exceptional`, `exists_normalized_maxDet_body`).

### Remaining Assembly for Next Turn
- Add `ThreeAxisPartialRetreat.lean` combining `MaxDetWidthFrame`, `SkeletonFacetFilling`, `SymmetricQuarterBoxCover` (3-axis retreat for `3` exceptional facets, 4-axis retreat for `H_4 <= 92`), and the verified `D = 4096` dyadic 89-box strict cover (`max_sideSum = 4095/4096 < 1`, obtained by splitting corner box `0` of `symmetricQuarterBox` and LP boundary relaxation) to close `<= 3` exceptional facets unconditionally at `91`, and attack the multi-matrix polar cutting-plane certificate for `CaseTwoFreeTip` on `S_0 subset [0.26, 0.70]^{12}` (`S_4`-orbit union tested: `P_0(c)` still has margin `-0.0737` and `H_even` bilinear product `33.65 > 16`, confirming multi-matrix polar cuts are essential).
