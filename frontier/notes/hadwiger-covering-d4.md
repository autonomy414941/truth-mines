# Four-Dimensional Hadwiger Covering and Illumination (`hadwiger-covering-d4`)

## Verified Landscape (2026-12-09)

- **General 4D convex bodies (`H_4 <= 92`)**: Ali Uyar (2026-12-05, `doi:10.5281/zenodo.24852143`) improves the published Prymak-Shepelska bound `H_4 <= 96` (`doi:10.1007/s00022-020-00554-3`) to `H_4 <= 92` via an extreme maximum-determinant width frame (`<= 4` exceptional facets), 2-skeleton facet filling, an 89-box strict cover (`89 + 3 = 92` for `<= 3` exceptional facets), and an 88-box quarter-grid retreat (`88 + 4 = 92` for `4` exceptional facets).
- **Centrally symmetric 4D convex bodies (`H_4^s <= 32`)**: Andriy Prymak (2026-12-02, `hexagon:2612.00234v1`) proves `H_4^s <= 32` using a centre-preprocessed minimum-volume circumscribed parallelotope `[-1, 1]^4`, showing `C^* = {x : ||x||_1 <= 1} \ {+-e_i} subset int(K)` so the 32 cube-edge midpoints illuminate `[-1, 1]^4 \ {+-1}^4`, then tilting 7 antipodal pairs along a spanning tree rooted at an exterior cube vertex. Qian Peng and Peiwei Wu (2026-12-06, `doi:10.5281/zenodo.24898215`) prove `I(K) <= 30` for `L <= 2 + 10^{-26}` and `L >= 14/5`, leaving `2 + 10^{-26} < L < 14/5` open and exhibiting bodies near `L = 2` with indispensable exterior edge-midpoint directions.

## Verified Structural Results and Obstructions

1. **Sharp 88-box area lower bound for 2-skeleton axis-box covers**:
   The 24 unit-square 2-faces of `[0, 1]^4` have total 2D area `24`. Any axis-parallel box `prod_{k=1}^4 [l_k, r_k] subset [0, 1]^4` of side-sum `sum_{k=1}^4 s_k <= 1` covers at most `sum_{1 <= a < b <= 4} s_a s_b <= 3/8` area if it contains one of the 16 cube vertices (equality uniquely at `s_1 = s_2 = s_3 = s_4 = 1/4`, at most one box per vertex when `s_k < 1/2`) and at most `s_4 (s_1 + s_2 + s_3) <= 1/4` area otherwise. Hence any side-sum-`<= 1` axis-box cover of the 2-skeleton of `[0, 1]^4` requires at least `16 + ceil((24 - 16 * 3/8) / (1/4)) = 88` boxes, with zero 2D area slack.

2. **Closed-form 64-fold symmetric 88-box quarter-grid cover & 89-box dyadic strict cover**:
   - Assigning `omit_axis(f) = (f + 1) mod 4` to each edge of `[0, 1]^4` with free coordinate `f in Z/4` gives an explicit 4-family 88-box cover `symmetricQuarterBox` of all 24 unit squares with nominal side-sum `1` and 3-axis width sum `>= 1/4` on every 3-coordinate subset.
   - Splitting corner box `0` (`[0, 1/4]^4`) into two halves and relaxing internal guillotine cuts on the dyadic grid `2^{-14}` produces an explicit 89-box cover `strictTwoSkeletonBox : Fin 89 -> QBox` with `sideSum <= 4095 / 4096 < 1` on `[0, 1]^4`, certified in the Lean kernel via 24 binary guillotine (`FaceKdTree`) trees without `native_decide`.

3. **Unconditional Case-1 theorem (`<= 3` exceptional facets => `91` smaller homothets) & unconditional `H_4 <= 92`**:
   - Retreating *only* the subset `E subset Fin 4` of exceptional upper facets `{x_j = 1}` by small `delta > 0` keeps all `8 - |E|` unretreated facet contact sets inside `Q_r` while producing at least two distinct interior points of `K` on every retreated facet `Q_r cap {z_j = 1 - delta}` (`exists_partial_retreat_decomposition`).
   - Combining `|E| <= 2` (`89` strict dyadic boxes + `2` cap slots = `91`) with `|E| = 3` (`88` quarter-grid boxes under 3-axis retreat + `3` caps = `91`) unconditionally proves `CoveredBySmallerHomothets K 91` whenever at least one upper facet is non-exceptional (`coveredBySmallerHomothets_ninety_one_of_le_three_exceptional`), and together with 4-axis retreat (`88 + 4 = 92`) establishes unconditional `H_4 <= 92` (`coveredBySmallerHomothets_ninety_two`) for all compact convex bodies `K subset R^4` with nonempty interior.

4. **Exact shared-tip polar duality (Subcase 2a) and complete master reduction to Subcase-2b Free-Tip Evasion**:
   - Two points `c_i, c_j in K` share a common illuminating direction `d != 0` if and only if `forall w in DiffPolar K, w . (c_i - c_j) < 1` (`shared_tip_direction_iff_polar_lt_one`), which holds automatically whenever `||c_i - c_j||_1 < 1` (`shared_tip_direction_of_manhattan_lt_one`) and yields `88 + 1 + 2 = 91` smaller homothets (`coveredBySmallerHomothets_ninety_one_of_shared_tip`).
   - Likewise, if any nominal quarter-box direction `nominalQuarterBoxDir a m` (`m : Fin 88`) illuminates any contact `c_i` at `delta = 0`, affine-linear continuity of `chordBoxDir` along uniform 4-axis retreat yields `88 + 3 = 91` smaller homothets (`coveredBySmallerHomothets_ninety_one_of_free_tip`).
   - `coveredBySmallerHomothets_ninety_one_master_reduction` reduces unconditional `H_4 <= 91` to proving inconsistency of **Subcase-2b Free-Tip Evasion**: `max_det(DiffPolar K) <= 1`, four unit chords `[a_k, a_k + e_k] subset K`, six polar vectors `w^{(i,j)} in DiffPolar K` with `w^{(i,j)} . (c_i - c_j) = 1` (`||c_i - c_j||_1 >= 1`), and simultaneous evasion `not (Illuminates K (nominalQuarterBoxDir a m) (c_i))` for all `4 x 88 = 352` pairs.

5. **Non-optimality of Uyar's Remark 2.3 witness, 30-vertex Euclidean-ball-containing witness `K_tips`, and obstructions**:
   - `MaxDetIncompatibleTipsWitness.lean` exhibits the 30-vertex rational polytope `K_tips` with `B_2^4(0, 1) subset K_tips - K_tips` (`max_det = 1`) and four pairwise incompatible singleton upper contacts (`w^{(i,j)} = (3/4)(e_i - e_j)`), confirming Subcase 2b itself is non-vacuous (though `K_tips` does *not* evade the 88 nominal quarter-box directions!).
   - On the 8-point chord hull `P_0(c)` alone, adding the six Subcase-2b polar constraints shrinks the 88-box evasion set to `0 / 500` uniform samples on `(0.05, 0.95)^{12}` and `6 / 500` (`1.2%`) inside `[0.25, 0.70]^{12}` (e.g., `c = [[1, 0.55, 0.377, 0.674], [0.274, 1, 0.471, 0.36], [0.405, 0.623, 1, 0.529], [0.477, 0.272, 0.599, 1]]` plus symmetric `t in {1/4, 1/2}`), confirming multi-matrix `max_det(DiffPolar K) <= 1` cuts remain essential on `S_{2b} subset [0.25, 0.70]^{12}`.
   - On centrally symmetric `H_4^s <= 30`, the valid preprocessed body `K = {x in [-1, 1]^4 : |x_1| + (1/3)|x_2 + x_3 + x_4| <= 1}` (`L = 3`, `max_det(K^o) = 1`, `C^* subset int(K)`) proves small perturbations of any 15-pair subset of `E` fail (`|a_1| < (a_2 + a_3 + a_4)/3` required at `(0, 1, 1, 1)`), so closing Peng-Wu's `2 + 10^{-26} < L < 14/5` gap requires large multi-edge reweightings (such as `a = (1, 1, 4, 4)` illuminating both `(0, 1, 1, 1)` and `(1, 0, 1, 1)`).

## Lean 4.35.0 Formalization Checkpoint (2026-12-09)

All eight clean-room Lean 4.35.0 modules (`5,396` lines, zero `sorry`, zero `native_decide`, zero serial-numbered identifiers in new modules, standard axioms `[propext, Classical.choice, Quot.sound]` only) pass `check-lean-claim --standalone --jobs 1` and `tools/check_submission.py --diff main --run-verifiers` (inherited `module` / `public import` headers normalized to standard `import` across all files so `audit_lean.lean` verifies full Mathlib proof terms cleanly):
1. `IlluminationAndHomothets.lean` (`359` lines)
2. `SymmetricQuarterBoxCover.lean` (`342` lines)
3. `StrictTwoSkeletonCover.lean` (`369` lines)
4. `TwoSkeletonAreaObstruction.lean` (`480` lines)
5. `MaxDetIncompatibleTipsWitness.lean` (`639` lines)
6. `SkeletonFacetFilling.lean` (`526` lines)
7. `MaxDetWidthFrame.lean` (`937` lines)
8. `PartialRetreatAndReductions.lean` (`1,744` lines)

### Concrete Next-Turn Target for `review/hadwiger-covering-d4` Promotion
- Prove `False` from the second disjunct (Subcase-2b Free-Tip Evasion) of `coveredBySmallerHomothets_ninety_one_master_reduction` via a certified finite multi-matrix polar-determinant `IntervalBnB` cover (`TruthMines/Core/IntervalBnB.lean`) over `(a, c)` (note `a_k[j] = c_k[j]` on `[c_k - e_k, c_k]`), which immediately discharges the second disjunct and yields unconditional `H_4 <= 91` (`CoveredBySmallerHomothets KInit 91`); OR close Peng-Wu's `2 < L < 14/5` gap via explicit large-reweighted 15-pair directions in Lean 4 to establish unconditional `H_4^s <= 30 < 32`. Before promoting to `review/`, also refactor any remaining serial-numbered helper identifiers (`p0`, `p1`, `u0`, `u1`, `K0`, `fin88ToIndex`) in the inherited 6 modules.
