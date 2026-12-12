# Four-Dimensional Hadwiger Covering Architecture (`TruthMines/HadwigerCoveringFourDim`)

Clean-room Lean 4 formalization of the four-dimensional Hadwiger covering problem (`H_4`),
establishing an unconditional proof of `H_4 <= 92` together with a purely algebraic polar
determinant reduction and unconditional solutions of major Case-2 Subcase-2b regimes for `H_4 <= 91`.

## Module Overview (Pure-Kernel Verified Modules)

1. `IlluminationAndHomothets.lean` — Boltyanski-Hadwiger equivalence between covering by smaller
   positive homothets and boundary illumination, affine invariance, and width-1 shared-illumination
   obstructions.
2. `SymmetricQuarterBoxCover.lean` — Closed-form 64-fold symmetric 88-box cover of the 2-skeleton of
   `[0, 1]^4` (and any scaled 4D orthotope) with exact side-sum `1` and 3-axis width-sum `>= 1/4`
   (`symmetricQuarterBox_covers_unitTwoSkeleton`, `scaled_symmetricQuarterBox_covers_twoSkeleton`).
3. `StrictTwoSkeletonCover.lean` — Explicit 89-box dyadic cover of the 2-skeleton of `[0, 1]^4` on
   the `2^{-14}` grid with strict side-sum `<= 4095 / 4096 < 1`, certified by 24 `FaceKdTree`
   guillotine trees.
4. `TwoSkeletonAreaObstruction.lean` — Area lower bounds obstructing naive sub-88 axis-parallel box
   covers of the 2-skeleton.
5. `MaxDetIncompatibleTipsWitness.lean` — Explicit polytopal witnesses realizing pairwise
   incompatible upper contacts in a maximum-determinant width frame.
6. `SkeletonFacetFilling.lean` — Convexity and opposite-ray `S^3` tangent-limit promotion of
   2-skeleton illumination to full orthotope illumination whenever each facet contains at least two
   interior points.
7. `MaxDetWidthFrame.lean` — Compactness of `DiffPolar K` and existence of an invertible affine
   normalization `K subseteq [0, 1]^4` in an extreme maximum-determinant width frame (`|det| <= 1`)
   with four unit chords `[a_k, a_k + e_k] subseteq K` and non-exceptional lower facets `{x_k = 0}`.
8. `PartialRetreatAndReductions.lean` — Exact polar duality for shared tip illumination
   (`shared_tip_direction_iff_polar_lt_one`), selective partial-retreat engine
   (`exists_partial_retreat_decomposition`), unconditional `H_4 <= 92`
   (`coveredBySmallerHomothets_ninety_two`), `<= 3`-exceptional-facet `H_4 <= 91`
   (`coveredBySmallerHomothets_ninety_one_of_le_three_exceptional`), Subcase-2a `H_4 <= 91`,
   Free-Tip `H_4 <= 91`, and `coveredBySmallerHomothets_ninety_one_master_reduction`.
9. `SubcaseTwoBAlgebraicObstruction.lean` — Exact chord collapse `a_k = c_k - e_k`, zero-loss
   open-orthotope interior decomposition of `conv {c_k, c_k - e_k}`, outer-corner contact
   `H_4 <= 91` (`coveredBySmallerHomothets_ninety_one_of_outer_corner_contact`), elimination of
   `Illuminates` via width-1 blocking polar outer normals
   (`exists_blocking_diffPolar_of_not_illuminates` and
   `coveredBySmallerHomothets_ninety_one_pure_polar_reduction`), unconditional `H_4 <= 91` on the
   12-dimensional open midpoint hypercube `|c_j(k) - 1/2| < 1 / 16384`
   (`coveredBySmallerHomothets_ninety_one_near_midpoint`), and complete unconditional `H_4 <= 91`
   across all symmetric-contact Case-2 bodies (`c_j(k) = t` for all `t in (0, 1)`,
   `coveredBySmallerHomothets_ninety_one_of_symmetric_contacts`).

10. `SymmetricGroupAndPinchingObstructions.lean` — Full `S_4` coordinate-permutation invariance (`232` distinct quarter-grid boxes across `16` corners, `96` edges, `24` central diagonal faces, and `96` adjacent half-strip faces), `HasSymmetricGroupPolarCertificate` master reduction (`coveredBySmallerHomothets_ninety_one_symmetricGroup_polar_reduction`), `2 x 2`-minor off-diagonal pinching (`offDiag_mul_abs_le_of_pinching_minors`, `polar_pair_sum_le_one_add_sq_near_midpoint`, `polar_total_offDiag_sum_le_six_near_midpoint`), `Q_K` witness cross-truncation (`polar_witness_cross_truncation`), `S_4`-permuted central diagonal-face illumination (`coveredBySmallerHomothets_ninety_one_of_permuted_central_diagFace`), and unconditional `H_4 <= 91` on the widened 12D open midpoint hypercube `|c_j(k) - 1/2| < 1 / 256` (`coveredBySmallerHomothets_ninety_one_near_midpoint_wide`, `64x` wider per coordinate).

11. `ThreeVsOneConeObstruction.lean` — Pair-sum-`>= 1` and skew-symmetric (`c p q + c q p = 1`)
    widened 12D midpoint hypercube `|c p q - 1 / 2| <= 1 / 48`
    (`not_hasSubcaseTwoBPolarCertificate_pair_sum_ge_one_near_midpoint`,
    `coveredBySmallerHomothets_ninety_one_pair_sum_ge_one_near_midpoint`,
    `coveredBySmallerHomothets_ninety_one_skew_symmetric_near_midpoint`), global `S_4`-permuted
    orthotope branch closures on the asymmetric `3`-vs-`1` cone across
    `(0, 1 / 256) union (1 / 8, 1 / 6) union (1 / 6, 1 / 4) union (1 / 4, 1 / 2)` for all
    `0 <= alpha <= 1` and across all `0 < eps < 1 / 6` whenever `alpha * (3 - 12 * eps) < 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_global_branches`), exact inner-ring deficit
    `(1 - w i) + (1 + w j) = (4 * eps) / (1 + 2 * eps)` and zero-round off-diagonal sum pinching
    `|w p + w q| <= 1 + (4 * eps) / (1 + 2 * eps)` (`threeVsOne_inner_ring_deficit_eq`,
    `threeVsOne_hub_offDiag_sum_abs_le`), general `corner_3` + hub `6`-pair active-positive cofactor
    inequality and high-`alpha` closure `0 <= eps <= 1 / 80, 7 / 8 <= alpha <= 1`
    (`threeVsOne_corner_three_active_positive_sum_le`,
    `coveredBySmallerHomothets_ninety_one_of_threeVsOne_high_alpha_small_eps`), and the
    `S_3`-symmetric tip-`3` `diagFace` triplet average determinant inequality and exact
    factorization (`threeVsOne_hub_diagFace_avg_det_le_one`,
    `threeVsOne_symmetric_hub_avg_det_eq`, `threeVsOne_hub_diagFace_active_avg_sum_le`,
    `threeVsOne_extract_diagFace_triplet_blockers`).

12. `ThreeVsOneCriticalAndGlobalPartition.lean` — Sharp quadratic `adjFace` orthotope curve
    `1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps)` for `0 < eps < 1 / 6` and complete gluing of
    `diagFace union sharp adjFace` across `1 / 8 < eps < 1 / 6, 0 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_sharp_adjFace_branch`,
    `coveredBySmallerHomothets_ninety_one_of_threeVsOne_eighth_to_sixth`), complete unconditional
    `H_4 <= 91` across all three critical hyperplanes `eps = 1 / 4`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_quarter_critical`), `eps = 1 / 6` via
    five-box Farkas-rigid ray uniqueness (`9 / 8 > 1`) plus `alpha = 1` corner illumination
    (`not_hasSymmetricGroupPolarCertificate_of_threeVsOne_sixth_sub_one`,
    `coveredBySmallerHomothets_ninety_one_of_threeVsOne_sixth_critical`), and `eps = 1 / 8`
    including the double-critical apex `(1 / 8, 2 / 3)` refuted without `S_4` permutations by
    non-symmetric `3 x 3` + `4 x 4` multilinear determinant coupling (`1024 / 875 > 1` and
    `58 / 2625 > 0`, `not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_eighth_apex`,
    `coveredBySmallerHomothets_ninety_one_of_threeVsOne_eighth_critical`), complete unification of
    `[1 / 8, 1 / 2) x [0, 1]` and all regimes outside the compact sub-eighth polar triangle
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_ge_eighth`,
    `coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window`), and general
    `12`-dimensional parallel-slab trapping, near-midpoint outer-tilted row dichotomy, and four
    `S_4`-hub-indexed `12`-dimensional open asymmetric corner hypercubes
    (`polar_pair_parallel_slab_bounds`, `polar_exists_outer_tilted_row_near_midpoint`,
    `coveredBySmallerHomothets_ninety_one_of_general_corner_cone`).

13. `ThreeVsOneSubEighthAndGlobalTubes.lean` — Unpermuted tip-`3` upper-facet diagonal-face box
    `[1 / 4, 3 / 4] x {0} x [1 / 4, 3 / 4] x {1}` (`diagFaceUpperThreeIndex`) with exact
    `alpha`-independent contact direction `[-eps / 2, 1 / 2 - eps, -eps / 2, -(1 / 2 + eps)]`,
    blocker positivity `0 < u 1` and `0 <= u 0 + u 2`, and universal active-positive lower bound
    `68 / 67 <= max (u 0) 0 + u 1 + max (u 2) 0 + u 3` across `0 < eps <= 1 / 8, 0 <= alpha <= 1`
    (`threeVsOne_diagFaceUpperThree_blocker_structure`,
    `threeVsOne_diagFaceUpperThree_active_positive_ge`); forward hub monotonicity `0 <= w k - w i`,
    zero-round hub-vs-inner-ring linear pinching `((1 - 2 * eps) / (1 + 2 * eps)) * (-w i) - w k <= 1`,
    zero-round inner-ring sum bound `sum_{k != i, 3} v k <= (1 + 2 * epsMax) / (1 - 2 * epsMax)`,
    and sign-aware two-branch `4 x 4` / `3 x 3` asymmetric active-positive determinant inequalities
    (`threeVsOne_hub_coord_diff_nonneg`, `threeVsOne_hub_inner_ring_linear_pinch`,
    `threeVsOne_hub_offDiag_sum_init_le`, `threeVsOne_asymmetric_active_positive_det_bounds`);
    universal sub-eighth `3`-vs-`1` closure across `0 < eps <= 1 / 48` for all `0 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_forty_eighth`, `5.33x` wider than
    `< 1 / 256`), plus sub-eighth staircase closures `0 < eps <= 1 / 40` on `2 / 3 <= alpha <= 1`,
    `0 < eps <= 1 / 36` on `7 / 8 <= alpha <= 1`, `0 < eps <= 1 / 32` on `15 / 16 <= alpha <= 1`,
    and unified `3`-vs-`1` master theorem
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_third_fortieth`,
    `coveredBySmallerHomothets_ninety_one_of_threeVsOne_high_alpha_thirty_sixth`,
    `coveredBySmallerHomothets_ninety_one_of_threeVsOne_top_alpha_thirty_second`,
    `coveredBySmallerHomothets_ninety_one_of_threeVsOne_expanded_master`); and explicit
    `12`-dimensional open `l_infty`-tubes around every diagonal parameter
    `t in (0, 1) \ {1 / 4, 1 / 3}` together with four `S_4`-hub-indexed `12`-dimensional open
    asymmetric `adjFace` hypercubes around `(3 / 10, 7 / 10)` (`diagonalOpenTubeRadius_pos`,
    `coveredBySmallerHomothets_ninety_one_of_general_diagonal_open_tube`,
    `coveredBySmallerHomothets_ninety_one_of_general_adjFace_cone`).

14. `CriticalBallsAndFullDiagonalTube.lean` — Universal `4 x 4` polar determinant Lipschitz bound
    (`abs_det_four_sub_le`), polar coordinate bound `|w k| <= 1` (`polar_coord_abs_le_one`), and
    perturbed quarter-box chord/direction/halfspace toolkit; explicit `12`-dimensional open
    `l_infty`-balls of radius `1 / 4194304` around the critical diagonal parameters `t = 1 / 4`
    (`256 / 189 > 1`, `not_hasSubcaseTwoBPolarCertificate_of_general_quarter_ball`,
    `coveredBySmallerHomothets_ninety_one_of_general_quarter_ball`) and `t = 1 / 3` (`27 / 16 > 1`,
    `not_hasSubcaseTwoBPolarCertificate_of_general_third_ball`,
    `coveredBySmallerHomothets_ninety_one_of_general_third_ball`), completing an unbroken
    `12`-dimensional open `l_infty`-neighborhood `fullDiagonalOpenTubeRadius t > 0` around **every**
    diagonal parameter `t in (0, 1)` (`fullDiagonalOpenTubeRadius_pos`,
    `coveredBySmallerHomothets_ninety_one_of_general_full_diagonal_open_tube`); and global
    `12`-dimensional non-midpoint closures across six open high-pair polyhedral cones
    (`1 < c i j + c j i - sum_{r != i, j} |c i r - c j r|`,
    `coveredBySmallerHomothets_ninety_one_of_general_high_pair_cone`) and four `S_4`-hub-indexed
    `12`-dimensional open asymmetric `diagFace` hypercubes around `(3 / 8, 1 / 2)` (radius
    `1 / 1024`, `coveredBySmallerHomothets_ninety_one_of_general_diagFace_cone`).

15. `DoubleCriticalApexBallsAndNearEighthBand.lean` — Explicit `12`-dimensional perturbation of the
    non-symmetric `(wZero, wOne, wTwo, uDF)` `3 x 3` + `4 x 4` multilinear determinant obstruction
    across four `S_4`-hub-indexed `12`-dimensional open `l_infty`-balls of radius `1 / 1073741824`
    (`2^{-30}`) around `(3 / 8, 7 / 12)` (`doubleCriticalApexRefMatrix`,
    `apex_ideal_det_identities`, `quad_factor_common_ge`,
    `not_hasSubcaseTwoBPolarCertificate_of_general_double_critical_apex_hub_three`,
    `not_hasSymmetricGroupPolarCertificate_of_general_double_critical_apex_ball`,
    `coveredBySmallerHomothets_ninety_one_of_general_double_critical_apex_ball`), and complete
    elimination of the singular `eps -> 1 / 8` corner across the entire near-eighth band
    `(1 / 8 - 1 / 2147483648, 1 / 8] x [0, 1]` for all `0 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_near_eighth_band`).

16. `CriticalDiagFaceArcAndCoupledStaircase.lean` — Analytic closure of the continuous critical
    lower `diagFace` boundary arc `255 / 2048 <= eps <= 1 / 8`, `alpha = 1 / (3 - 12 * eps)` via
    exact ray rigidity `u 1 = u 0`, `u 2 = u 0`, `u 3 = (3 * alpha - 2) * u 0` on
    `diagFaceSourceZeroBoxIndex` and `3 x 3` + `4 x 4` multilinear determinant coupling
    (`not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_critical_diagFace_curve`,
    `coveredBySmallerHomothets_ninety_one_of_threeVsOne_critical_diagFace_curve`); and upgraded
    two-variable `(dP, dQ)` hub pinching (`(1 / 2 + epsLo)` vs `(1 / 2 - aHi * epsMax)` weights),
    coupled hub-sum `4 x 4` cofactor lower bound
    `(1 - w 3) - (1 - aLo) / (1 + aLo) <= sum_{k != i, 3} w k`, and `(wOne, u)` `2 x 2` column-`(1, 3)`
    minor `(1 - dP) * u 1 + (1 - dQ) * u 3 <= 1` closing `0 < eps <= 1 / 45` across **all**
    `0 <= alpha <= 1` (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_forty_fifth`),
    `0 < eps <= 1 / 36` across `2 / 3 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_third_thirty_sixth`),
    `0 < eps <= 1 / 32` across `7 / 8 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_high_alpha_thirty_second`),
    `0 < eps <= 1 / 29` across `15 / 16 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_top_alpha_twenty_ninth`), and the unified
    `3`-vs-`1` master theorem `coveredBySmallerHomothets_ninety_one_of_threeVsOne_coupled_master`.

17. `InnerRingThreeMinorAndGeneralOrthotopeBalls.lean` — Inner-ring self-coordinate pinching
    (`threeVsOne_inner_ring_self_pinch`), third-coordinate `2 x 2`-minor pinching
    `|wIn m| <= (1 - r ^ 2) / r` (`r = (1 - 2 * eps) / (1 + 2 * eps)`,
    `threeVsOne_inner_ring_third_coord_abs_le`), and the three cyclic `u_3`-eliminating inner-ring
    `3 x 3` determinant inequalities `det ![wInA, wInB, stdBasis 3, u]`
    (`threeVsOne_inner_ring_three_minor_pivot_bounds`); thickening of the `1`D critical `diagFace`
    boundary arc into the `2`-dimensional interior lower-boundary strip
    `255 / 2048 <= eps <= 1 / 8, 1 <= alpha * (3 - 12 * eps) <= 1 + 1 / 1048576`
    (`not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_critical_diagFace_band`,
    `coveredBySmallerHomothets_ninety_one_of_threeVsOne_critical_diagFace_band`); and exact
    `1`-Lipschitz continuity of `contactQuarterDir`, `permutedQuarterDir`, and `weightedContactSum`
    yielding the universal `12`-dimensional `S_4`-orbit open `l_infty`-ball perturbation theorem of
    explicit positive radius `orthotopeEntryBallRadius cRef sigma i m gamma eta =
    orthotopeEntryMinSlack cRef sigma i m gamma eta / (2 + eta) > 0`
    (`orthotopeEntryBallRadius_pos`, `contactQuarterDir_lipschitz_one`,
    `permutedQuarterDir_lipschitz_one`, `weightedContactSum_lipschitz_one`,
    `not_hasSymmetricGroupPolarCertificate_of_orthotope_entry_ball`,
    `coveredBySmallerHomothets_ninety_one_of_orthotope_entry_ball`).

18. `TotalSumContractionStaircase.lean` — Three-hub total-sum coupled contraction engine
    (`(1 - dP) * totalOffDiagPosSum w <= 2 * totExactDAll`, `TotalSumScheduleValid`,
    `not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_totalSum_box`), coupled lower-bound sharpening
    `betaNeg = min (1 - rMin * qMin) ((1 - aLo) / (1 + aLo) + oFin)`, and blocker inner-ring `2 x 2`
    + `3 x 3` `u_3`-free determinant bounds closing `0 < eps <= 1 / 44` across **all**
    `0 <= alpha <= 1` (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_forty_fourth`),
    `0 < eps <= 1 / 30` across `7 / 8 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_high_alpha_thirtieth`), and
    `0 < eps <= 1 / 26` across `15 / 16 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_top_alpha_twenty_sixth`).

19. `HighAlphaTotalSumStaircaseAndMaster.lean` — Completes the seven-tier `3`-vs-`1` total-sum
    staircase across `0 < eps <= 1 / 34` on `2 / 3 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_third_thirty_fourth`),
    `0 < eps <= 1 / 21` on `31 / 32 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_near_top_twenty_first`),
    `0 < eps <= 1 / 16` on `63 / 64 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_very_high_alpha_sixteenth`), and
    `0 < eps <= 1 / 15` on `127 / 128 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_extreme_alpha_fifteenth`), together with
    the unified `3`-vs-`1` master covering theorem
    `coveredBySmallerHomothets_ninety_one_of_threeVsOne_totalSum_master`.

20. `HubLowerSupportStaircaseAndOffConeOrthotopeTubes.lean` — Universal `yMin in PointPool` hub
    lower-support theorem (`threeVsOne_hub_ymin_lower_support`,
    `threeVsOne_hub_ymin_width_boost`), Case-A `3 x 3` hub-hub-blocker minors
    (`tot_caseA_threeMinor_bounds`), and Case-B negative-coordinate minor (`tot_caseB_neg_minor`),
    expanding the `3`-vs-`1` nine-tier staircase (`26` exact rational box certificates) to
    `0 < eps <= 1 / 42` across **all** `0 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_forty_second`), `0 < eps <= 1 / 36` on
    `7 / 12 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_seven_twelfths_thirty_sixth`),
    `0 < eps <= 1 / 31` on `2 / 3 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_third_thirty_first`),
    `0 < eps <= 1 / 29` on `3 / 4 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_three_quarters_twenty_ninth`),
    `0 < eps <= 1 / 22` on `7 / 8 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_high_alpha_twenty_second`),
    `0 < eps <= 1 / 19` on `15 / 16 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_top_alpha_nineteenth`), and
    `0 < eps <= 1 / 18` on `31 / 32 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_near_top_eighteenth`); `64x` wider
    `2`-dimensional interior critical `diagFace` strip `127 / 1024 <= eps <= 1 / 8` with
    `1 <= alpha * (3 - 12 * eps) <= 1 + 1 / 16384` via algebraic linear-sum quadratic lower bounds
    (`quad_factor_linear_sum_lb`,
    `not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_extended_diagFace_band`,
    `coveredBySmallerHomothets_ninety_one_of_threeVsOne_extended_diagFace_band`); eight explicit
    `24`-ball `12`-dimensional `S_4`-orbit open `l_infty`-neighborhoods (`orthotopeEntryBallRadius`)
    around off-cone `(2, 2)` two-cluster contact matrices `twoVsTwoContactMatrix u v` (`(0, 1 / 20)`
    radius `9 / 3500`, `(1 / 10, 3 / 20)` radius `59 / 3230`, `(1 / 5, 1 / 4)` radius `13 / 590`,
    `(3 / 10, 1 / 4)` radius `59 / 2244`, `(0, 3 / 20)` radius `2627 / 255360`) and `alpha = 1`
    upper-curve `3`-vs-`1` boundaries (`eps = 3 / 25` radius `5570497 / 13822128800`,
    `eps = 27 / 200` radius `436041 / 939560000`, `eps = 83 / 500` radius `343 / 52000`); and the
    unified nine-tier master theorem
    `coveredBySmallerHomothets_ninety_one_of_threeVsOne_hubSupport_master`.

21. `MaxDetMcCormickObbtEngine.lean` — Pure-kernel (`decide +kernel`) dyadic-integer
    (`scale = 65536`) McCormick-envelope Optimization-Based Bound Tightening (OBBT) Farkas
    certificate engine over binary tries (`BinTrie`, `IntTrie`), real-valued soundness theorems
    (`execTighten_sound`, `runSteps_sound`), universal `2 x 2`, `3 x 3`, and `4 x 4` `PolarPool`
    determinant minor bounds (`polar_two_minor_bounds`, `polar_three_minor_bounds`,
    `polar_four_det_bound`), `0 <-> 2` coordinate-swap WLOG subsystem extraction
    (`extract_wlog_hub_subsystem`), and complete DAG wiring for the `213`-variable parameterized
    `3`-vs-`1` `(eps, alpha * eps)` cone (`coneThreeVsOne_wiring`).

22. `CriticalTwelfthTwoThirdsBallWiring.lean` & `CriticalTwelfthTwoThirdsBallClosure.lean` —
    `183`-variable `12`-dimensional perturbation-ball DAG wiring (`ballTwelve_wiring`) and chained
    pure-kernel (`decide +kernel`) verification
    of the `207`-step (`0 <= u 0`) and `77`-step (`u 0 <= 0`) dyadic McCormick-OBBT Farkas
    certificates refuting `HasSubcaseTwoBPolarCertificate` and `HasSymmetricGroupPolarCertificate`
    across the full `12`-dimensional `24`-permutation `S_4`-orbit open `l_infty`-balls of radius
    `1 / 2048` around `coneRefMat (1 / 12) (2 / 3)` (`5 / 12` on the three non-hub rows, `5 / 9` on
    the hub row), establishing unconditional `91`-homothet covering both on and off the `3`-vs-`1`
    cone (`not_hasSubcaseTwoBPolarCertificate_of_ball_ref_twelfth_two_thirds`,
    `not_hasSymmetricGroupPolarCertificate_of_perm_ball_ref_twelfth_two_thirds`,
    `coveredBySmallerHomothets_ninety_one_of_orbit_ball_ref_twelfth_two_thirds`,
    `coveredBySmallerHomothets_ninety_one_of_hub_ball_five_twelfths_five_ninths`).

23. `ThreeVsOneUpperThirdToTwelfthClosure.lean` — Four pure-kernel (`decide +kernel`) dyadic
    McCormick-OBBT certificate pairs closing `1 / 31 <= eps <= 1 / 12` across `2 / 3 <= alpha <= 1`
    on `[1 / 31, 1 / 20] x [2 / 3, 1]`, `[1 / 20, 1 / 14] x [2 / 3, 1]`,
    `[1 / 14, 1 / 12] x [2 / 3, 4 / 5]`, and `[1 / 14, 1 / 12] x [4 / 5, 1]`
    (`not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_thirty_first_to_twelfth_upper_third`,
    `coveredBySmallerHomothets_ninety_one_of_threeVsOne_thirty_first_to_twelfth_upper_third`).

24. `ThreeVsOneTwelfthToEleventhClosure.lean` — Four pure-kernel (`decide +kernel`) dyadic
    McCormick-OBBT certificate pairs extending `[2 / 3, 1]` closure past `eps = 1 / 12` up to
    `eps = 1 / 11` on `[1 / 12, 2 / 23] x [2 / 3, 4 / 5]`, `[2 / 23, 1 / 11] x [2 / 3, 3 / 4]`,
    `[2 / 23, 1 / 11] x [3 / 4, 4 / 5]`, and `[1 / 12, 1 / 11] x [4 / 5, 1]`, establishing
    continuous closure across `[1 / 31, 1 / 11] x [2 / 3, 1]`
    (`not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_thirty_first_to_eleventh_upper_third`,
    `coveredBySmallerHomothets_ninety_one_of_threeVsOne_thirty_first_to_eleventh_upper_third`).

25. `ThreeVsOneThreeFifthsTwelfthAndMaster.lean` — Four pure-kernel (`decide +kernel`) dyadic
    McCormick-OBBT certificate pairs closing the subtier `[1 / 36, 1 / 12] x [3 / 5, 2 / 3]`
    (`not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_thirty_sixth_to_twelfth_subtier`), joining
    with upstream small-`eps` tiers to establish uniform continuous `91`-homothet covering across
    `0 < eps <= 1 / 11` for all `2 / 3 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_third_eleventh`, subsuming all seven
    prior high-`alpha` analytic tiers) and `0 < eps <= 1 / 12` for all `3 / 5 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_three_fifths_twelfth`), direct
    specialization to `threeVsOneContactMatrix (1 / 12) (2 / 3)` and its `24`-ball `12`-dimensional
    `S_4`-orbit open `l_infty`-neighborhood of radius `1 / 2048`
    (`not_hasSymmetricGroupPolarCertificate_threeVsOneContactMatrix_twelfth_two_thirds`,
    `coveredBySmallerHomothets_ninety_one_of_perm_ball_threeVsOne_twelfth_two_thirds`), and the
    upgraded unified master theorem
    `coveredBySmallerHomothets_ninety_one_of_threeVsOne_mcCormick_master`.

26. `ThreeVsOneHalfToTwentyFourthClosure.lean` — Two pure-kernel (`decide +kernel`) dyadic
    McCormick-OBBT certificate pairs closing `[1 / 42, 1 / 36] x [1 / 2, 7 / 12]` and
    `[1 / 36, 1 / 24] x [1 / 2, 3 / 5]`, establishing uniform continuous `91`-homothet covering
    across `0 < eps <= 1 / 24` for all `1 / 2 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_half_twenty_fourth`).

27. `ThreeVsOneHalfToTwentyFirstClosure.lean` — Pure-kernel (`decide +kernel`) dyadic
    McCormick-OBBT certificate pairs closing `[1 / 24, 1 / 21] x [1 / 2, 3 / 5]` and
    `[1 / 11, 2 / 21] x [4 / 5, 1]`, establishing uniform `91`-homothet covering across
    `(0, 1 / 21] x [1 / 2, 1]` and `(0, 2 / 21] x [4 / 5, 1]`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_half_twenty_first`,
    `coveredBySmallerHomothets_ninety_one_of_threeVsOne_four_fifths_two_twenty_firsts`).

28. `ThreeVsOneTwentyFirstToEighteenthMidClosure.lean` — Pure-kernel (`decide +kernel`) dyadic
    McCormick-OBBT certificate pair closing `[1 / 21, 1 / 18] x [1 / 2, 3 / 5]`, establishing
    uniform `91`-homothet covering across `0 < eps <= 1 / 18` for all `1 / 2 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_half_eighteenth`).

29. `ThreeVsOneEighteenthToFourteenthMidClosure.lean` — Pure-kernel (`decide +kernel`) dyadic
    McCormick-OBBT certificate pair closing `[1 / 18, 1 / 14] x [11 / 20, 3 / 5]`, establishing
    uniform `91`-homothet covering across `0 < eps <= 1 / 14` for all `11 / 20 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_eleven_twentieths_fourteenth`).

30. `ThreeVsOneSubTwelfthAndTwoTwentyFirstsMaster.lean` — Pure-kernel (`decide +kernel`) dyadic
    McCormick-OBBT certificate pair closing `[1 / 14, 1 / 12] x [29 / 50, 3 / 5]`, establishing
    uniform `91`-homothet covering across `0 < eps <= 1 / 12` for all `29 / 50 <= alpha <= 1`
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_twenty_nine_fiftieths_twelfth`) and the
    expanded `3`-vs-`1` master theorem
    `coveredBySmallerHomothets_ninety_one_of_threeVsOne_expanded_mcCormick_master`.

31. `SymmetricMultiBlockerObbtWiring.lean` — Pure-kernel arbitrary-depth Spatial Branch-and-Bound
    domain-splitting soundness (`boxHolds_split`), `S_3` hub-fixing contact-matrix invariance and
    blocker-direction transport (`permutedContactMatrix_eq_self_of_isThreeVsOne_fix_three`,
    `transport_blocker_dir_of_isThreeVsOne_fix_three`), closed-form `.edge 3 true false false`
    direction (`threeVsOne_contactQuarterDir_edgeSourceZero`), curved window bilinear bounds
    (`threeVsOne_curved_window_bilinear_bounds`), and simultaneous `9`-vector `(W, DG3, ED)`
    polar subsystem extraction (`extract_symmetricGroup_six_blocker_subsystem`).

32. `ThreeVsOneSymmetricSixBlockerDagWiring.lean` —Normalized Spatial Branch-and-Bound trie
    splitting (`boxHolds_split_eq`), simultaneous `S_3` coordinate-and-blocker permutation
    transport (`HubDgIndexed.perm`), exact `27 -> 7` off-axis sign-quadrant orbit reduction
    (`extract_hubDgIndexed_seven_quadrants`), and depth-`10` (`cap = 1024`) `6`-blocker
    (`(wZero, wOne, wTwo, uZero, uOne, uTwo)`) `BinTrie` / `IntTrie` DAG wiring
    (`sixThreeVsOne_curved_wiring`, `658` linear base rows and `427` bilinear multiplication nodes).

33. `ThreeVsOne*CurvedStage*.lean` & `ThreeVsOne*CurvedClosure.lean` — Star-imported pure-kernel
    (`decide +kernel`) `7`-quadrant SBB-OBBT DAG certificate closures across all ten curved lower
    `3`-vs-`1` boxes covering `[1 / 42, 1 / 11]` (`[1 / 42, 1 / 36] x [7 / 19, 1 / 2]`,
    `[1 / 36, 1 / 30] x [3 / 8, 1 / 2]`, `[1 / 30, 3 / 80] x [5 / 13, 1 / 2]`,
    `[3 / 80, 1 / 24] x [20 / 51, 1 / 2]`, `[1 / 24, 1 / 21] x [2 / 5, 1 / 2]`,
    `[1 / 21, 1 / 18] x [7 / 17, 1 / 2]`, `[1 / 18, 1 / 16] x [3 / 7, 11 / 20]`,
    `[1 / 16, 1 / 14] x [4 / 9, 11 / 20]`, `[1 / 14, 1 / 12] x [7 / 15, 29 / 50]`, and
    `[1 / 12, 1 / 11] x [1 / 2, 2 / 3]`).

34. `ThreeVsOneSubEleventhUnconditionalMaster.lean` — Unconditional `91`-homothet covering across
    **100% of `0 < eps <= 1 / 12, 0 <= alpha <= 1`**
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_twelfth`) and **100% of
    `0 < eps <= 1 / 11, 0 <= alpha <= 1`**
    (`coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_eleventh`), together with the collapsed
    sub-eleventh master theorem
    `coveredBySmallerHomothets_ninety_one_of_threeVsOne_subEleventh_master`.

35. `ThreeVsOneSymmetricNineBlockerDagDefs.lean`, `ThreeVsOneSymmetricNineBlockerDagBoxHolds.lean`, `ThreeVsOneSymmetricNineBlockerDagBaseLower.lean`, `ThreeVsOneSymmetricNineBlockerDagWiring.lean`, & `ThreeVsOnePostEleventhNineBlockerMaster.lean` — Depth-eleven (`cap = 2048`) `844`-variable `9`-vector (`W + DG3_all3 + ED_all3`) `S_3`-reduced (`27 -> 7` sign quadrants) SBB-OBBT DAG wiring (`nineThreeVsOne_curved_wiring`, `1,201` linear base rows and `760` bilinear product nodes) and star-imported pure-kernel (`decide +kernel`) post-eleventh closures establishing `coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_tenth_le_two_thirds`, `coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_tenth_le_four_fifths`, `coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_two_twenty_firsts`.
