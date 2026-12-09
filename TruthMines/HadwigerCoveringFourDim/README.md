# Four-Dimensional Hadwiger Covering Architecture (`TruthMines/HadwigerCoveringFourDim`)

Clean-room Lean 4 formalization of the four-dimensional Hadwiger covering problem (`H_4`),
establishing an unconditional proof of `H_4 <= 92` together with a purely algebraic polar
determinant reduction and unconditional solutions of major Case-2 Subcase-2b regimes for `H_4 <= 91`.

## Module Overview (9,885 Lines, 10 Kernel-Verified Modules)

1. `IlluminationAndHomothets.lean` — Boltyanski-Hadwiger equivalence between covering by smaller
   positive homothets and boundary illumination, affine invariance, and width-1 shared-illumination
   obstructions.
2. `SymmetricQuarterBoxCover.lean` — Closed-form 64-fold symmetric 88-box cover of the 2-skeleton of
   `[0, 1]^4` with exact side-sum `1` and 3-axis width-sum `>= 1/4`.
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
