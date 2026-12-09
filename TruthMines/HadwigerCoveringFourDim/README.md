# Four-Dimensional Hadwiger Covering and Illumination (`HadwigerCoveringFourDim`)

Clean-room Lean 4.35.0 formalization of structural theorems, explicit 2-skeleton coverings, sharp
obstructions, the unconditional bound $H_4 \le 92$, and the complete master reduction of
$H_4 \le 91$ to Subcase-2b Free-Tip Evasion for Hadwiger's covering and Boltjanski's illumination
problem in $\mathbb{R}^4$.

## Modules

- `IlluminationAndHomothets.lean`: Affine invariance of boundary illumination, ray-exit to
  `frontier K`, Boltjanski's equivalence (`coveredBySmallerHomothets_of_illuminatedBy`) with a
  uniform contraction ratio $0 < \lambda < 1$, and width-`1` pairwise illumination incompatibility
  (`no_common_illuminating_direction_of_width_one`).
- `SymmetricQuarterBoxCover.lean`: Closed-form 64-fold symmetric ($\mathbb{Z}/4 \rtimes (\mathbb{Z}/2)^4$)
  88-box quarter-grid cover `symmetricQuarterBox : Fin 88 → QBox` of the 2-skeleton of $[0, 1]^4$
  and any positive orthotope $\prod_{k=0}^3 [0, r_k]$, with side-sum `1` and 3-axis partial-retreat
  width lower bound $\ge 1/4$ (`symmetricQuarterBox_threeAxis_width_ge_quarter`).
- `StrictTwoSkeletonCover.lean`: Explicit 89-box dyadic rational cover
  `strictTwoSkeletonBox : Fin 89 → QBox` of `InUnitTwoSkeleton` with strict side-sum bound
  `sideSum ≤ 4095 / 4096 < 1` (`strictTwoSkeletonBox_sideSum_le`,
  `strictTwoSkeletonBox_covers_unitTwoSkeleton`), kernel-certified via 24 binary guillotine
  (`FaceKdTree`) decompositions without `native_decide`.
- `TwoSkeletonAreaObstruction.lean`: Sharp 88-box lower bound (`eighty_eight_boxes_area_lower_bound`)
  for any side-sum-$\le 1$ axis-parallel box cover of the 2-skeleton of $[0, 1]^4$ whose
  positive-area boxes visit each cube vertex at most once, together with tightness on
  `symmetricQuarterBox` (`symmetricQuarterBox_unique_vertex_cover`).
- `MaxDetIncompatibleTipsWitness.lean`: Genuine 30-vertex rational maximum-determinant witness
  polytope `K_tips` whose difference body `K_tips - K_tips` contains the closed Euclidean unit ball
  (`unitBall_subset_K_tips_sub_K_tips`), certifying `|det| ≤ 1` on `(K_tips - K_tips)^o` via
  $4 \times 4$ Hadamard row orthogonalization (`abs_det_le_one_on_polar_K_tips`) while exhibiting
  four pairwise illumination-incompatible singleton upper facet contacts
  (`K_tips_no_shared_illuminating_direction`).
- `SkeletonFacetFilling.lean`: Explicit chord-box illuminating directions (`chordBoxDir_illuminates_box`),
  orthotope ray-exit (`ray_exit_orthotope`), non-exceptional facet filling via opposite-ray shooting
  along subsequential unit-sphere tangent limits (`facet_illuminated_of_twoSkeleton_cover`), and
  full orthotope illumination from boundary coverage (`orthotope_illuminated_of_boundary_cover`).
- `MaxDetWidthFrame.lean`: Compactness of `DiffPolar K`, existence of an extreme maximum-determinant
  width frame via sequential cofactor-slice norm maximization (`exists_extreme_maxDet_frame`),
  opposite-facet non-exceptionality (`not_both_opposite_facets_exceptional`), and invertible affine
  normalization into $[0, 1]^4$ with four unit chords and four non-exceptional lower facets
  (`exists_normalized_maxDet_body`).
- `PartialRetreatAndReductions.lean`:
  - Exact polar duality characterization of shared tip illumination
    (`shared_tip_direction_iff_polar_lt_one`, `shared_tip_direction_of_manhattan_lt_one`).
  - Selective partial-retreat decomposition (`exists_partial_retreat_decomposition`), ensuring
    retreated facets intersect `interior K ∩ Q_r` in at least two distinct points while preserving
    compact contact inclusion on all unretreated facets.
  - Clean-room unconditional 4D Hadwiger covering bound $H_4 \le 92$
    (`coveredBySmallerHomothets_ninety_two`).
  - Unconditional Case-1 bound ($\le 3$ exceptional facets $\implies 91$ smaller homothets,
    `coveredBySmallerHomothets_ninety_one_of_le_three_exceptional`), Case-2 Subcase-2a shared-tip
    bound (`coveredBySmallerHomothets_ninety_one_of_shared_tip`), Case-2 free-tip bound
    (`coveredBySmallerHomothets_ninety_one_of_free_tip`), and the complete master reduction theorem
    (`coveredBySmallerHomothets_ninety_one_master_reduction`).
