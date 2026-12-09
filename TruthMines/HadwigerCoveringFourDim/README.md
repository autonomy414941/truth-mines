# Four-Dimensional Hadwiger Covering and Illumination (`HadwigerCoveringFourDim`)

Clean-room Lean 4.35.0 formalization of core structural theorems, coverings, and sharp
obstructions for Hadwiger's covering and Boltjanski's illumination problem in $\mathbb{R}^4$.

## Modules

- `IlluminationAndHomothets.lean`: Affine invariance of boundary illumination, ray-exit to
  `frontier K`, Boltjanski's equivalence (`coveredBySmallerHomothets_of_illuminatedBy`) with a
  uniform contraction ratio $0 < \lambda < 1$, and width-`1` pairwise illumination incompatibility
  (`no_common_illuminating_direction_of_width_one`).
- `SymmetricQuarterBoxCover.lean`: Closed-form 64-fold symmetric ($\mathbb{Z}/4 \rtimes (\mathbb{Z}/2)^4$)
  88-box quarter-grid cover `symmetricQuarterBox : Fin 88 → QBox` of the 2-skeleton of $[0, 1]^4$
  and any positive orthotope $\prod_{k=0}^3 [0, r_k]$, with side-sum `1` and 3-axis partial-retreat
  width lower bound $\ge 1/4$ (`symmetricQuarterBox_threeAxis_width_ge_quarter`).
- `TwoSkeletonAreaObstruction.lean`: Sharp 88-box lower bound (`eighty_eight_boxes_area_lower_bound`)
  for any side-sum-$\le 1$ axis-parallel box cover of the 2-skeleton of $[0, 1]^4$ whose
  positive-area boxes visit each cube vertex at most once, together with tightness on
  `symmetricQuarterBox` (`symmetricQuarterBox_unique_vertex_cover`).
- `MaxDetIncompatibleTipsWitness.lean`: Genuine 30-vertex rational maximum-determinant witness
  polytope `K_tips` whose difference body `K_tips - K_tips` contains the closed Euclidean unit ball
  (`unitBall_subset_K_tips_sub_K_tips`), certifying `|det| ≤ 1` on `(K_tips - K_tips)^o` via
  4x4 Hadamard row orthogonalization (`abs_det_le_one_on_polar_K_tips`) while exhibiting four
  pairwise illumination-incompatible singleton upper facet contacts (`four_tips_need_four_distinct_directions`).
- `SkeletonFacetFilling.lean`: Explicit chord-box illuminating directions (`chordBoxDir_illuminates_box`),
  orthotope ray-exit (`ray_exit_orthotope`), non-exceptional facet filling via opposite-ray shooting
  along subsequential unit-sphere tangent limits (`facet_illuminated_of_twoSkeleton_cover`), and
  full orthotope illumination from boundary coverage (`orthotope_illuminated_of_boundary_cover`).
- `MaxDetWidthFrame.lean`: Compactness of `DiffPolar K`, existence of an extreme maximum-determinant
  width frame via sequential cofactor-slice norm maximization (`exists_extreme_maxDet_frame`),
  opposite-facet non-exceptionality (`not_both_opposite_facets_exceptional`), and invertible affine
  normalization into $[0, 1]^4$ with four unit chords and four non-exceptional lower facets
  (`exists_normalized_maxDet_body`).
