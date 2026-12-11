import TruthMines.HadwigerCoveringFourDim.SymmetricQuarterBoxCover

/-!
# Explicit 89-Box Strict Side-Sum Cover of the 4D Cube 2-Skeleton

By `TwoSkeletonAreaObstruction.eighty_eight_boxes_area_lower_bound`, any axis-box cover of the
2-skeleton of `[0, 1]^4` with `sideSum ≤ 1` and distinct positive-area vertex owners (`hvert`)
uses at least `88` boxes with zero 2D area slack, so achieving strict inequality `sideSum < 1`
directly on `[0, 1]^4` (without retreating any facet) under unique vertex ownership requires at
least `89` boxes.

Splitting the origin corner box `[0, 1/4]^4` of `symmetricQuarterBox` into two halves and relaxing
internal guillotine cuts on the dyadic grid `2⁻¹⁴` produces an explicit `89`-box cover
`strictTwoSkeletonBox : Fin 89 → QBox` of `InUnitTwoSkeleton` in which **every** box satisfies
`sideSum ≤ 4095 / 4096 < 1`. Coverage of all `24` unit squares of `[0, 1]^4` is certified in the
Lean kernel via `24` binary guillotine (`FaceKdTree`) decompositions.
-/

namespace TruthMines.HadwigerCoveringFourDim

/-- Explicit array of `89` dyadic rational boxes covering `InUnitTwoSkeleton` with strict
side-sum bound `sideSum ≤ 4095 / 4096 < 1`. -/
def strictTwoSkeletonBoxArray : Array (Array (ℚ × ℚ)) := #[
  #[((0 : ℚ), (883 / 8192 : ℚ)), ((0 : ℚ), (1061 / 4096 : ℚ)), ((0 : ℚ), (5119 / 16384 : ℚ)), ((0 : ℚ), (2625 / 8192 : ℚ))],
  #[((883 / 8192 : ℚ), (4455 / 16384 : ℚ)), ((0 : ℚ), (1061 / 4096 : ℚ)), ((0 : ℚ), (5119 / 16384 : ℚ)), ((0 : ℚ), (4327 / 16384 : ℚ))],
  #[((12387 / 16384 : ℚ), (1 : ℚ)), ((0 : ℚ), (4039 / 16384 : ℚ)), ((0 : ℚ), (251 / 1024 : ℚ)), ((0 : ℚ), (4327 / 16384 : ℚ))],
  #[((0 : ℚ), (4191 / 16384 : ℚ)), ((12387 / 16384 : ℚ), (1 : ℚ)), ((0 : ℚ), (1025 / 4096 : ℚ)), ((0 : ℚ), (4091 / 16384 : ℚ))],
  #[((773 / 1024 : ℚ), (1 : ℚ)), ((6113 / 8192 : ℚ), (1 : ℚ)), ((0 : ℚ), (4103 / 16384 : ℚ)), ((0 : ℚ), (4103 / 16384 : ℚ))],
  #[((0 : ℚ), (4455 / 16384 : ℚ)), ((0 : ℚ), (4233 / 16384 : ℚ)), ((3211 / 4096 : ℚ), (1 : ℚ)), ((0 : ℚ), (4151 / 16384 : ℚ))],
  #[((12377 / 16384 : ℚ), (1 : ℚ)), ((0 : ℚ), (4039 / 16384 : ℚ)), ((6101 / 8192 : ℚ), (1 : ℚ)), ((0 : ℚ), (4151 / 16384 : ℚ))],
  #[((0 : ℚ), (4183 / 16384 : ℚ)), ((6187 / 8192 : ℚ), (1 : ℚ)), ((1537 / 2048 : ℚ), (1 : ℚ)), ((0 : ℚ), (2049 / 8192 : ℚ))],
  #[((6181 / 8192 : ℚ), (1 : ℚ)), ((6113 / 8192 : ℚ), (1 : ℚ)), ((12289 / 16384 : ℚ), (1 : ℚ)), ((0 : ℚ), (4105 / 16384 : ℚ))],
  #[((0 : ℚ), (4205 / 16384 : ℚ)), ((0 : ℚ), (1061 / 4096 : ℚ)), ((0 : ℚ), (4465 / 16384 : ℚ)), ((12919 / 16384 : ℚ), (1 : ℚ))],
  #[((6181 / 8192 : ℚ), (1 : ℚ)), ((0 : ℚ), (4065 / 16384 : ℚ)), ((0 : ℚ), (251 / 1024 : ℚ)), ((3027 / 4096 : ℚ), (1 : ℚ))],
  #[((0 : ℚ), (4183 / 16384 : ℚ)), ((6183 / 8192 : ℚ), (1 : ℚ)), ((0 : ℚ), (1025 / 4096 : ℚ)), ((6153 / 8192 : ℚ), (1 : ℚ))],
  #[((6181 / 8192 : ℚ), (1 : ℚ)), ((3063 / 4096 : ℚ), (1 : ℚ)), ((0 : ℚ), (4103 / 16384 : ℚ)), ((6131 / 8192 : ℚ), (1 : ℚ))],
  #[((0 : ℚ), (4205 / 16384 : ℚ)), ((0 : ℚ), (4233 / 16384 : ℚ)), ((3115 / 4096 : ℚ), (1 : ℚ)), ((6183 / 8192 : ℚ), (1 : ℚ))],
  #[((12327 / 16384 : ℚ), (1 : ℚ)), ((0 : ℚ), (4065 / 16384 : ℚ)), ((6101 / 8192 : ℚ), (1 : ℚ)), ((12309 / 16384 : ℚ), (1 : ℚ))],
  #[((0 : ℚ), (4183 / 16384 : ℚ)), ((6183 / 8192 : ℚ), (1 : ℚ)), ((12279 / 16384 : ℚ), (1 : ℚ)), ((12311 / 16384 : ℚ), (1 : ℚ))],
  #[((12349 / 16384 : ℚ), (1 : ℚ)), ((3063 / 4096 : ℚ), (1 : ℚ)), ((12289 / 16384 : ℚ), (1 : ℚ)), ((6133 / 8192 : ℚ), (1 : ℚ))],
  #[((4205 / 16384 : ℚ), (12387 / 16384 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((0 : ℚ), (1935 / 8192 : ℚ)), ((0 : ℚ), (4327 / 16384 : ℚ))],
  #[((4183 / 16384 : ℚ), (773 / 1024 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((0 : ℚ), (2045 / 8192 : ℚ)), ((0 : ℚ), (4103 / 16384 : ℚ))],
  #[((4205 / 16384 : ℚ), (12377 / 16384 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((1541 / 2048 : ℚ), (1 : ℚ)), ((0 : ℚ), (4151 / 16384 : ℚ))],
  #[((4183 / 16384 : ℚ), (6181 / 8192 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((12289 / 16384 : ℚ), (1 : ℚ)), ((0 : ℚ), (4105 / 16384 : ℚ))],
  #[((4205 / 16384 : ℚ), (6181 / 8192 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((0 : ℚ), (1973 / 8192 : ℚ)), ((3027 / 4096 : ℚ), (1 : ℚ))],
  #[((4183 / 16384 : ℚ), (6181 / 8192 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((0 : ℚ), (4077 / 16384 : ℚ)), ((6131 / 8192 : ℚ), (1 : ℚ))],
  #[((4205 / 16384 : ℚ), (12327 / 16384 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((6101 / 8192 : ℚ), (1 : ℚ)), ((12309 / 16384 : ℚ), (1 : ℚ))],
  #[((4183 / 16384 : ℚ), (12349 / 16384 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((12289 / 16384 : ℚ), (1 : ℚ)), ((6133 / 8192 : ℚ), (1 : ℚ))],
  #[((0 : ℚ), (4191 / 16384 : ℚ)), ((1061 / 4096 : ℚ), (12387 / 16384 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((0 : ℚ), (4045 / 16384 : ℚ))],
  #[((0 : ℚ), (4183 / 16384 : ℚ)), ((4233 / 16384 : ℚ), (6187 / 8192 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((0 : ℚ), (4055 / 16384 : ℚ))],
  #[((0 : ℚ), (4175 / 16384 : ℚ)), ((1061 / 4096 : ℚ), (6183 / 8192 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((6151 / 8192 : ℚ), (1 : ℚ))],
  #[((0 : ℚ), (2081 / 8192 : ℚ)), ((4233 / 16384 : ℚ), (6183 / 8192 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((12301 / 16384 : ℚ), (1 : ℚ))],
  #[((773 / 1024 : ℚ), (1 : ℚ)), ((1983 / 8192 : ℚ), (6113 / 8192 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((0 : ℚ), (4103 / 16384 : ℚ))],
  #[((6181 / 8192 : ℚ), (1 : ℚ)), ((1987 / 8192 : ℚ), (6113 / 8192 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((0 : ℚ), (4105 / 16384 : ℚ))],
  #[((6181 / 8192 : ℚ), (1 : ℚ)), ((4039 / 16384 : ℚ), (12267 / 16384 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((6127 / 8192 : ℚ), (1 : ℚ))],
  #[((12349 / 16384 : ℚ), (1 : ℚ)), ((4039 / 16384 : ℚ), (12261 / 16384 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((6131 / 8192 : ℚ), (1 : ℚ))],
  #[((0 : ℚ), (4455 / 16384 : ℚ)), ((0 : ℚ), (2099 / 8192 : ℚ)), ((5119 / 16384 : ℚ), (3211 / 4096 : ℚ)), ((0 : ℚ), (0 : ℚ))],
  #[((0 : ℚ), (4205 / 16384 : ℚ)), ((0 : ℚ), (4179 / 16384 : ℚ)), ((4465 / 16384 : ℚ), (3115 / 4096 : ℚ)), ((1 : ℚ), (1 : ℚ))],
  #[((12377 / 16384 : ℚ), (1 : ℚ)), ((0 : ℚ), (4039 / 16384 : ℚ)), ((1935 / 8192 : ℚ), (6101 / 8192 : ℚ)), ((0 : ℚ), (0 : ℚ))],
  #[((12327 / 16384 : ℚ), (1 : ℚ)), ((0 : ℚ), (4065 / 16384 : ℚ)), ((1973 / 8192 : ℚ), (6101 / 8192 : ℚ)), ((1 : ℚ), (1 : ℚ))],
  #[((0 : ℚ), (4183 / 16384 : ℚ)), ((12383 / 16384 : ℚ), (1 : ℚ)), ((1025 / 4096 : ℚ), (1537 / 2048 : ℚ)), ((0 : ℚ), (0 : ℚ))],
  #[((0 : ℚ), (4183 / 16384 : ℚ)), ((6183 / 8192 : ℚ), (1 : ℚ)), ((1025 / 4096 : ℚ), (12279 / 16384 : ℚ)), ((1 : ℚ), (1 : ℚ))],
  #[((6181 / 8192 : ℚ), (1 : ℚ)), ((6113 / 8192 : ℚ), (1 : ℚ)), ((2045 / 8192 : ℚ), (12289 / 16384 : ℚ)), ((0 : ℚ), (0 : ℚ))],
  #[((12349 / 16384 : ℚ), (1 : ℚ)), ((3063 / 4096 : ℚ), (1 : ℚ)), ((4077 / 16384 : ℚ), (12289 / 16384 : ℚ)), ((1 : ℚ), (1 : ℚ))],
  #[((0 : ℚ), (0 : ℚ)), ((0 : ℚ), (1061 / 4096 : ℚ)), ((0 : ℚ), (4465 / 16384 : ℚ)), ((2625 / 8192 : ℚ), (12919 / 16384 : ℚ))],
  #[((1 : ℚ), (1 : ℚ)), ((0 : ℚ), (4039 / 16384 : ℚ)), ((0 : ℚ), (251 / 1024 : ℚ)), ((473 / 2048 : ℚ), (3027 / 4096 : ℚ))],
  #[((0 : ℚ), (0 : ℚ)), ((6183 / 8192 : ℚ), (1 : ℚ)), ((0 : ℚ), (1025 / 4096 : ℚ)), ((4045 / 16384 : ℚ), (6153 / 8192 : ℚ))],
  #[((1 : ℚ), (1 : ℚ)), ((12267 / 16384 : ℚ), (1 : ℚ)), ((0 : ℚ), (4103 / 16384 : ℚ)), ((4103 / 16384 : ℚ), (6131 / 8192 : ℚ))],
  #[((0 : ℚ), (0 : ℚ)), ((0 : ℚ), (4233 / 16384 : ℚ)), ((3115 / 4096 : ℚ), (1 : ℚ)), ((259 / 1024 : ℚ), (6183 / 8192 : ℚ))],
  #[((1 : ℚ), (1 : ℚ)), ((0 : ℚ), (4039 / 16384 : ℚ)), ((6101 / 8192 : ℚ), (1 : ℚ)), ((4151 / 16384 : ℚ), (12309 / 16384 : ℚ))],
  #[((0 : ℚ), (0 : ℚ)), ((6183 / 8192 : ℚ), (1 : ℚ)), ((12279 / 16384 : ℚ), (1 : ℚ)), ((4055 / 16384 : ℚ), (12311 / 16384 : ℚ))],
  #[((1 : ℚ), (1 : ℚ)), ((12261 / 16384 : ℚ), (1 : ℚ)), ((12289 / 16384 : ℚ), (1 : ℚ)), ((4105 / 16384 : ℚ), (6133 / 8192 : ℚ))],
  #[((4455 / 16384 : ℚ), (12377 / 16384 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((1935 / 8192 : ℚ), (1541 / 2048 : ℚ)), ((0 : ℚ), (0 : ℚ))],
  #[((4183 / 16384 : ℚ), (6181 / 8192 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((2045 / 8192 : ℚ), (12289 / 16384 : ℚ)), ((0 : ℚ), (0 : ℚ))],
  #[((4205 / 16384 : ℚ), (12327 / 16384 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((1973 / 8192 : ℚ), (6101 / 8192 : ℚ)), ((1 : ℚ), (1 : ℚ))],
  #[((4183 / 16384 : ℚ), (12349 / 16384 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((4077 / 16384 : ℚ), (12289 / 16384 : ℚ)), ((1 : ℚ), (1 : ℚ))],
  #[((0 : ℚ), (0 : ℚ)), ((1061 / 4096 : ℚ), (6183 / 8192 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((4045 / 16384 : ℚ), (6151 / 8192 : ℚ))],
  #[((0 : ℚ), (0 : ℚ)), ((4233 / 16384 : ℚ), (6183 / 8192 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((4055 / 16384 : ℚ), (12301 / 16384 : ℚ))],
  #[((1 : ℚ), (1 : ℚ)), ((4039 / 16384 : ℚ), (12267 / 16384 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((4103 / 16384 : ℚ), (6127 / 8192 : ℚ))],
  #[((1 : ℚ), (1 : ℚ)), ((4039 / 16384 : ℚ), (12261 / 16384 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((4105 / 16384 : ℚ), (6131 / 8192 : ℚ))],
  #[((4191 / 16384 : ℚ), (12387 / 16384 : ℚ)), ((0 : ℚ), (8183 / 16384 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((0 : ℚ), (0 : ℚ))],
  #[((4191 / 16384 : ℚ), (773 / 1024 : ℚ)), ((8183 / 16384 : ℚ), (1 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((0 : ℚ), (0 : ℚ))],
  #[((4183 / 16384 : ℚ), (12377 / 16384 : ℚ)), ((0 : ℚ), (8185 / 16384 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((0 : ℚ), (0 : ℚ))],
  #[((4183 / 16384 : ℚ), (6181 / 8192 : ℚ)), ((8185 / 16384 : ℚ), (1 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((0 : ℚ), (0 : ℚ))],
  #[((4175 / 16384 : ℚ), (6181 / 8192 : ℚ)), ((0 : ℚ), (1 / 2 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((1 : ℚ), (1 : ℚ))],
  #[((4175 / 16384 : ℚ), (6181 / 8192 : ℚ)), ((1 / 2 : ℚ), (1 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((1 : ℚ), (1 : ℚ))],
  #[((2081 / 8192 : ℚ), (12349 / 16384 : ℚ)), ((0 : ℚ), (1 / 2 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((1 : ℚ), (1 : ℚ))],
  #[((2081 / 8192 : ℚ), (12349 / 16384 : ℚ)), ((1 / 2 : ℚ), (1 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((1 : ℚ), (1 : ℚ))],
  #[((0 : ℚ), (0 : ℚ)), ((2099 / 8192 : ℚ), (12387 / 16384 : ℚ)), ((0 : ℚ), (4095 / 8192 : ℚ)), ((0 : ℚ), (0 : ℚ))],
  #[((0 : ℚ), (0 : ℚ)), ((2099 / 8192 : ℚ), (12383 / 16384 : ℚ)), ((4095 / 8192 : ℚ), (1 : ℚ)), ((0 : ℚ), (0 : ℚ))],
  #[((0 : ℚ), (0 : ℚ)), ((4179 / 16384 : ℚ), (6183 / 8192 : ℚ)), ((0 : ℚ), (1 / 2 : ℚ)), ((1 : ℚ), (1 : ℚ))],
  #[((0 : ℚ), (0 : ℚ)), ((4179 / 16384 : ℚ), (6183 / 8192 : ℚ)), ((1 / 2 : ℚ), (1 : ℚ)), ((1 : ℚ), (1 : ℚ))],
  #[((1 : ℚ), (1 : ℚ)), ((4039 / 16384 : ℚ), (6113 / 8192 : ℚ)), ((0 : ℚ), (1 / 2 : ℚ)), ((0 : ℚ), (0 : ℚ))],
  #[((1 : ℚ), (1 : ℚ)), ((4039 / 16384 : ℚ), (6113 / 8192 : ℚ)), ((1 / 2 : ℚ), (1 : ℚ)), ((0 : ℚ), (0 : ℚ))],
  #[((1 : ℚ), (1 : ℚ)), ((4065 / 16384 : ℚ), (3063 / 4096 : ℚ)), ((0 : ℚ), (1 / 2 : ℚ)), ((1 : ℚ), (1 : ℚ))],
  #[((1 : ℚ), (1 : ℚ)), ((4065 / 16384 : ℚ), (3063 / 4096 : ℚ)), ((1 / 2 : ℚ), (1 : ℚ)), ((1 : ℚ), (1 : ℚ))],
  #[((0 : ℚ), (0 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((4465 / 16384 : ℚ), (3211 / 4096 : ℚ)), ((0 : ℚ), (125 / 256 : ℚ))],
  #[((0 : ℚ), (0 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((4465 / 16384 : ℚ), (3115 / 4096 : ℚ)), ((125 / 256 : ℚ), (1 : ℚ))],
  #[((1 : ℚ), (1 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((251 / 1024 : ℚ), (6101 / 8192 : ℚ)), ((0 : ℚ), (1 / 2 : ℚ))],
  #[((1 : ℚ), (1 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((251 / 1024 : ℚ), (6101 / 8192 : ℚ)), ((1 / 2 : ℚ), (1 : ℚ))],
  #[((0 : ℚ), (0 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((1025 / 4096 : ℚ), (1537 / 2048 : ℚ)), ((0 : ℚ), (1023 / 2048 : ℚ))],
  #[((0 : ℚ), (0 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((1025 / 4096 : ℚ), (12279 / 16384 : ℚ)), ((1023 / 2048 : ℚ), (1 : ℚ))],
  #[((1 : ℚ), (1 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((4103 / 16384 : ℚ), (12289 / 16384 : ℚ)), ((0 : ℚ), (1 / 2 : ℚ))],
  #[((1 : ℚ), (1 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((4103 / 16384 : ℚ), (12289 / 16384 : ℚ)), ((1 / 2 : ℚ), (1 : ℚ))],
  #[((0 : ℚ), (3893 / 8192 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((4327 / 16384 : ℚ), (12919 / 16384 : ℚ))],
  #[((3893 / 8192 : ℚ), (1 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((4327 / 16384 : ℚ), (3027 / 4096 : ℚ))],
  #[((0 : ℚ), (2041 / 4096 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((4091 / 16384 : ℚ), (6153 / 8192 : ℚ))],
  #[((2041 / 4096 : ℚ), (1 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((4103 / 16384 : ℚ), (6131 / 8192 : ℚ))],
  #[((0 : ℚ), (8163 / 16384 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((4151 / 16384 : ℚ), (6183 / 8192 : ℚ))],
  #[((8163 / 16384 : ℚ), (1 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((4151 / 16384 : ℚ), (12309 / 16384 : ℚ))],
  #[((0 : ℚ), (8167 / 16384 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((2049 / 8192 : ℚ), (12311 / 16384 : ℚ))],
  #[((8167 / 16384 : ℚ), (1 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((1 : ℚ), (1 : ℚ)), ((4105 / 16384 : ℚ), (6133 / 8192 : ℚ))]
]

/-- Lookup of the `m`-th strict 2-skeleton box (`m : Fin 89`). -/
def strictTwoSkeletonBox (m : Fin 89) : QBox := fun k =>
  (strictTwoSkeletonBoxArray.getD m.val #[]).getD k.val (0, 0)

/-- Every one of the `89` strict boxes satisfies `0 ≤ lo_k ≤ hi_k ≤ 1` on all four coordinates. -/
theorem strictTwoSkeletonBox_valid : ∀ m : Fin 89, (strictTwoSkeletonBox m).Valid := by
  decide +kernel

/-- Every one of the `89` strict boxes has `sideSum ≤ 4095 / 4096`. -/
theorem strictTwoSkeletonBox_sideSum_le :
    ∀ m : Fin 89, (strictTwoSkeletonBox m).sideSum ≤ 4095 / 4096 := by
  decide +kernel

/-- Every one of the `89` strict boxes has strict `sideSum < 1`. -/
theorem strictTwoSkeletonBox_sideSum_lt_one (m : Fin 89) :
    (strictTwoSkeletonBox m).sideSum < 1 := by
  have hle := strictTwoSkeletonBox_sideSum_le m
  linarith

/-- Binary guillotine (kd-tree) partition of a 2D unit square `[0, 1]^2` into rectangles covered
by boxes in `Fin 89`. -/
inductive FaceKdTree where
  | leaf (boxIdx : Fin 89)
  | splitFirst (cut : ℚ) (lower upper : FaceKdTree)
  | splitSecond (cut : ℚ) (lower upper : FaceKdTree)
  deriving DecidableEq, Repr

/-- Boolean verifier checking that every leaf rectangle `[firstLo, firstHi] × [secondLo, secondHi]`
of a `FaceKdTree` on the 2-face `{x_fixedFirst = bitFirst, x_fixedSecond = bitSecond}` (with free
coordinates `freeFirst, freeSecond`) is contained in its assigned `QBox`. -/
def kdTreeCoversFace (fixedFirst fixedSecond freeFirst freeSecond : Fin 4)
    (bitFirst bitSecond firstLo firstHi secondLo secondHi : ℚ) : FaceKdTree → Bool
  | .leaf m =>
      let B := strictTwoSkeletonBox m
      decide ((B fixedFirst).1 ≤ bitFirst ∧ bitFirst ≤ (B fixedFirst).2 ∧
              (B fixedSecond).1 ≤ bitSecond ∧ bitSecond ≤ (B fixedSecond).2 ∧
              (B freeFirst).1 ≤ firstLo ∧ firstHi ≤ (B freeFirst).2 ∧
              (B freeSecond).1 ≤ secondLo ∧ secondHi ≤ (B freeSecond).2)
  | .splitFirst cut lower upper =>
      kdTreeCoversFace fixedFirst fixedSecond freeFirst freeSecond
        bitFirst bitSecond firstLo cut secondLo secondHi lower &&
      kdTreeCoversFace fixedFirst fixedSecond freeFirst freeSecond
        bitFirst bitSecond cut firstHi secondLo secondHi upper
  | .splitSecond cut lower upper =>
      kdTreeCoversFace fixedFirst fixedSecond freeFirst freeSecond
        bitFirst bitSecond firstLo firstHi secondLo cut lower &&
      kdTreeCoversFace fixedFirst fixedSecond freeFirst freeSecond
        bitFirst bitSecond firstLo firstHi cut secondHi upper

private theorem kdTreeCoversFace_sound
    {fixedFirst fixedSecond freeFirst freeSecond : Fin 4}
    {bitFirst bitSecond firstLo firstHi secondLo secondHi : ℚ}
    {tree : FaceKdTree}
    (htree : kdTreeCoversFace fixedFirst fixedSecond freeFirst freeSecond
      bitFirst bitSecond firstLo firstHi secondLo secondHi tree = true)
    (hcoverAxes : ∀ k : Fin 4,
      k = fixedFirst ∨ k = fixedSecond ∨ k = freeFirst ∨ k = freeSecond)
    {x : Fin 4 → ℝ}
    (hFixFirst : x fixedFirst = (bitFirst : ℝ))
    (hFixSecond : x fixedSecond = (bitSecond : ℝ))
    (hFreeFirst : (firstLo : ℝ) ≤ x freeFirst ∧ x freeFirst ≤ (firstHi : ℝ))
    (hFreeSecond : (secondLo : ℝ) ≤ x freeSecond ∧ x freeSecond ≤ (secondHi : ℝ)) :
    ∃ m : Fin 89, (strictTwoSkeletonBox m).Contains x := by
  induction tree generalizing firstLo firstHi secondLo secondHi with
  | leaf m =>
      dsimp [kdTreeCoversFace] at htree
      rw [decide_eq_true_eq] at htree
      rcases htree with
        ⟨qFixFirstLo, qFixFirstHi, qFixSecondLo, qFixSecondHi,
         qFreeFirstLo, qFreeFirstHi, qFreeSecondLo, qFreeSecondHi⟩
      have rFixFirstLo : ((strictTwoSkeletonBox m fixedFirst).1 : ℝ) ≤ bitFirst := by
        exact_mod_cast qFixFirstLo
      have rFixFirstHi : (bitFirst : ℝ) ≤ (strictTwoSkeletonBox m fixedFirst).2 := by
        exact_mod_cast qFixFirstHi
      have rFixSecondLo : ((strictTwoSkeletonBox m fixedSecond).1 : ℝ) ≤ bitSecond := by
        exact_mod_cast qFixSecondLo
      have rFixSecondHi : (bitSecond : ℝ) ≤ (strictTwoSkeletonBox m fixedSecond).2 := by
        exact_mod_cast qFixSecondHi
      have rFreeFirstLo : ((strictTwoSkeletonBox m freeFirst).1 : ℝ) ≤ firstLo := by
        exact_mod_cast qFreeFirstLo
      have rFreeFirstHi : (firstHi : ℝ) ≤ (strictTwoSkeletonBox m freeFirst).2 := by
        exact_mod_cast qFreeFirstHi
      have rFreeSecondLo : ((strictTwoSkeletonBox m freeSecond).1 : ℝ) ≤ secondLo := by
        exact_mod_cast qFreeSecondLo
      have rFreeSecondHi : (secondHi : ℝ) ≤ (strictTwoSkeletonBox m freeSecond).2 := by
        exact_mod_cast qFreeSecondHi
      refine ⟨m, fun k => ?_⟩
      rcases hcoverAxes k with rfl | rfl | rfl | rfl
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith [hFreeFirst.1], by linarith [hFreeFirst.2]⟩
      · exact ⟨by linarith [hFreeSecond.1], by linarith [hFreeSecond.2]⟩
  | splitFirst cut lower upper ihLower ihUpper =>
      dsimp [kdTreeCoversFace] at htree
      rw [Bool.and_eq_true] at htree
      rcases le_total (x freeFirst) (cut : ℝ) with hle | hge
      · exact ihLower htree.1 ⟨hFreeFirst.1, hle⟩ hFreeSecond
      · exact ihUpper htree.2 ⟨hge, hFreeFirst.2⟩ hFreeSecond
  | splitSecond cut lower upper ihLower ihUpper =>
      dsimp [kdTreeCoversFace] at htree
      rw [Bool.and_eq_true] at htree
      rcases le_total (x freeSecond) (cut : ℝ) with hle | hge
      · exact ihLower htree.1 hFreeFirst ⟨hFreeSecond.1, hle⟩
      · exact ihUpper htree.2 hFreeFirst ⟨hge, hFreeSecond.2⟩

/-- Metadata and kd-tree certificate for each of the `24` unit-square 2-faces of `[0, 1]^4`. -/
structure FaceCertificate where
  fixedFirst : Fin 4
  fixedSecond : Fin 4
  freeFirst : Fin 4
  freeSecond : Fin 4
  bitFirst : Bool
  bitSecond : Bool
  tree : FaceKdTree
  deriving DecidableEq, Repr

/-- The `24` face certificates (`6` coordinate pairs `× 4` corner bit assignments). -/
def unitTwoSkeletonCertificates : Fin 24 → FaceCertificate
  | ⟨0, _⟩ => ⟨0, 1, 2, 3, false, false,
      (.splitFirst (4465 / 16384 : ℚ) (.splitSecond (2625 / 8192 : ℚ) (.leaf 0) (.splitFirst (0 : ℚ) (.splitSecond (12919 / 16384 : ℚ) (.leaf 41) (.leaf 9)) (.splitSecond (12919 / 16384 : ℚ) (.leaf 41) (.leaf 9)))) (.splitSecond (259 / 1024 : ℚ) (.splitFirst (3211 / 4096 : ℚ) (.leaf 73) (.leaf 5)) (.splitFirst (3115 / 4096 : ℚ) (.splitSecond (1 : ℚ) (.splitFirst (4465 / 16384 : ℚ) (.splitSecond (125 / 256 : ℚ) (.leaf 73) (.leaf 74)) (.splitSecond (125 / 256 : ℚ) (.leaf 73) (.leaf 74))) (.leaf 74)) (.splitSecond (6183 / 8192 : ℚ) (.leaf 45) (.leaf 13)))))⟩
  | ⟨1, _⟩ => ⟨0, 1, 2, 3, false, true,
      (.splitFirst (1025 / 4096 : ℚ) (.splitSecond (4045 / 16384 : ℚ) (.leaf 3) (.splitFirst (0 : ℚ) (.splitSecond (6153 / 8192 : ℚ) (.leaf 43) (.leaf 11)) (.splitSecond (6153 / 8192 : ℚ) (.leaf 43) (.leaf 11)))) (.splitSecond (4055 / 16384 : ℚ) (.splitFirst (1537 / 2048 : ℚ) (.leaf 77) (.leaf 7)) (.splitFirst (12279 / 16384 : ℚ) (.splitSecond (1 : ℚ) (.splitFirst (1025 / 4096 : ℚ) (.splitSecond (1023 / 2048 : ℚ) (.leaf 77) (.leaf 78)) (.splitSecond (1023 / 2048 : ℚ) (.leaf 77) (.leaf 78))) (.leaf 78)) (.splitSecond (12311 / 16384 : ℚ) (.leaf 47) (.leaf 15)))))⟩
  | ⟨2, _⟩ => ⟨0, 1, 2, 3, true, false,
      (.splitFirst (251 / 1024 : ℚ) (.splitSecond (473 / 2048 : ℚ) (.leaf 2) (.splitFirst (0 : ℚ) (.splitSecond (3027 / 4096 : ℚ) (.leaf 42) (.leaf 10)) (.splitSecond (3027 / 4096 : ℚ) (.leaf 42) (.leaf 10)))) (.splitSecond (4151 / 16384 : ℚ) (.splitFirst (6101 / 8192 : ℚ) (.leaf 75) (.leaf 6)) (.splitFirst (6101 / 8192 : ℚ) (.splitSecond (1 : ℚ) (.splitFirst (251 / 1024 : ℚ) (.splitSecond (1 / 2 : ℚ) (.leaf 75) (.leaf 76)) (.splitSecond (1 / 2 : ℚ) (.leaf 75) (.leaf 76))) (.leaf 76)) (.splitSecond (12309 / 16384 : ℚ) (.leaf 46) (.leaf 14)))))⟩
  | ⟨3, _⟩ => ⟨0, 1, 2, 3, true, true,
      (.splitFirst (4103 / 16384 : ℚ) (.splitSecond (4103 / 16384 : ℚ) (.leaf 4) (.splitFirst (0 : ℚ) (.splitSecond (6131 / 8192 : ℚ) (.leaf 44) (.leaf 12)) (.splitSecond (6131 / 8192 : ℚ) (.leaf 44) (.leaf 12)))) (.splitSecond (4105 / 16384 : ℚ) (.splitFirst (12289 / 16384 : ℚ) (.leaf 79) (.leaf 8)) (.splitFirst (12289 / 16384 : ℚ) (.splitSecond (1 : ℚ) (.splitFirst (4103 / 16384 : ℚ) (.splitSecond (1 / 2 : ℚ) (.leaf 79) (.leaf 80)) (.splitSecond (1 / 2 : ℚ) (.leaf 79) (.leaf 80))) (.leaf 80)) (.splitSecond (6133 / 8192 : ℚ) (.leaf 48) (.leaf 16)))))⟩
  | ⟨4, _⟩ => ⟨0, 2, 1, 3, false, false,
      (.splitFirst (1061 / 4096 : ℚ) (.splitSecond (2625 / 8192 : ℚ) (.leaf 0) (.splitFirst (0 : ℚ) (.splitSecond (12919 / 16384 : ℚ) (.leaf 41) (.leaf 9)) (.splitSecond (12919 / 16384 : ℚ) (.leaf 41) (.leaf 9)))) (.splitSecond (4045 / 16384 : ℚ) (.splitFirst (12387 / 16384 : ℚ) (.leaf 25) (.leaf 3)) (.splitFirst (6183 / 8192 : ℚ) (.splitSecond (6151 / 8192 : ℚ) (.leaf 53) (.leaf 27)) (.splitSecond (6153 / 8192 : ℚ) (.leaf 43) (.leaf 11)))))⟩
  | ⟨5, _⟩ => ⟨0, 2, 1, 3, false, true,
      (.splitFirst (4233 / 16384 : ℚ) (.splitSecond (259 / 1024 : ℚ) (.leaf 5) (.splitFirst (0 : ℚ) (.splitSecond (6183 / 8192 : ℚ) (.leaf 45) (.leaf 13)) (.splitSecond (6183 / 8192 : ℚ) (.leaf 45) (.leaf 13)))) (.splitSecond (4055 / 16384 : ℚ) (.splitFirst (6187 / 8192 : ℚ) (.leaf 26) (.leaf 7)) (.splitFirst (6183 / 8192 : ℚ) (.splitSecond (12301 / 16384 : ℚ) (.leaf 54) (.leaf 28)) (.splitSecond (12311 / 16384 : ℚ) (.leaf 47) (.leaf 15)))))⟩
  | ⟨6, _⟩ => ⟨0, 2, 1, 3, true, false,
      (.splitFirst (4039 / 16384 : ℚ) (.splitSecond (473 / 2048 : ℚ) (.leaf 2) (.splitFirst (0 : ℚ) (.splitSecond (3027 / 4096 : ℚ) (.leaf 42) (.leaf 10)) (.splitSecond (3027 / 4096 : ℚ) (.leaf 42) (.leaf 10)))) (.splitSecond (4103 / 16384 : ℚ) (.splitFirst (6113 / 8192 : ℚ) (.leaf 29) (.leaf 4)) (.splitFirst (12267 / 16384 : ℚ) (.splitSecond (6127 / 8192 : ℚ) (.leaf 55) (.leaf 31)) (.splitSecond (6131 / 8192 : ℚ) (.leaf 44) (.leaf 12)))))⟩
  | ⟨7, _⟩ => ⟨0, 2, 1, 3, true, true,
      (.splitFirst (4039 / 16384 : ℚ) (.splitSecond (4151 / 16384 : ℚ) (.leaf 6) (.splitFirst (0 : ℚ) (.splitSecond (12309 / 16384 : ℚ) (.leaf 46) (.leaf 14)) (.splitSecond (12309 / 16384 : ℚ) (.leaf 46) (.leaf 14)))) (.splitSecond (4105 / 16384 : ℚ) (.splitFirst (6113 / 8192 : ℚ) (.leaf 30) (.leaf 8)) (.splitFirst (12261 / 16384 : ℚ) (.splitSecond (6131 / 8192 : ℚ) (.leaf 56) (.leaf 32)) (.splitSecond (6133 / 8192 : ℚ) (.leaf 48) (.leaf 16)))))⟩
  | ⟨8, _⟩ => ⟨0, 3, 1, 2, false, false,
      (.splitFirst (2099 / 8192 : ℚ) (.splitSecond (5119 / 16384 : ℚ) (.leaf 0) (.splitFirst (0 : ℚ) (.splitSecond (3211 / 4096 : ℚ) (.leaf 33) (.leaf 5)) (.splitSecond (3211 / 4096 : ℚ) (.leaf 33) (.leaf 5)))) (.splitSecond (1025 / 4096 : ℚ) (.splitFirst (12387 / 16384 : ℚ) (.leaf 65) (.leaf 3)) (.splitFirst (12383 / 16384 : ℚ) (.splitSecond (1 : ℚ) (.splitFirst (2099 / 8192 : ℚ) (.splitSecond (4095 / 8192 : ℚ) (.leaf 65) (.leaf 66)) (.splitSecond (4095 / 8192 : ℚ) (.leaf 65) (.leaf 66))) (.leaf 66)) (.splitSecond (1537 / 2048 : ℚ) (.leaf 37) (.leaf 7)))))⟩
  | ⟨9, _⟩ => ⟨0, 3, 1, 2, false, true,
      (.splitFirst (4179 / 16384 : ℚ) (.splitSecond (4465 / 16384 : ℚ) (.leaf 9) (.splitFirst (0 : ℚ) (.splitSecond (3115 / 4096 : ℚ) (.leaf 34) (.leaf 13)) (.splitSecond (3115 / 4096 : ℚ) (.leaf 34) (.leaf 13)))) (.splitSecond (1025 / 4096 : ℚ) (.splitFirst (6183 / 8192 : ℚ) (.leaf 67) (.leaf 11)) (.splitFirst (6183 / 8192 : ℚ) (.splitSecond (1 : ℚ) (.splitFirst (4179 / 16384 : ℚ) (.splitSecond (1 / 2 : ℚ) (.leaf 67) (.leaf 68)) (.splitSecond (1 / 2 : ℚ) (.leaf 67) (.leaf 68))) (.leaf 68)) (.splitSecond (12279 / 16384 : ℚ) (.leaf 38) (.leaf 15)))))⟩
  | ⟨10, _⟩ => ⟨0, 3, 1, 2, true, false,
      (.splitFirst (4039 / 16384 : ℚ) (.splitSecond (1935 / 8192 : ℚ) (.leaf 2) (.splitFirst (0 : ℚ) (.splitSecond (6101 / 8192 : ℚ) (.leaf 35) (.leaf 6)) (.splitSecond (6101 / 8192 : ℚ) (.leaf 35) (.leaf 6)))) (.splitSecond (2045 / 8192 : ℚ) (.splitFirst (6113 / 8192 : ℚ) (.leaf 69) (.leaf 4)) (.splitFirst (6113 / 8192 : ℚ) (.splitSecond (1 : ℚ) (.splitFirst (4039 / 16384 : ℚ) (.splitSecond (1 / 2 : ℚ) (.leaf 69) (.leaf 70)) (.splitSecond (1 / 2 : ℚ) (.leaf 69) (.leaf 70))) (.leaf 70)) (.splitSecond (12289 / 16384 : ℚ) (.leaf 39) (.leaf 8)))))⟩
  | ⟨11, _⟩ => ⟨0, 3, 1, 2, true, true,
      (.splitFirst (4065 / 16384 : ℚ) (.splitSecond (1973 / 8192 : ℚ) (.leaf 10) (.splitFirst (0 : ℚ) (.splitSecond (6101 / 8192 : ℚ) (.leaf 36) (.leaf 14)) (.splitSecond (6101 / 8192 : ℚ) (.leaf 36) (.leaf 14)))) (.splitSecond (4077 / 16384 : ℚ) (.splitFirst (3063 / 4096 : ℚ) (.leaf 71) (.leaf 12)) (.splitFirst (3063 / 4096 : ℚ) (.splitSecond (1 : ℚ) (.splitFirst (4065 / 16384 : ℚ) (.splitSecond (1 / 2 : ℚ) (.leaf 71) (.leaf 72)) (.splitSecond (1 / 2 : ℚ) (.leaf 71) (.leaf 72))) (.leaf 72)) (.splitSecond (12289 / 16384 : ℚ) (.leaf 40) (.leaf 16)))))⟩
  | ⟨12, _⟩ => ⟨1, 2, 0, 3, false, false,
      (.splitFirst (4205 / 16384 : ℚ) (.splitSecond (4327 / 16384 : ℚ) (.splitFirst (883 / 8192 : ℚ) (.leaf 0) (.leaf 1)) (.splitFirst (0 : ℚ) (.splitSecond (12919 / 16384 : ℚ) (.leaf 81) (.leaf 9)) (.splitSecond (12919 / 16384 : ℚ) (.leaf 81) (.leaf 9)))) (.splitSecond (4327 / 16384 : ℚ) (.splitFirst (12387 / 16384 : ℚ) (.leaf 17) (.leaf 2)) (.splitFirst (6181 / 8192 : ℚ) (.splitSecond (3027 / 4096 : ℚ) (.splitFirst (3893 / 8192 : ℚ) (.leaf 81) (.leaf 82)) (.leaf 21)) (.splitSecond (3027 / 4096 : ℚ) (.leaf 82) (.leaf 10)))))⟩
  | ⟨13, _⟩ => ⟨1, 2, 0, 3, false, true,
      (.splitFirst (4205 / 16384 : ℚ) (.splitSecond (4151 / 16384 : ℚ) (.leaf 5) (.splitFirst (0 : ℚ) (.splitSecond (6183 / 8192 : ℚ) (.leaf 85) (.leaf 13)) (.splitSecond (6183 / 8192 : ℚ) (.leaf 85) (.leaf 13)))) (.splitSecond (4151 / 16384 : ℚ) (.splitFirst (12377 / 16384 : ℚ) (.leaf 19) (.leaf 6)) (.splitFirst (12327 / 16384 : ℚ) (.splitSecond (12309 / 16384 : ℚ) (.splitFirst (8163 / 16384 : ℚ) (.leaf 85) (.leaf 86)) (.leaf 23)) (.splitSecond (12309 / 16384 : ℚ) (.leaf 86) (.leaf 14)))))⟩
  | ⟨14, _⟩ => ⟨1, 2, 0, 3, true, false,
      (.splitFirst (4183 / 16384 : ℚ) (.splitSecond (4091 / 16384 : ℚ) (.leaf 3) (.splitFirst (0 : ℚ) (.splitSecond (6153 / 8192 : ℚ) (.leaf 83) (.leaf 11)) (.splitSecond (6153 / 8192 : ℚ) (.leaf 83) (.leaf 11)))) (.splitSecond (4103 / 16384 : ℚ) (.splitFirst (773 / 1024 : ℚ) (.leaf 18) (.leaf 4)) (.splitFirst (6181 / 8192 : ℚ) (.splitSecond (6131 / 8192 : ℚ) (.splitFirst (2041 / 4096 : ℚ) (.leaf 83) (.leaf 84)) (.leaf 22)) (.splitSecond (6131 / 8192 : ℚ) (.leaf 84) (.leaf 12)))))⟩
  | ⟨15, _⟩ => ⟨1, 2, 0, 3, true, true,
      (.splitFirst (4183 / 16384 : ℚ) (.splitSecond (2049 / 8192 : ℚ) (.leaf 7) (.splitFirst (0 : ℚ) (.splitSecond (12311 / 16384 : ℚ) (.leaf 87) (.leaf 15)) (.splitSecond (12311 / 16384 : ℚ) (.leaf 87) (.leaf 15)))) (.splitSecond (4105 / 16384 : ℚ) (.splitFirst (6181 / 8192 : ℚ) (.leaf 20) (.leaf 8)) (.splitFirst (12349 / 16384 : ℚ) (.splitSecond (6133 / 8192 : ℚ) (.splitFirst (8167 / 16384 : ℚ) (.leaf 87) (.leaf 88)) (.leaf 24)) (.splitSecond (6133 / 8192 : ℚ) (.leaf 88) (.leaf 16)))))⟩
  | ⟨16, _⟩ => ⟨1, 3, 0, 2, false, false,
      (.splitFirst (4455 / 16384 : ℚ) (.splitSecond (5119 / 16384 : ℚ) (.splitFirst (883 / 8192 : ℚ) (.leaf 0) (.leaf 1)) (.splitFirst (0 : ℚ) (.splitSecond (3211 / 4096 : ℚ) (.leaf 33) (.leaf 5)) (.splitSecond (3211 / 4096 : ℚ) (.leaf 33) (.leaf 5)))) (.splitSecond (1935 / 8192 : ℚ) (.splitFirst (12387 / 16384 : ℚ) (.leaf 17) (.leaf 2)) (.splitFirst (12377 / 16384 : ℚ) (.splitSecond (1541 / 2048 : ℚ) (.leaf 49) (.leaf 19)) (.splitSecond (6101 / 8192 : ℚ) (.leaf 35) (.leaf 6)))))⟩
  | ⟨17, _⟩ => ⟨1, 3, 0, 2, false, true,
      (.splitFirst (4205 / 16384 : ℚ) (.splitSecond (4465 / 16384 : ℚ) (.leaf 9) (.splitFirst (0 : ℚ) (.splitSecond (3115 / 4096 : ℚ) (.leaf 34) (.leaf 13)) (.splitSecond (3115 / 4096 : ℚ) (.leaf 34) (.leaf 13)))) (.splitSecond (1973 / 8192 : ℚ) (.splitFirst (6181 / 8192 : ℚ) (.leaf 21) (.leaf 10)) (.splitFirst (12327 / 16384 : ℚ) (.splitSecond (6101 / 8192 : ℚ) (.leaf 51) (.leaf 23)) (.splitSecond (6101 / 8192 : ℚ) (.leaf 36) (.leaf 14)))))⟩
  | ⟨18, _⟩ => ⟨1, 3, 0, 2, true, false,
      (.splitFirst (4183 / 16384 : ℚ) (.splitSecond (1025 / 4096 : ℚ) (.leaf 3) (.splitFirst (0 : ℚ) (.splitSecond (1537 / 2048 : ℚ) (.leaf 37) (.leaf 7)) (.splitSecond (1537 / 2048 : ℚ) (.leaf 37) (.leaf 7)))) (.splitSecond (2045 / 8192 : ℚ) (.splitFirst (773 / 1024 : ℚ) (.leaf 18) (.leaf 4)) (.splitFirst (6181 / 8192 : ℚ) (.splitSecond (12289 / 16384 : ℚ) (.leaf 50) (.leaf 20)) (.splitSecond (12289 / 16384 : ℚ) (.leaf 39) (.leaf 8)))))⟩
  | ⟨19, _⟩ => ⟨1, 3, 0, 2, true, true,
      (.splitFirst (4183 / 16384 : ℚ) (.splitSecond (1025 / 4096 : ℚ) (.leaf 11) (.splitFirst (0 : ℚ) (.splitSecond (12279 / 16384 : ℚ) (.leaf 38) (.leaf 15)) (.splitSecond (12279 / 16384 : ℚ) (.leaf 38) (.leaf 15)))) (.splitSecond (4077 / 16384 : ℚ) (.splitFirst (6181 / 8192 : ℚ) (.leaf 22) (.leaf 12)) (.splitFirst (12349 / 16384 : ℚ) (.splitSecond (12289 / 16384 : ℚ) (.leaf 52) (.leaf 24)) (.splitSecond (12289 / 16384 : ℚ) (.leaf 40) (.leaf 16)))))⟩
  | ⟨20, _⟩ => ⟨2, 3, 0, 1, false, false,
      (.splitFirst (4191 / 16384 : ℚ) (.splitSecond (1061 / 4096 : ℚ) (.splitFirst (883 / 8192 : ℚ) (.leaf 0) (.leaf 1)) (.splitFirst (0 : ℚ) (.splitSecond (12387 / 16384 : ℚ) (.leaf 25) (.leaf 3)) (.splitSecond (12387 / 16384 : ℚ) (.leaf 25) (.leaf 3)))) (.splitSecond (1983 / 8192 : ℚ) (.splitFirst (12387 / 16384 : ℚ) (.leaf 57) (.leaf 2)) (.splitFirst (773 / 1024 : ℚ) (.splitSecond (1 : ℚ) (.splitFirst (4191 / 16384 : ℚ) (.splitSecond (8183 / 16384 : ℚ) (.leaf 57) (.leaf 58)) (.splitSecond (8183 / 16384 : ℚ) (.leaf 57) (.leaf 58))) (.leaf 58)) (.splitSecond (6113 / 8192 : ℚ) (.leaf 29) (.leaf 4)))))⟩
  | ⟨21, _⟩ => ⟨2, 3, 0, 1, false, true,
      (.splitFirst (4175 / 16384 : ℚ) (.splitSecond (1061 / 4096 : ℚ) (.leaf 9) (.splitFirst (0 : ℚ) (.splitSecond (6183 / 8192 : ℚ) (.leaf 27) (.leaf 11)) (.splitSecond (6183 / 8192 : ℚ) (.leaf 27) (.leaf 11)))) (.splitSecond (4039 / 16384 : ℚ) (.splitFirst (6181 / 8192 : ℚ) (.leaf 61) (.leaf 10)) (.splitFirst (6181 / 8192 : ℚ) (.splitSecond (1 : ℚ) (.splitFirst (4175 / 16384 : ℚ) (.splitSecond (1 / 2 : ℚ) (.leaf 61) (.leaf 62)) (.splitSecond (1 / 2 : ℚ) (.leaf 61) (.leaf 62))) (.leaf 62)) (.splitSecond (3063 / 4096 : ℚ) (.leaf 31) (.leaf 12)))))⟩
  | ⟨22, _⟩ => ⟨2, 3, 0, 1, true, false,
      (.splitFirst (4183 / 16384 : ℚ) (.splitSecond (4233 / 16384 : ℚ) (.leaf 5) (.splitFirst (0 : ℚ) (.splitSecond (6187 / 8192 : ℚ) (.leaf 26) (.leaf 7)) (.splitSecond (6187 / 8192 : ℚ) (.leaf 26) (.leaf 7)))) (.splitSecond (1987 / 8192 : ℚ) (.splitFirst (12377 / 16384 : ℚ) (.leaf 59) (.leaf 6)) (.splitFirst (6181 / 8192 : ℚ) (.splitSecond (1 : ℚ) (.splitFirst (4183 / 16384 : ℚ) (.splitSecond (8185 / 16384 : ℚ) (.leaf 59) (.leaf 60)) (.splitSecond (8185 / 16384 : ℚ) (.leaf 59) (.leaf 60))) (.leaf 60)) (.splitSecond (6113 / 8192 : ℚ) (.leaf 30) (.leaf 8)))))⟩
  | _ => ⟨2, 3, 0, 1, true, true,
      (.splitFirst (2081 / 8192 : ℚ) (.splitSecond (4233 / 16384 : ℚ) (.leaf 13) (.splitFirst (0 : ℚ) (.splitSecond (6183 / 8192 : ℚ) (.leaf 28) (.leaf 15)) (.splitSecond (6183 / 8192 : ℚ) (.leaf 28) (.leaf 15)))) (.splitSecond (4039 / 16384 : ℚ) (.splitFirst (12327 / 16384 : ℚ) (.leaf 63) (.leaf 14)) (.splitFirst (12349 / 16384 : ℚ) (.splitSecond (1 : ℚ) (.splitFirst (2081 / 8192 : ℚ) (.splitSecond (1 / 2 : ℚ) (.leaf 63) (.leaf 64)) (.splitSecond (1 / 2 : ℚ) (.leaf 63) (.leaf 64))) (.leaf 64)) (.splitSecond (3063 / 4096 : ℚ) (.leaf 32) (.leaf 16)))))⟩

private def certValid (c : FaceCertificate) : Bool :=
  kdTreeCoversFace c.fixedFirst c.fixedSecond c.freeFirst c.freeSecond
    (if c.bitFirst then 1 else 0) (if c.bitSecond then 1 else 0)
    0 1 0 1 c.tree

private theorem all_unitTwoSkeletonCertificates_valid :
    ∀ idx : Fin 24, certValid (unitTwoSkeletonCertificates idx) = true := by
  decide +kernel

private theorem cert_axes_cover :
    ∀ (idx : Fin 24) (k : Fin 4),
      let c := unitTwoSkeletonCertificates idx
      k = c.fixedFirst ∨ k = c.fixedSecond ∨ k = c.freeFirst ∨ k = c.freeSecond := by
  decide +kernel

private def pairFaceIndex (i j : Fin 4) (bi bj : Bool) : Fin 24 :=
  let pairNum : ℕ :=
    if (i.val == 0 && j.val == 1) || (i.val == 1 && j.val == 0) then 0
    else if (i.val == 0 && j.val == 2) || (i.val == 2 && j.val == 0) then 1
    else if (i.val == 0 && j.val == 3) || (i.val == 3 && j.val == 0) then 2
    else if (i.val == 1 && j.val == 2) || (i.val == 2 && j.val == 1) then 3
    else if (i.val == 1 && j.val == 3) || (i.val == 3 && j.val == 1) then 4
    else 5
  let bFirst := if i.val < j.val then bi else bj
  let bSecond := if i.val < j.val then bj else bi
  let bitNum := (if bFirst then 2 else 0) + (if bSecond then 1 else 0)
  ⟨4 * pairNum + bitNum, by
    have hPairLe : pairNum ≤ 5 := by
      dsimp [pairNum]
      split_ifs <;> omega
    have hBitLe : bitNum ≤ 3 := by
      dsimp [bitNum]
      split_ifs <;> omega
    omega⟩

private theorem pairFaceIndex_spec :
    ∀ (i j : Fin 4) (bi bj : Bool), i ≠ j →
      let c := unitTwoSkeletonCertificates (pairFaceIndex i j bi bj)
      (i.val < j.val → c.fixedFirst = i ∧ c.fixedSecond = j ∧ c.bitFirst = bi ∧ c.bitSecond = bj) ∧
      (j.val < i.val → c.fixedFirst = j ∧ c.fixedSecond = i ∧ c.bitFirst = bj ∧ c.bitSecond = bi) := by
  decide +kernel

/-- The `89` strict boxes (`sideSum ≤ 4095 / 4096 < 1`) cover the entire 2-skeleton
(all `24` unit squares) of `[0, 1]^4`. -/
theorem strictTwoSkeletonBox_covers_unitTwoSkeleton {x : Fin 4 → ℝ} (hx : InUnitTwoSkeleton x) :
    ∃ m : Fin 89, (strictTwoSkeletonBox m).Contains x := by
  obtain ⟨hbox, i, j, hij, hi, hj⟩ := hx
  let bi : Bool := decide (x i = 1)
  let bj : Bool := decide (x j = 1)
  have hxi : x i = ((if bi then (1 : ℚ) else 0) : ℝ) := by
    rcases hi with hZero | hOne
    · have hb : bi = false := decide_eq_false (by linarith)
      rw [hb]
      norm_num [hZero]
    · have hb : bi = true := decide_eq_true hOne
      rw [hb]
      norm_num [hOne]
  have hxj : x j = ((if bj then (1 : ℚ) else 0) : ℝ) := by
    rcases hj with hZero | hOne
    · have hb : bj = false := decide_eq_false (by linarith)
      rw [hb]
      norm_num [hZero]
    · have hb : bj = true := decide_eq_true hOne
      rw [hb]
      norm_num [hOne]
  let idx := pairFaceIndex i j bi bj
  let c := unitTwoSkeletonCertificates idx
  have hvalid : kdTreeCoversFace c.fixedFirst c.fixedSecond c.freeFirst c.freeSecond
      (if c.bitFirst then 1 else 0) (if c.bitSecond then 1 else 0) 0 1 0 1 c.tree = true :=
    all_unitTwoSkeletonCertificates_valid idx
  have hspec := pairFaceIndex_spec i j bi bj hij
  have hFix : x c.fixedFirst = ((if c.bitFirst then (1 : ℚ) else 0) : ℝ) ∧
      x c.fixedSecond = ((if c.bitSecond then (1 : ℚ) else 0) : ℝ) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · obtain ⟨hFirstAxis, hSecondAxis, hFirstBit, hSecondBit⟩ := hspec.1 hlt
      dsimp [c, idx] at *
      rw [hFirstAxis, hSecondAxis, hFirstBit, hSecondBit]
      exact ⟨hxi, hxj⟩
    · obtain ⟨hFirstAxis, hSecondAxis, hFirstBit, hSecondBit⟩ := hspec.2 hgt
      dsimp [c, idx] at *
      rw [hFirstAxis, hSecondAxis, hFirstBit, hSecondBit]
      exact ⟨hxj, hxi⟩
  exact kdTreeCoversFace_sound hvalid (cert_axes_cover idx)
    (by cases hBit : c.bitFirst <;> simpa [hBit] using hFix.1)
    (by cases hBit : c.bitSecond <;> simpa [hBit] using hFix.2)
    ⟨by simpa using (hbox c.freeFirst).1, by simpa using (hbox c.freeFirst).2⟩
    ⟨by simpa using (hbox c.freeSecond).1, by simpa using (hbox c.freeSecond).2⟩

end TruthMines.HadwigerCoveringFourDim
