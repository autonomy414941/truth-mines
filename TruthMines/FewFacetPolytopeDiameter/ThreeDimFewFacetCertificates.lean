import TruthMines.FewFacetPolytopeDiameter.CanonicalPathCompleteness

/-!
# Three-Dimensional Few-Facet Geodesic Refutations (`(3, 7, 5)` and `(3, 8, 6)`)

Trimmed pure-RUP kernel refutations (`decide +kernel`, zero `native_decide`) for the off-diagonal
three-dimensional link configurations arising when contracting a `4`- or `5`-dimensional polytope
with at most `d + 5` facets at a shared vertex:

- `(d, n, k) = (3, 7, 5)`: `2` canonical path types (`51` active clauses, `47` RUP steps),
- `(d, n, k) = (3, 8, 6)`: `21` canonical path types (`854` active clauses, `777` RUP steps).
-/

set_option autoImplicit false

namespace TruthMines.FewFacetPolytopeDiameter

/-- Batch verifier checking `verifyPathRefutation m n k` across a list of `(path, rules, steps)`
entries. -/
def verifyPathBatch (m n k : ℕ)
    (batch : List (List (List ℕ) × List ClauseRule × List (Clause × List ℕ))) : Bool :=
  batch.all (fun p => verifyPathRefutation m n k p.1 p.2.1 p.2.2)

theorem verifyPathBatch_append (m n k : ℕ)
    (xs ys : List (List (List ℕ) × List ClauseRule × List (Clause × List ℕ))) :
    verifyPathBatch m n k (xs ++ ys) = (verifyPathBatch m n k xs && verifyPathBatch m n k ys) := by
  simp [verifyPathBatch, List.all_append]

theorem exists_refutation_of_verifyPathBatch {m n k : ℕ} :
    ∀ (batch : List (List (List ℕ) × List ClauseRule × List (Clause × List ℕ))),
      verifyPathBatch m n k batch = true →
      ∀ path ∈ batch.map Prod.fst,
        ∃ rules steps, verifyPathRefutation m n k path rules steps = true
  | [], _, _, hmem => by simp at hmem
  | (p, r, s) :: rest, hok, path, hmem => by
      simp only [verifyPathBatch, List.all_cons, Bool.and_eq_true] at hok
      simp only [List.map_cons, List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · exact ⟨r, s, hok.1⟩
      · exact exists_refutation_of_verifyPathBatch rest hok.2 path hrest

private def threeDimSevenVertexAlphaPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [0, 3, 4], [0, 3, 5], [3, 5, 6]]

private def threeDimSevenVertexAlphaRules : List ClauseRule :=
  [
    .gp [1, 3] 0 2 4 6 true false false true,
    .gp [1, 3] 0 2 5 6 false false true false,
    .facIfAllNeg [1, 2, 3],
    .facIfAllNeg [1, 3, 6],
    .facIfAllNeg [3, 5, 6],
    .pathSideEq1 1 0,
    .pathSideEq1 1 1,
    .pathSideEq1 1 2,
    .pathSideEq1 2 0,
    .pathSideEq2 3 0,
    .pathSideEq1 3 1,
    .pathSideEq1 4 0,
    .pathSideEq1 4 1,
    .pathSideEq2 4 2,
    .pathSideEq1 5 0,
    .pathSideEq1 5 1,
    .pathSideEq1 5 2,
    .orientFirst,
    .reachStart,
    .reachStep 0 [0, 1, 2] 0 3,
    .reachStep 1 [1, 2, 3] 2 6,
    .reachStay 2 [1, 3, 6],
    .reachStep 3 [1, 3, 6] 1 5,
    .reachStay 3 [3, 5, 6],
    .notReachEnd
  ]

private def threeDimSevenVertexAlphaSteps : List (Clause × List ℕ) :=
  [
    ([⟨90, false⟩], [18, 6]),
    ([⟨138, false⟩], [26, 7]),
    ([⟨87, false⟩], [26, 9]),
    ([⟨234, false⟩], [27, 8]),
    ([⟨81, false⟩], [28, 10]),
    ([⟨171, false⟩], [28, 11]),
    ([⟨43, true⟩], [18, 26, 27, 29, 3]),
    ([⟨135, true⟩], [31, 13]),
    ([⟨315, true⟩], [31, 14]),
    ([⟨129, true⟩], [33, 12]),
    ([⟨318, true⟩], [34, 15]),
    ([⟨324, true⟩], [36, 16]),
    ([⟨360, false⟩], [37, 17]),
    ([⟨225, true⟩], [18, 27, 29, 35, 36, 2]),
    ([⟨270, true⟩], [18, 26, 29, 30, 39, 1]),
    ([⟨313, true⟩], [34, 36, 37, 38, 5]),
    ([⟨223, true⟩], [29, 36, 39, 40, 4]),
    ([⟨428, true⟩], [19, 32, 20]),
    ([⟨992, true⟩], [42, 43, 21]),
    ([⟨1376, true⟩], [44, 22]),
    ([⟨1466, true⟩], [25, 41, 45, 23]),
    ([⟨1850, true⟩], [46, 24]),
    ([], [25, 47])
  ]

private lemma threeDimSevenVertexAlpha_valid : verifyPathRefutation 2 7 5 threeDimSevenVertexAlphaPath threeDimSevenVertexAlphaRules threeDimSevenVertexAlphaSteps = true := by
  decide +kernel

private def threeDimSevenVertexBetaPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [0, 3, 4], [0, 4, 5], [4, 5, 6]]

private def threeDimSevenVertexBetaRules : List ClauseRule :=
  [
    .gp [2, 4] 0 1 3 6 false true true false,
    .gp [2, 4] 0 3 5 6 false true false true,
    .facIfAllNeg [1, 2, 3],
    .facIfAllPos [2, 3, 4],
    .facIfAllPos [2, 4, 6],
    .facIfAllPos [4, 5, 6],
    .pathSideEq2 0 0,
    .pathSideEq1 1 0,
    .pathSideEq1 1 1,
    .pathSideEq1 1 2,
    .pathSideEq1 2 0,
    .pathSideEq2 2 1,
    .pathSideEq2 2 2,
    .pathSideEq1 3 1,
    .pathSideEq2 4 1,
    .pathSideEq1 4 2,
    .pathSideEq2 5 0,
    .pathSideEq2 5 1,
    .pathSideEq2 5 2,
    .orientFirst,
    .reachStart,
    .reachStep 0 [0, 1, 2] 0 3,
    .reachStep 1 [1, 2, 3] 1 4,
    .reachStep 2 [2, 3, 4] 3 6,
    .reachStep 3 [2, 4, 6] 2 5,
    .notReachEnd
  ]

private def threeDimSevenVertexBetaSteps : List (Clause × List ℕ) :=
  [
    ([⟨69, true⟩], [20, 7]),
    ([⟨90, false⟩], [20, 8]),
    ([⟨138, false⟩], [28, 9]),
    ([⟨87, false⟩], [28, 11]),
    ([⟨180, true⟩], [28, 12]),
    ([⟨234, false⟩], [29, 10]),
    ([⟨171, false⟩], [30, 14]),
    ([⟨276, true⟩], [31, 13]),
    ([⟨43, true⟩], [20, 28, 29, 32, 3]),
    ([⟨159, false⟩], [33, 15]),
    ([⟨339, false⟩], [33, 16]),
    ([⟨85, true⟩], [28, 30, 31, 34, 4]),
    ([⟨342, false⟩], [37, 17]),
    ([⟨348, false⟩], [39, 18]),
    ([⟨255, false⟩], [30, 31, 34, 36, 40, 2]),
    ([⟨258, false⟩], [27, 28, 30, 34, 41, 1]),
    ([⟨360, false⟩], [40, 19]),
    ([⟨253, true⟩], [34, 40, 41, 42, 5]),
    ([⟨337, true⟩], [37, 39, 40, 43, 6]),
    ([⟨428, true⟩], [21, 35, 22]),
    ([⟨854, true⟩], [38, 46, 23]),
    ([⟨1406, true⟩], [44, 47, 24]),
    ([⟨1874, true⟩], [45, 48, 25]),
    ([], [26, 49])
  ]

private lemma threeDimSevenVertexBeta_valid : verifyPathRefutation 2 7 5 threeDimSevenVertexBetaPath threeDimSevenVertexBetaRules threeDimSevenVertexBetaSteps = true := by
  decide +kernel

private def threeDimSevenVertexCertificates : List (List (List ℕ) × List ClauseRule × List (Clause × List ℕ)) :=
  [
  (threeDimSevenVertexAlphaPath, threeDimSevenVertexAlphaRules, threeDimSevenVertexAlphaSteps),
  (threeDimSevenVertexBetaPath, threeDimSevenVertexBetaRules, threeDimSevenVertexBetaSteps)
]

private theorem threeDimSevenVertexCertificates_valid : verifyPathBatch 2 7 5 threeDimSevenVertexCertificates = true := by
  simp [verifyPathBatch, threeDimSevenVertexCertificates, threeDimSevenVertexAlpha_valid, threeDimSevenVertexBeta_valid]

private lemma threeDimSevenVertex_types_eq :
    enumerateTypes 3 7 5 = threeDimSevenVertexCertificates.map Prod.fst := by
  decide +kernel

/-- No rank-`4` uniform chirotope on `7` elements (`d = 3, n = 7`) admits an end-disjoint facet
geodesic of length `5`. -/
theorem no_disjoint_geodesic_three_dim_seven_vertices (C : UniformChirotope 2 7)
    (P : Fin 6 → Finset (Fin 7)) : ¬ C.IsDisjointFacetGeodesic P :=
  no_disjoint_geodesic_of_every_type_refuted (by omega) threeDimSevenVertex_types_eq
    (exists_refutation_of_verifyPathBatch _ threeDimSevenVertexCertificates_valid) C P

private def threeDimEightVertexAlphaPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [0, 3, 4], [0, 3, 5], [0, 5, 6], [4, 5, 6]]

private def threeDimEightVertexAlphaRules : List ClauseRule :=
  [
    .gp [0, 2] 1 3 4 6 true false false false,
    .gp [0, 2] 1 3 5 6 false false false false,
    .gp [4, 6] 0 2 3 5 false true false false,
    .pathSideEq2 0 0,
    .pathSideEq2 0 1,
    .pathSideEq2 0 2,
    .pathSideEq1 1 0,
    .pathSideEq1 2 0,
    .pathSideEq2 2 1,
    .pathSideEq2 2 2,
    .pathSideEq1 3 1,
    .pathSideEq1 3 2,
    .pathSideEq1 4 1,
    .pathSideEq2 4 2,
    .pathSideEq1 5 1,
    .pathSideEq2 5 2,
    .pathSideEq1 6 0,
    .pathSideEq1 6 1,
    .pathSideEq1 6 2,
    .pathSideEq2 6 2,
    .orientFirst
  ]

private def threeDimEightVertexAlphaSteps : List (Clause × List ℕ) :=
  [
    ([⟨69, true⟩], [21, 4]),
    ([⟨90, false⟩], [21, 7]),
    ([⟨117, true⟩], [22, 5]),
    ([⟨87, false⟩], [23, 8]),
    ([⟨180, true⟩], [23, 9]),
    ([⟨213, true⟩], [24, 6]),
    ([⟨171, false⟩], [25, 11]),
    ([⟨276, true⟩], [26, 10]),
    ([⟨267, false⟩], [28, 12]),
    ([⟨135, true⟩], [28, 13]),
    ([⟨315, true⟩], [28, 14]),
    ([⟨303, true⟩], [32, 15]),
    ([⟨339, true⟩], [32, 16]),
    ([⟨231, true⟩], [21, 24, 27, 31, 33, 2]),
    ([⟨255, true⟩], [21, 22, 25, 27, 35, 1]),
    ([⟨342, true⟩], [34, 17]),
    ([⟨360, false⟩], [29, 30, 34, 36, 20, 3]),
    ([⟨348, true⟩], [37, 18]),
    ([], [38, 39, 19])
  ]

private lemma threeDimEightVertexAlpha_valid : verifyPathRefutation 2 8 6 threeDimEightVertexAlphaPath threeDimEightVertexAlphaRules threeDimEightVertexAlphaSteps = true := by
  decide +kernel

private def threeDimEightVertexBetaPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [0, 3, 4], [0, 3, 5], [0, 5, 6], [5, 6, 7]]

private def threeDimEightVertexBetaRules : List ClauseRule :=
  [
    .gp [0, 1] 2 3 4 6 false true true true,
    .gp [0, 1] 2 3 6 7 true true true true,
    .gp [0, 2] 1 3 4 5 true false false false,
    .gp [0, 2] 1 3 4 6 true false false false,
    .gp [0, 2] 1 3 4 7 true false false false,
    .gp [0, 2] 1 3 5 6 false false false false,
    .gp [0, 3] 1 2 6 7 true true false false,
    .gp [0, 6] 1 2 3 5 true true false true,
    .gp [0, 6] 1 3 5 7 false true true false,
    .facIfAllNeg [0, 1, 6],
    .facIfAllPos [0, 2, 4],
    .facIfAllNeg [0, 3, 4],
    .facIfAllPos [0, 3, 5],
    .facIfAllPos [0, 5, 6],
    .facIfAllNeg [5, 6, 7],
    .pathSideEq2 0 0,
    .pathSideEq2 0 1,
    .pathSideEq2 0 2,
    .pathSideEq2 0 3,
    .pathSideEq1 1 0,
    .pathSideEq1 2 0,
    .pathSideEq2 3 0,
    .pathSideEq1 3 1,
    .pathSideEq1 3 2,
    .pathSideEq1 3 3,
    .pathSideEq1 4 0,
    .pathSideEq1 4 1,
    .pathSideEq2 4 2,
    .pathSideEq2 4 3,
    .pathSideEq1 5 0,
    .pathSideEq1 5 1,
    .pathSideEq2 5 2,
    .pathSideEq2 5 3,
    .pathSideEq1 6 0,
    .pathSideEq1 6 1,
    .pathSideEq1 6 2,
    .pathSideEq1 6 3,
    .orientFirst,
    .reachStart,
    .reachStay 0 [0, 1, 2],
    .reachStep 0 [0, 1, 2] 1 4,
    .reachStay 1 [0, 1, 2],
    .reachStep 1 [0, 2, 4] 2 3,
    .reachStep 2 [0, 1, 2] 2 6,
    .reachStep 2 [0, 3, 4] 4 5,
    .reachStep 3 [0, 1, 6] 1 5,
    .reachStep 3 [0, 3, 5] 3 6,
    .reachStep 4 [0, 5, 6] 0 7,
    .notReachEnd
  ]

private def threeDimEightVertexBetaSteps : List (Clause × List ℕ) :=
  [
    ([⟨69, true⟩], [38, 16]),
    ([⟨90, false⟩], [38, 20]),
    ([⟨117, true⟩], [50, 17]),
    ([⟨87, false⟩], [51, 21]),
    ([⟨213, true⟩], [52, 18]),
    ([⟨81, false⟩], [53, 22]),
    ([⟨171, false⟩], [53, 23]),
    ([⟨405, true⟩], [54, 19]),
    ([⟨267, false⟩], [56, 24]),
    ([⟨135, true⟩], [56, 27]),
    ([⟨315, true⟩], [56, 28]),
    ([⟨459, false⟩], [58, 25]),
    ([⟨129, true⟩], [59, 26]),
    ([⟨159, true⟩], [38, 50, 52, 53, 59, 3]),
    ([⟨507, true⟩], [60, 29]),
    ([⟨303, true⟩], [60, 31]),
    ([⟨339, true⟩], [60, 32]),
    ([⟨76, true⟩], [53, 55, 56, 58, 61, 12]),
    ([⟨124, true⟩], [56, 59, 60, 62, 64, 13]),
    ([⟨231, true⟩], [38, 52, 54, 59, 65, 6]),
    ([⟨255, true⟩], [38, 50, 53, 54, 69, 4]),
    ([⟨297, true⟩], [65, 30]),
    ([⟨225, true⟩], [54, 60, 65, 69, 71, 8]),
    ([⟨249, true⟩], [38, 50, 54, 55, 72, 1]),
    ([⟨675, true⟩], [66, 33]),
    ([⟨678, true⟩], [74, 34]),
    ([⟨292, true⟩], [60, 65, 66, 71, 74, 14]),
    ([⟨684, true⟩], [75, 35]),
    ([⟨696, true⟩], [77, 36]),
    ([⟨720, true⟩], [78, 37]),
    ([⟨673, true⟩], [74, 75, 77, 78, 79, 15]),
    ([⟨791, true⟩], [39, 40]),
    ([⟨1559, true⟩], [81, 42]),
    ([⟨202, false⟩, ⟨2507, true⟩], [82, 44]),
    ([⟨3365, false⟩], [49, 80, 48]),
    ([⟨2507, false⟩], [76, 84, 46]),
    ([⟨2429, false⟩], [76, 84, 47]),
    ([⟨202, false⟩], [85, 83]),
    ([⟨1613, false⟩], [68, 86, 45]),
    ([⟨585, true⟩], [54, 71, 72, 73, 87, 10]),
    ([⟨833, false⟩], [67, 88, 43]),
    ([⟨417, true⟩], [38, 54, 57, 72, 89, 2]),
    ([⟨603, true⟩], [60, 71, 72, 74, 89, 9]),
    ([⟨64, false⟩], [39, 90, 41]),
    ([⟨423, true⟩], [38, 69, 72, 91, 92, 7]),
    ([⟨447, true⟩], [38, 50, 53, 57, 94, 5]),
    ([], [50, 53, 63, 70, 93, 95, 11])
  ]

private lemma threeDimEightVertexBeta_valid : verifyPathRefutation 2 8 6 threeDimEightVertexBetaPath threeDimEightVertexBetaRules threeDimEightVertexBetaSteps = true := by
  decide +kernel

private def threeDimEightVertexGammaPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [0, 3, 4], [0, 3, 5], [3, 5, 6], [3, 6, 7]]

private def threeDimEightVertexGammaRules : List ClauseRule :=
  [
    .gp [1, 3] 0 2 5 7 false false true false,
    .gp [3, 4] 0 5 6 7 true false false false,
    .gp [3, 7] 1 2 4 5 true false true false,
    .gp [3, 7] 1 2 5 6 true false true false,
    .gp [3, 7] 2 4 5 6 true false true false,
    .facIfAllNeg [1, 2, 3],
    .facIfAllNeg [1, 3, 7],
    .facIfAllNeg [3, 5, 6],
    .pathSideEq1 1 0,
    .pathSideEq1 1 1,
    .pathSideEq1 1 2,
    .pathSideEq1 1 3,
    .pathSideEq1 2 0,
    .pathSideEq2 2 1,
    .pathSideEq2 2 2,
    .pathSideEq2 2 3,
    .pathSideEq1 3 1,
    .pathSideEq1 3 2,
    .pathSideEq1 3 3,
    .pathSideEq1 4 0,
    .pathSideEq1 4 1,
    .pathSideEq2 4 2,
    .pathSideEq1 5 0,
    .pathSideEq1 5 1,
    .pathSideEq1 5 2,
    .pathSideEq1 5 3,
    .pathSideEq2 6 1,
    .pathSideEq2 6 2,
    .pathSideEq2 6 3,
    .orientFirst,
    .reachStart,
    .reachStep 0 [0, 1, 2] 0 3,
    .reachStep 1 [1, 2, 3] 2 7,
    .reachStep 2 [1, 3, 7] 1 6,
    .reachStay 3 [3, 6, 7],
    .reachStay 4 [3, 6, 7],
    .notReachEnd,
    .ridgeSideEq2 [0, 3, 6] 2,
    .ridgeSideEq1 [1, 3, 6] 3,
    .ridgeSideEq2 [2, 3, 6] 1,
    .ridgeSideEq1 [3, 4, 6] 2,
    .ridgeSecondFacet [3, 5, 6] 5
  ]

private def threeDimEightVertexGammaSteps : List (Clause × List ℕ) :=
  [
    ([⟨90, false⟩], [30, 9]),
    ([⟨138, false⟩], [43, 10]),
    ([⟨87, false⟩], [43, 13]),
    ([⟨180, true⟩], [43, 14]),
    ([⟨234, false⟩], [44, 11]),
    ([⟨171, false⟩], [45, 17]),
    ([⟨276, true⟩], [46, 15]),
    ([⟨426, false⟩], [47, 12]),
    ([⟨267, false⟩], [48, 18]),
    ([⟨135, true⟩], [48, 21]),
    ([⟨315, true⟩], [48, 22]),
    ([⟨468, true⟩], [49, 16]),
    ([⟨43, true⟩], [30, 43, 44, 47, 50, 6]),
    ([⟨459, false⟩], [51, 19]),
    ([⟨129, true⟩], [52, 20]),
    ([⟨318, true⟩], [53, 23]),
    ([⟨324, true⟩], [58, 24]),
    ([⟨360, false⟩], [59, 25]),
    ([⟨696, false⟩], [60, 26]),
    ([⟨648, false⟩], [61, 29]),
    ([⟨313, true⟩], [53, 58, 59, 60, 61, 8]),
    ([⟨552, false⟩], [48, 51, 56, 60, 62, 2]),
    ([⟨612, true⟩], [62, 28]),
    ([⟨516, true⟩], [54, 61, 62, 64, 65, 5]),
    ([⟨606, true⟩], [65, 27]),
    ([⟨510, true⟩], [50, 61, 65, 66, 67, 4]),
    ([⟨462, true⟩], [50, 54, 64, 66, 68, 3]),
    ([⟨417, true⟩], [30, 44, 50, 57, 68, 1]),
    ([⟨601, true⟩], [47, 49, 51, 53, 58, 60, 63, 67, 40, 41, 38, 39, 42]),
    ([⟨415, true⟩], [50, 67, 68, 69, 70, 7]),
    ([⟨812, true⟩], [31, 55, 32]),
    ([⟨1952, true⟩], [72, 73, 33]),
    ([⟨2906, true⟩], [71, 74, 34]),
    ([⟨3674, true⟩], [75, 35]),
    ([⟨4442, true⟩], [76, 36]),
    ([], [37, 77])
  ]

private lemma threeDimEightVertexGamma_valid : verifyPathRefutation 2 8 6 threeDimEightVertexGammaPath threeDimEightVertexGammaRules threeDimEightVertexGammaSteps = true := by
  decide +kernel

private def threeDimEightVertexDeltaPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [0, 3, 4], [0, 3, 5], [3, 5, 6], [4, 5, 6]]

private def threeDimEightVertexDeltaRules : List ClauseRule :=
  [
    .gp [0, 2] 1 3 4 5 true false false false,
    .gp [0, 2] 1 3 4 6 true false false false,
    .gp [0, 6] 2 3 4 5 false true true true,
    .gp [1, 3] 0 2 4 6 true false false true,
    .gp [1, 3] 0 2 5 6 false false true false,
    .gp [2, 5] 0 3 4 6 false false false false,
    .gp [3, 6] 0 1 2 4 false true false true,
    .pathSideEq2 0 0,
    .pathSideEq2 0 1,
    .pathSideEq2 0 2,
    .pathSideEq1 1 0,
    .pathSideEq1 1 1,
    .pathSideEq1 1 2,
    .pathSideEq1 2 0,
    .pathSideEq2 2 1,
    .pathSideEq2 2 2,
    .pathSideEq2 3 0,
    .pathSideEq1 3 1,
    .pathSideEq1 3 2,
    .pathSideEq1 4 0,
    .pathSideEq1 4 1,
    .pathSideEq2 4 2,
    .pathSideEq1 5 0,
    .pathSideEq1 5 1,
    .pathSideEq1 5 2,
    .pathSideEq1 6 0,
    .pathSideEq1 6 1,
    .pathSideEq1 6 2,
    .orientFirst
  ]

private def threeDimEightVertexDeltaSteps : List (Clause × List ℕ) :=
  [
    ([⟨69, true⟩], [29, 8]),
    ([⟨90, false⟩], [29, 11]),
    ([⟨117, true⟩], [30, 9]),
    ([⟨138, false⟩], [31, 12]),
    ([⟨87, false⟩], [31, 14]),
    ([⟨180, true⟩], [31, 15]),
    ([⟨213, true⟩], [32, 10]),
    ([⟨234, false⟩], [33, 13]),
    ([⟨81, false⟩], [34, 17]),
    ([⟨171, false⟩], [34, 18]),
    ([⟨276, true⟩], [35, 16]),
    ([⟨267, false⟩], [39, 19]),
    ([⟨135, true⟩], [39, 21]),
    ([⟨315, true⟩], [39, 22]),
    ([⟨129, true⟩], [42, 20]),
    ([⟨159, true⟩], [29, 30, 32, 34, 42, 1]),
    ([⟨318, true⟩], [43, 23]),
    ([⟨324, true⟩], [46, 24]),
    ([⟨360, false⟩], [47, 25]),
    ([⟨225, true⟩], [29, 33, 37, 44, 46, 5]),
    ([⟨270, true⟩], [29, 31, 37, 38, 49, 4]),
    ([⟨231, true⟩], [37, 40, 41, 49, 50, 7]),
    ([⟨348, false⟩], [48, 28]),
    ([⟨255, true⟩], [29, 30, 34, 36, 51, 2]),
    ([⟨303, true⟩], [35, 42, 45, 47, 52, 6]),
    ([⟨342, false⟩], [52, 27]),
    ([⟨339, true⟩], [41, 43, 51, 53, 54, 3]),
    ([], [55, 56, 26])
  ]

private lemma threeDimEightVertexDelta_valid : verifyPathRefutation 2 8 6 threeDimEightVertexDeltaPath threeDimEightVertexDeltaRules threeDimEightVertexDeltaSteps = true := by
  decide +kernel

private def threeDimEightVertexEpsilonPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [0, 3, 4], [0, 3, 5], [3, 5, 6], [5, 6, 7]]

private def threeDimEightVertexEpsilonRules : List ClauseRule :=
  [
    .gp [0, 2] 1 3 4 5 true false false false,
    .gp [0, 2] 1 3 4 6 true false false false,
    .gp [0, 2] 1 3 4 7 true false false false,
    .gp [1, 3] 0 2 4 6 true false false true,
    .gp [1, 3] 0 2 5 6 false false true false,
    .gp [2, 3] 0 1 6 7 true true true false,
    .gp [3, 6] 0 1 2 4 false true false true,
    .gp [3, 6] 1 2 5 7 false false false true,
    .facIfAllPos [0, 2, 4],
    .facIfAllNeg [0, 3, 4],
    .facIfAllPos [0, 3, 5],
    .facIfAllNeg [1, 2, 3],
    .facIfAllNeg [1, 3, 6],
    .facIfAllNeg [3, 5, 6],
    .facIfAllPos [5, 6, 7],
    .pathSideEq2 0 0,
    .pathSideEq2 0 1,
    .pathSideEq2 0 2,
    .pathSideEq2 0 3,
    .pathSideEq1 1 0,
    .pathSideEq1 1 1,
    .pathSideEq1 1 2,
    .pathSideEq1 1 3,
    .pathSideEq1 2 0,
    .pathSideEq2 2 1,
    .pathSideEq2 2 2,
    .pathSideEq2 3 0,
    .pathSideEq1 3 1,
    .pathSideEq1 3 2,
    .pathSideEq1 3 3,
    .pathSideEq1 4 0,
    .pathSideEq1 4 1,
    .pathSideEq2 4 2,
    .pathSideEq2 4 3,
    .pathSideEq1 5 0,
    .pathSideEq1 5 1,
    .pathSideEq1 5 2,
    .pathSideEq1 5 3,
    .pathSideEq1 6 0,
    .pathSideEq1 6 1,
    .pathSideEq1 6 2,
    .pathSideEq2 6 3,
    .orientFirst,
    .reachStart,
    .reachStep 0 [0, 1, 2] 0 3,
    .reachStep 0 [0, 1, 2] 1 4,
    .reachStep 1 [0, 2, 4] 2 3,
    .reachStay 1 [1, 2, 3],
    .reachStep 2 [0, 3, 4] 4 5,
    .reachStep 2 [1, 2, 3] 2 6
  ] ++
  [
    .reachStep 3 [0, 3, 5] 0 6,
    .reachStep 3 [1, 3, 6] 1 5,
    .reachStep 4 [3, 5, 6] 3 7,
    .notReachEnd
  ]

private def threeDimEightVertexEpsilonSteps : List (Clause × List ℕ) :=
  [
    ([⟨69, true⟩], [43, 16]),
    ([⟨90, false⟩], [43, 20]),
    ([⟨117, true⟩], [55, 17]),
    ([⟨138, false⟩], [56, 21]),
    ([⟨87, false⟩], [56, 24]),
    ([⟨180, true⟩], [56, 25]),
    ([⟨213, true⟩], [57, 18]),
    ([⟨234, false⟩], [58, 22]),
    ([⟨81, false⟩], [59, 27]),
    ([⟨171, false⟩], [59, 28]),
    ([⟨276, true⟩], [60, 26]),
    ([⟨405, true⟩], [61, 19]),
    ([⟨426, false⟩], [62, 23]),
    ([⟨267, false⟩], [64, 29]),
    ([⟨135, true⟩], [64, 32]),
    ([⟨315, true⟩], [64, 33]),
    ([⟨43, true⟩], [43, 56, 58, 62, 67, 12]),
    ([⟨459, false⟩], [68, 30]),
    ([⟨129, true⟩], [69, 31]),
    ([⟨159, true⟩], [43, 55, 57, 59, 69, 1]),
    ([⟨507, true⟩], [70, 34]),
    ([⟨318, true⟩], [70, 35]),
    ([⟨76, true⟩], [59, 63, 64, 68, 72, 10]),
    ([⟨324, true⟩], [76, 36]),
    ([⟨360, false⟩], [78, 37]),
    ([⟨124, true⟩], [64, 69, 70, 73, 75, 11]),
    ([⟨225, true⟩], [43, 58, 62, 73, 76, 5]),
    ([⟨270, true⟩], [43, 56, 62, 63, 81, 4]),
    ([⟨231, true⟩], [62, 65, 68, 81, 82, 7]),
    ([⟨696, false⟩], [79, 38]),
    ([⟨255, true⟩], [43, 55, 59, 61, 83, 2]),
    ([⟨684, false⟩], [84, 41]),
    ([⟨720, false⟩], [84, 42]),
    ([⟨313, true⟩], [70, 76, 78, 79, 84, 14]),
    ([⟨678, false⟩], [86, 40]),
    ([⟨675, false⟩], [89, 39]),
    ([⟨673, true⟩], [84, 86, 87, 89, 90, 15]),
    ([⟨812, true⟩], [44, 71, 45]),
    ([⟨1580, true⟩], [92, 48]),
    ([⟨223, false⟩, ⟨2528, true⟩], [93, 50]),
    ([⟨3386, false⟩], [54, 91, 53]),
    ([⟨2429, false⟩], [88, 95, 51]),
    ([⟨2528, false⟩], [88, 95, 52]),
    ([⟨1613, false⟩], [80, 96, 49]),
    ([⟨223, false⟩], [97, 94]),
    ([⟨833, false⟩], [77, 98, 47]),
    ([⟨606, true⟩], [62, 76, 81, 82, 99, 13]),
    ([⟨64, false⟩], [44, 100, 46]),
    ([⟨612, true⟩], [62, 76, 78, 84, 101, 8]),
    ([⟨447, false⟩], [55, 59, 74, 85, 102, 9])
  ] ++
  [
    ([⟨423, true⟩], [43, 62, 67, 83, 103, 6]),
    ([], [43, 55, 59, 66, 104, 105, 3])
  ]

private lemma threeDimEightVertexEpsilon_valid : verifyPathRefutation 2 8 6 threeDimEightVertexEpsilonPath threeDimEightVertexEpsilonRules threeDimEightVertexEpsilonSteps = true := by
  decide +kernel

private def threeDimEightVertexZetaPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [0, 3, 4], [0, 4, 5], [0, 5, 6], [3, 5, 6]]

private def threeDimEightVertexZetaRules : List ClauseRule :=
  [
    .gp [0, 2] 1 3 4 5 true false false false,
    .gp [3, 5] 0 2 4 6 true false true false,
    .pathSideEq2 0 0,
    .pathSideEq2 0 1,
    .pathSideEq1 1 0,
    .pathSideEq1 2 0,
    .pathSideEq2 2 1,
    .pathSideEq1 3 1,
    .pathSideEq2 4 1,
    .pathSideEq1 4 2,
    .pathSideEq2 5 2,
    .pathSideEq2 6 0,
    .pathSideEq2 6 1,
    .pathSideEq2 6 2,
    .orientFirst
  ]

private def threeDimEightVertexZetaSteps : List (Clause × List ℕ) :=
  [
    ([⟨69, true⟩], [15, 3]),
    ([⟨90, false⟩], [15, 5]),
    ([⟨117, true⟩], [16, 4]),
    ([⟨87, false⟩], [17, 6]),
    ([⟨180, true⟩], [17, 7]),
    ([⟨171, false⟩], [19, 8]),
    ([⟨159, false⟩], [21, 9]),
    ([⟨339, false⟩], [21, 10]),
    ([⟨135, false⟩], [15, 16, 18, 19, 22, 1]),
    ([⟨315, false⟩], [23, 11]),
    ([⟨318, false⟩], [25, 12]),
    ([⟨324, false⟩], [26, 13]),
    ([⟨360, false⟩], [20, 21, 24, 25, 27, 2]),
    ([], [27, 28, 14])
  ]

private lemma threeDimEightVertexZeta_valid : verifyPathRefutation 2 8 6 threeDimEightVertexZetaPath threeDimEightVertexZetaRules threeDimEightVertexZetaSteps = true := by
  decide +kernel

private def threeDimEightVertexEtaPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [0, 3, 4], [0, 4, 5], [0, 5, 6], [5, 6, 7]]

private def threeDimEightVertexEtaRules : List ClauseRule :=
  [
    .gp [0, 2] 1 3 4 5 true false false false,
    .gp [0, 2] 1 3 5 6 true false false false,
    .gp [0, 2] 1 3 6 7 true false false false,
    .gp [0, 2] 3 4 5 6 true false false false,
    .facIfAllPos [0, 2, 6],
    .facIfAllNeg [0, 3, 4],
    .facIfAllNeg [0, 4, 5],
    .facIfAllNeg [0, 5, 6],
    .facIfAllPos [5, 6, 7],
    .pathSideEq2 0 0,
    .pathSideEq2 0 1,
    .pathSideEq2 0 2,
    .pathSideEq2 0 3,
    .pathSideEq1 1 0,
    .pathSideEq1 2 0,
    .pathSideEq2 3 0,
    .pathSideEq1 3 1,
    .pathSideEq1 3 2,
    .pathSideEq1 3 3,
    .pathSideEq2 4 0,
    .pathSideEq2 4 1,
    .pathSideEq1 4 2,
    .pathSideEq1 4 3,
    .pathSideEq2 5 0,
    .pathSideEq2 5 1,
    .pathSideEq2 5 2,
    .pathSideEq1 5 3,
    .pathSideEq2 6 0,
    .pathSideEq2 6 1,
    .pathSideEq2 6 2,
    .pathSideEq2 6 3,
    .orientFirst,
    .reachStart,
    .reachStay 0 [0, 1, 2],
    .reachStep 0 [0, 1, 2] 1 3,
    .reachStep 0 [0, 1, 2] 2 3,
    .reachStay 1 [0, 1, 2],
    .reachStep 1 [0, 1, 3] 1 4,
    .reachStep 1 [0, 2, 3] 2 4,
    .reachStep 2 [0, 1, 2] 1 6,
    .reachStep 2 [0, 3, 4] 3 5,
    .reachStep 3 [0, 2, 6] 2 5,
    .reachStep 3 [0, 4, 5] 4 6,
    .reachStep 4 [0, 5, 6] 0 7,
    .notReachEnd,
    .ridgeSideEq2 [0, 3, 5] 2,
    .ridgeSideEq1 [0, 3, 6] 1,
    .ridgeSideEq1 [0, 3, 7] 1,
    .ridgeSecondFacet [0, 3, 4] 4
  ]

private def threeDimEightVertexEtaSteps : List (Clause × List ℕ) :=
  [
    ([⟨69, true⟩], [32, 10]),
    ([⟨90, false⟩], [32, 14]),
    ([⟨117, true⟩], [50, 11]),
    ([⟨87, false⟩], [51, 15]),
    ([⟨213, true⟩], [52, 12]),
    ([⟨81, false⟩], [53, 16]),
    ([⟨171, false⟩], [53, 17]),
    ([⟨405, true⟩], [54, 13]),
    ([⟨267, false⟩], [56, 18]),
    ([⟨159, false⟩], [56, 21]),
    ([⟨339, false⟩], [56, 22]),
    ([⟨459, false⟩], [58, 19]),
    ([⟨135, false⟩], [32, 50, 52, 53, 59, 1]),
    ([⟨153, false⟩], [59, 20]),
    ([⟨531, false⟩], [60, 23]),
    ([⟨315, false⟩], [60, 26]),
    ([⟨675, false⟩], [60, 27]),
    ([⟨76, true⟩], [53, 55, 56, 58, 61, 6]),
    ([⟨148, true⟩], [56, 59, 60, 63, 64, 7]),
    ([⟨303, false⟩], [65, 25]),
    ([⟨678, false⟩], [66, 28]),
    ([⟨231, false⟩], [32, 52, 54, 62, 69, 2]),
    ([⟨255, false⟩], [53, 59, 62, 69, 71, 4]),
    ([⟨297, false⟩], [69, 24]),
    ([⟨684, false⟩], [70, 29]),
    ([⟨292, true⟩], [60, 65, 66, 69, 73, 8]),
    ([⟨696, false⟩], [74, 30]),
    ([⟨720, false⟩], [76, 31]),
    ([⟨673, true⟩], [66, 70, 74, 76, 77, 9]),
    ([⟨791, true⟩], [33, 34]),
    ([⟨40, false⟩, ⟨809, true⟩], [33, 35]),
    ([⟨1559, true⟩], [79, 37]),
    ([⟨208, false⟩, ⟨2513, true⟩], [81, 40]),
    ([⟨3365, false⟩], [45, 78, 44]),
    ([⟨2513, false⟩], [75, 83, 42]),
    ([⟨2453, false⟩], [75, 83, 43]),
    ([⟨208, false⟩], [84, 82]),
    ([⟨1613, false⟩], [68, 85, 41]),
    ([⟨591, false⟩], [54, 69, 71, 72, 86, 5]),
    ([⟨803, false⟩], [67, 87, 38]),
    ([⟨809, false⟩], [67, 87, 39]),
    ([⟨423, false⟩], [32, 54, 57, 71, 88, 3]),
    ([⟨34, false⟩], [33, 89, 36]),
    ([⟨40, false⟩], [90, 80]),
    ([], [56, 58, 61, 65, 67, 71, 91, 92, 93, 46, 47, 48, 49])
  ]

private lemma threeDimEightVertexEta_valid : verifyPathRefutation 2 8 6 threeDimEightVertexEtaPath threeDimEightVertexEtaRules threeDimEightVertexEtaSteps = true := by
  decide +kernel

private def threeDimEightVertexThetaPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [0, 3, 4], [0, 4, 5], [4, 5, 6], [4, 6, 7]]

private def threeDimEightVertexThetaRules : List ClauseRule :=
  [
    .gp [0, 3] 1 2 4 6 false true true false,
    .gp [0, 3] 1 2 6 7 false true true false,
    .gp [0, 3] 1 4 6 7 true true true false,
    .gp [1, 3] 0 2 4 5 true false false true,
    .gp [1, 5] 0 2 3 4 false false false true,
    .gp [2, 4] 0 1 3 5 false true true false,
    .gp [2, 4] 0 3 5 6 false true false true,
    .gp [2, 4] 0 3 5 7 false true false true,
    .gp [2, 4] 1 3 5 6 false true false true,
    .gp [2, 4] 1 3 5 7 false true false true,
    .gp [2, 6] 0 1 3 4 true true false true,
    .gp [2, 7] 0 1 3 4 true true false true,
    .gp [3, 4] 0 5 6 7 true false false false,
    .gp [4, 7] 0 3 5 6 false false true false,
    .gp [4, 7] 2 3 5 6 true true false true,
    .facIfAllNeg [0, 1, 3],
    .facIfAllNeg [0, 3, 4],
    .facIfAllNeg [0, 4, 5],
    .facIfAllPos [4, 5, 6],
    .facIfAllPos [4, 6, 7],
    .pathSideEq2 0 0,
    .pathSideEq2 0 1,
    .pathSideEq2 0 2,
    .pathSideEq2 0 3,
    .pathSideEq1 1 0,
    .pathSideEq1 1 1,
    .pathSideEq1 1 2,
    .pathSideEq1 1 3,
    .pathSideEq1 2 0,
    .pathSideEq2 2 1,
    .pathSideEq2 2 2,
    .pathSideEq2 2 3,
    .pathSideEq2 3 0,
    .pathSideEq1 3 1,
    .pathSideEq1 3 2,
    .pathSideEq1 3 3,
    .pathSideEq2 4 0,
    .pathSideEq2 4 1,
    .pathSideEq1 4 2,
    .pathSideEq1 4 3,
    .pathSideEq2 5 0,
    .pathSideEq2 5 1,
    .pathSideEq2 5 2,
    .pathSideEq2 5 3,
    .pathSideEq1 6 1,
    .pathSideEq1 6 2,
    .pathSideEq1 6 3,
    .orientFirst,
    .reachStart,
    .reachStep 0 [0, 1, 2] 2 3
  ] ++
  [
    .reachStep 1 [0, 1, 3] 1 4,
    .reachStep 2 [0, 3, 4] 3 5,
    .reachStep 3 [0, 4, 5] 0 6,
    .reachStep 4 [4, 5, 6] 5 7,
    .reachStay 4 [4, 6, 7],
    .notReachEnd
  ]

private def threeDimEightVertexThetaSteps : List (Clause × List ℕ) :=
  [
    ([⟨69, true⟩], [48, 21]),
    ([⟨90, false⟩], [48, 25]),
    ([⟨117, true⟩], [57, 22]),
    ([⟨138, false⟩], [58, 26]),
    ([⟨87, false⟩], [58, 29]),
    ([⟨180, true⟩], [58, 30]),
    ([⟨213, true⟩], [59, 23]),
    ([⟨234, false⟩], [60, 27]),
    ([⟨81, false⟩], [61, 33]),
    ([⟨171, false⟩], [61, 34]),
    ([⟨276, true⟩], [62, 31]),
    ([⟨405, true⟩], [63, 24]),
    ([⟨426, false⟩], [64, 28]),
    ([⟨267, false⟩], [66, 35]),
    ([⟨159, false⟩], [66, 38]),
    ([⟨339, false⟩], [66, 39]),
    ([⟨468, true⟩], [67, 32]),
    ([⟨459, false⟩], [70, 36]),
    ([⟨153, false⟩], [71, 37]),
    ([⟨162, false⟩], [57, 58, 61, 62, 71, 6]),
    ([⟨531, false⟩], [72, 40]),
    ([⟨342, false⟩], [72, 41]),
    ([⟨76, true⟩], [61, 65, 66, 70, 74, 17]),
    ([⟨129, false⟩], [48, 58, 59, 60, 65, 75, 76, 5, 4]),
    ([⟨148, true⟩], [66, 71, 72, 75, 77, 18]),
    ([⟨348, false⟩], [78, 42]),
    ([⟨255, false⟩], [61, 62, 67, 71, 82, 7]),
    ([⟨258, false⟩], [58, 62, 67, 76, 82, 9]),
    ([⟨360, false⟩], [82, 43]),
    ([⟨231, false⟩], [63, 64, 67, 83, 84, 11]),
    ([⟨720, true⟩], [85, 44]),
    ([⟨225, false⟩], [48, 61, 65, 70, 86, 1]),
    ([⟨648, false⟩], [87, 47]),
    ([⟨337, true⟩], [72, 78, 82, 85, 87, 19]),
    ([⟨552, false⟩], [66, 70, 74, 85, 89, 13]),
    ([⟨636, false⟩], [89, 46]),
    ([⟨627, false⟩], [74, 77, 87, 89, 91, 14]),
    ([⟨540, false⟩], [73, 87, 89, 91, 92, 15]),
    ([⟨447, false⟩], [61, 62, 71, 73, 94, 8]),
    ([⟨450, false⟩], [58, 62, 73, 76, 94, 10]),
    ([⟨630, false⟩], [92, 45]),
    ([⟨423, false⟩], [68, 69, 73, 95, 96, 12]),
    ([⟨625, true⟩], [87, 89, 92, 93, 97, 20]),
    ([⟨417, false⟩], [48, 65, 70, 74, 86, 88, 98, 2, 3]),
    ([⟨34, true⟩], [48, 65, 80, 88, 100, 16]),
    ([⟨803, true⟩], [49, 101, 50]),
    ([⟨1613, true⟩], [79, 102, 51]),
    ([⟨2453, true⟩], [81, 103, 52]),
    ([⟨3410, true⟩], [90, 104, 53]),
    ([⟨3698, true⟩], [56, 99, 105, 54])
  ] ++
  [
    ([⟨4466, true⟩], [106, 55]),
    ([], [56, 107])
  ]

private lemma threeDimEightVertexTheta_valid : verifyPathRefutation 2 8 6 threeDimEightVertexThetaPath threeDimEightVertexThetaRules threeDimEightVertexThetaSteps = true := by
  decide +kernel

private def threeDimEightVertexIotaPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [0, 3, 4], [0, 4, 5], [4, 5, 6], [5, 6, 7]]

private def threeDimEightVertexIotaRules : List ClauseRule :=
  [
    .gp [0, 3] 1 2 4 6 false true true false,
    .gp [0, 3] 1 2 4 7 false true true false,
    .gp [1, 3] 0 2 4 5 true false false true,
    .gp [1, 5] 0 2 3 4 false false false true,
    .gp [2, 4] 0 1 3 5 false true true false,
    .gp [2, 4] 0 3 5 6 false true false true,
    .gp [2, 4] 0 3 6 7 false true false true,
    .gp [2, 4] 1 3 5 6 false true false true,
    .gp [2, 4] 1 3 6 7 false true false true,
    .gp [2, 6] 0 1 3 4 true true false true,
    .gp [2, 7] 0 1 3 4 true true false true,
    .facIfAllNeg [0, 1, 3],
    .facIfAllNeg [0, 3, 4],
    .facIfAllNeg [0, 4, 5],
    .facIfAllNeg [1, 2, 3],
    .facIfAllPos [2, 3, 4],
    .facIfAllPos [2, 4, 6],
    .facIfAllPos [4, 5, 6],
    .facIfAllNeg [5, 6, 7],
    .pathSideEq2 0 0,
    .pathSideEq2 0 1,
    .pathSideEq2 0 2,
    .pathSideEq2 0 3,
    .pathSideEq1 1 0,
    .pathSideEq1 1 1,
    .pathSideEq1 1 2,
    .pathSideEq1 1 3,
    .pathSideEq1 2 0,
    .pathSideEq2 2 1,
    .pathSideEq2 2 2,
    .pathSideEq2 2 3,
    .pathSideEq2 3 0,
    .pathSideEq1 3 1,
    .pathSideEq1 3 2,
    .pathSideEq1 3 3,
    .pathSideEq2 4 0,
    .pathSideEq2 4 1,
    .pathSideEq1 4 2,
    .pathSideEq1 4 3,
    .pathSideEq2 5 0,
    .pathSideEq2 5 1,
    .pathSideEq2 5 2,
    .pathSideEq2 5 3,
    .pathSideEq2 6 0,
    .pathSideEq2 6 1,
    .pathSideEq2 6 2,
    .pathSideEq2 6 3,
    .orientFirst,
    .reachStart,
    .reachStep 0 [0, 1, 2] 0 3
  ] ++
  [
    .reachStep 0 [0, 1, 2] 2 3,
    .reachStep 1 [0, 1, 3] 1 4,
    .reachStep 1 [1, 2, 3] 1 4,
    .reachStep 2 [0, 3, 4] 3 5,
    .reachStep 2 [2, 3, 4] 3 6,
    .reachStep 3 [0, 4, 5] 0 6,
    .reachStep 3 [2, 4, 6] 2 5,
    .reachStep 4 [4, 5, 6] 4 7,
    .notReachEnd
  ]

private def threeDimEightVertexIotaSteps : List (Clause × List ℕ) :=
  [
    ([⟨69, true⟩], [48, 20]),
    ([⟨90, false⟩], [48, 24]),
    ([⟨117, true⟩], [60, 21]),
    ([⟨138, false⟩], [61, 25]),
    ([⟨87, false⟩], [61, 28]),
    ([⟨180, true⟩], [61, 29]),
    ([⟨213, true⟩], [62, 22]),
    ([⟨234, false⟩], [63, 26]),
    ([⟨81, false⟩], [64, 32]),
    ([⟨171, false⟩], [64, 33]),
    ([⟨276, true⟩], [65, 30]),
    ([⟨405, true⟩], [66, 23]),
    ([⟨426, false⟩], [67, 27]),
    ([⟨267, false⟩], [69, 34]),
    ([⟨159, false⟩], [69, 37]),
    ([⟨339, false⟩], [69, 38]),
    ([⟨468, true⟩], [70, 31]),
    ([⟨43, true⟩], [48, 61, 63, 67, 72, 15]),
    ([⟨459, false⟩], [73, 35]),
    ([⟨153, false⟩], [74, 36]),
    ([⟨162, false⟩], [60, 61, 64, 65, 74, 5]),
    ([⟨531, false⟩], [75, 39]),
    ([⟨342, false⟩], [75, 40]),
    ([⟨85, true⟩], [61, 64, 65, 70, 76, 16]),
    ([⟨76, true⟩], [64, 68, 69, 73, 78, 13]),
    ([⟨129, false⟩], [48, 61, 62, 63, 68, 79, 80, 4, 3]),
    ([⟨148, true⟩], [69, 74, 75, 79, 81, 14]),
    ([⟨348, false⟩], [82, 41]),
    ([⟨255, false⟩], [64, 65, 70, 74, 87, 6]),
    ([⟨258, false⟩], [61, 65, 70, 80, 87, 8]),
    ([⟨360, false⟩], [87, 42]),
    ([⟨231, false⟩], [66, 67, 70, 88, 89, 10]),
    ([⟨720, true⟩], [90, 43]),
    ([⟨225, false⟩], [48, 64, 68, 73, 91, 1]),
    ([⟨696, true⟩], [92, 47]),
    ([⟨337, true⟩], [75, 82, 87, 90, 92, 18]),
    ([⟨684, true⟩], [94, 46]),
    ([⟨678, true⟩], [96, 45]),
    ([⟨675, true⟩], [97, 44]),
    ([⟨673, true⟩], [92, 94, 96, 97, 98, 19]),
    ([⟨812, true⟩], [49, 77, 50]),
    ([⟨1622, true⟩], [83, 100, 53]),
    ([⟨253, false⟩, ⟨2558, true⟩], [101, 55]),
    ([⟨3410, false⟩], [59, 99, 58]),
    ([⟨2453, false⟩], [95, 103, 56]),
    ([⟨2558, false⟩], [95, 103, 57]),
    ([⟨1613, false⟩], [86, 104, 54]),
    ([⟨253, false⟩], [105, 102]),
    ([⟨803, false⟩], [84, 106, 52]),
    ([⟨636, false⟩], [70, 87, 88, 89, 107, 17])
  ] ++
  [
    ([⟨34, false⟩], [49, 108, 51]),
    ([⟨447, false⟩], [64, 70, 76, 88, 109, 7]),
    ([⟨450, false⟩], [61, 70, 76, 89, 109, 9]),
    ([⟨417, true⟩], [48, 68, 85, 93, 110, 12]),
    ([⟨423, false⟩], [71, 72, 76, 111, 112, 11]),
    ([], [48, 64, 68, 78, 113, 114, 2])
  ]

private lemma threeDimEightVertexIota_valid : verifyPathRefutation 2 8 6 threeDimEightVertexIotaPath threeDimEightVertexIotaRules threeDimEightVertexIotaSteps = true := by
  decide +kernel

private def threeDimEightVertexKappaPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [2, 4, 5], [0, 4, 5], [0, 3, 5], [3, 5, 6]]

private def threeDimEightVertexKappaRules : List ClauseRule :=
  [
    .gp [0, 2] 1 3 4 5 true false false false,
    .pathSideEq2 0 0,
    .pathSideEq2 0 1,
    .pathSideEq1 1 0,
    .pathSideEq1 2 0,
    .pathSideEq2 2 1,
    .pathSideEq1 3 0,
    .pathSideEq1 3 1,
    .pathSideEq1 4 1,
    .pathSideEq1 5 1,
    .orientFirst
  ]

private def threeDimEightVertexKappaSteps : List (Clause × List ℕ) :=
  [
    ([⟨69, true⟩], [11, 2]),
    ([⟨90, false⟩], [11, 4]),
    ([⟨117, true⟩], [12, 3]),
    ([⟨87, false⟩], [13, 5]),
    ([⟨180, true⟩], [13, 6]),
    ([⟨162, false⟩], [16, 8]),
    ([⟨159, false⟩], [17, 7]),
    ([⟨135, false⟩], [11, 12, 14, 15, 18, 1]),
    ([⟨171, false⟩], [18, 9]),
    ([], [19, 20, 10])
  ]

private lemma threeDimEightVertexKappa_valid : verifyPathRefutation 2 8 6 threeDimEightVertexKappaPath threeDimEightVertexKappaRules threeDimEightVertexKappaSteps = true := by
  decide +kernel

private def threeDimEightVertexLambdaPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [2, 4, 5], [0, 4, 5], [0, 4, 6], [4, 6, 7]]

private def threeDimEightVertexLambdaRules : List ClauseRule :=
  [
    .gp [0, 2] 1 3 4 5 true false false false,
    .gp [0, 2] 1 4 5 6 true false false false,
    .gp [0, 2] 1 4 5 7 true false false false,
    .gp [2, 4] 0 5 6 7 false false true false,
    .gp [3, 4] 0 2 5 6 true false false true,
    .gp [4, 6] 2 3 5 7 false true false true,
    .facIfAllPos [0, 2, 5],
    .facIfAllNeg [0, 4, 5],
    .facIfAllNeg [4, 6, 7],
    .pathSideEq2 0 0,
    .pathSideEq2 0 1,
    .pathSideEq2 0 2,
    .pathSideEq2 0 3,
    .pathSideEq1 1 0,
    .pathSideEq1 2 0,
    .pathSideEq2 2 1,
    .pathSideEq2 2 2,
    .pathSideEq1 3 0,
    .pathSideEq1 3 1,
    .pathSideEq2 3 2,
    .pathSideEq2 3 3,
    .pathSideEq2 4 0,
    .pathSideEq1 4 1,
    .pathSideEq1 4 2,
    .pathSideEq1 4 3,
    .pathSideEq1 5 0,
    .pathSideEq1 5 1,
    .pathSideEq1 5 2,
    .pathSideEq2 5 3,
    .pathSideEq1 6 0,
    .pathSideEq1 6 1,
    .pathSideEq1 6 3,
    .pathSideEq2 6 3,
    .orientFirst,
    .reachStart,
    .reachStep 0 [0, 1, 2] 1 5,
    .reachStep 1 [0, 2, 5] 2 4,
    .reachStep 2 [0, 4, 5] 5 6,
    .reachStay 3 [0, 4, 6],
    .reachStep 4 [0, 4, 6] 0 7,
    .reachStay 4 [4, 6, 7],
    .notReachEnd,
    .ridgeSideEq1 [0, 1, 4] 2,
    .ridgeSideEq2 [0, 2, 4] 1,
    .ridgeSideEq1 [0, 3, 4] 2,
    .ridgeSideEq2 [0, 4, 7] 3,
    .ridgeSecondFacet [0, 4, 5] 5
  ]

private def threeDimEightVertexLambdaSteps : List (Clause × List ℕ) :=
  [
    ([⟨69, true⟩], [34, 10]),
    ([⟨90, false⟩], [34, 14]),
    ([⟨117, true⟩], [48, 11]),
    ([⟨87, false⟩], [49, 15]),
    ([⟨180, true⟩], [49, 16]),
    ([⟨213, true⟩], [50, 12]),
    ([⟨276, true⟩], [52, 17]),
    ([⟨162, false⟩], [52, 19]),
    ([⟨348, true⟩], [52, 20]),
    ([⟨405, true⟩], [53, 13]),
    ([⟨159, false⟩], [55, 18]),
    ([⟨135, false⟩], [34, 48, 50, 51, 58, 1]),
    ([⟨540, true⟩], [56, 21]),
    ([⟨153, false⟩], [58, 22]),
    ([⟨171, false⟩], [58, 23]),
    ([⟨339, false⟩], [62, 24]),
    ([⟨531, false⟩], [63, 25]),
    ([⟨267, true⟩], [63, 28]),
    ([⟨627, true⟩], [63, 29]),
    ([⟨148, true⟩], [58, 61, 62, 63, 64, 8]),
    ([⟨255, true⟩], [65, 27]),
    ([⟨360, true⟩], [51, 52, 54, 62, 65, 5]),
    ([⟨630, true⟩], [66, 30]),
    ([⟨249, true⟩], [68, 26]),
    ([⟨303, true⟩], [48, 50, 53, 58, 68, 2]),
    ([⟨636, true⟩], [70, 31]),
    ([⟨244, true⟩], [51, 58, 61, 62, 64, 65, 66, 67, 71, 44, 43, 45, 46, 47]),
    ([⟨447, true⟩], [56, 58, 60, 68, 73, 4]),
    ([⟨648, true⟩], [54, 56, 69, 73, 6, 33]),
    ([⟨720, false⟩], [76, 32]),
    ([⟨495, true⟩], [48, 50, 57, 58, 75, 3]),
    ([⟨625, true⟩], [66, 70, 73, 76, 77, 9]),
    ([⟨112, true⟩], [50, 58, 59, 72, 78, 7]),
    ([⟨881, true⟩], [35, 80, 36]),
    ([⟨1685, true⟩], [67, 81, 37]),
    ([⟨2549, true⟩], [74, 82, 38]),
    ([⟨3317, true⟩], [83, 39]),
    ([⟨3698, true⟩], [42, 79, 84, 40]),
    ([⟨4466, true⟩], [85, 41]),
    ([], [42, 86])
  ]

private lemma threeDimEightVertexLambda_valid : verifyPathRefutation 2 8 6 threeDimEightVertexLambdaPath threeDimEightVertexLambdaRules threeDimEightVertexLambdaSteps = true := by
  decide +kernel

private def threeDimEightVertexMuPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [2, 4, 5], [0, 4, 5], [0, 5, 6], [3, 5, 6]]

private def threeDimEightVertexMuRules : List ClauseRule :=
  [
    .gp [0, 2] 1 3 4 5 true false false false,
    .gp [2, 5] 0 3 4 6 false true true false,
    .pathSideEq2 0 0,
    .pathSideEq2 0 1,
    .pathSideEq1 1 0,
    .pathSideEq1 2 0,
    .pathSideEq2 2 1,
    .pathSideEq1 3 0,
    .pathSideEq1 3 1,
    .pathSideEq2 3 2,
    .pathSideEq1 4 1,
    .pathSideEq1 4 2,
    .pathSideEq2 5 1,
    .pathSideEq2 5 2,
    .pathSideEq2 6 0,
    .pathSideEq2 6 1,
    .orientFirst
  ]

private def threeDimEightVertexMuSteps : List (Clause × List ℕ) :=
  [
    ([⟨69, true⟩], [17, 3]),
    ([⟨90, false⟩], [17, 5]),
    ([⟨117, true⟩], [18, 4]),
    ([⟨87, false⟩], [19, 6]),
    ([⟨180, true⟩], [19, 7]),
    ([⟨162, false⟩], [22, 9]),
    ([⟨348, true⟩], [22, 10]),
    ([⟨159, false⟩], [23, 8]),
    ([⟨135, false⟩], [17, 18, 20, 21, 25, 1]),
    ([⟨171, false⟩], [25, 11]),
    ([⟨339, false⟩], [27, 12]),
    ([⟨315, false⟩], [28, 14]),
    ([⟨303, false⟩], [29, 13]),
    ([⟨318, false⟩], [29, 15]),
    ([⟨324, true⟩], [22, 24, 25, 26, 30, 2]),
    ([], [31, 32, 16])
  ]

private lemma threeDimEightVertexMu_valid : verifyPathRefutation 2 8 6 threeDimEightVertexMuPath threeDimEightVertexMuRules threeDimEightVertexMuSteps = true := by
  decide +kernel

private def threeDimEightVertexNuPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [2, 4, 5], [0, 4, 5], [0, 5, 6], [5, 6, 7]]

private def threeDimEightVertexNuRules : List ClauseRule :=
  [
    .gp [0, 2] 1 3 4 5 true false false false,
    .gp [2, 5] 0 1 4 7 false true true false,
    .gp [2, 5] 0 3 4 7 false true true false,
    .gp [2, 5] 0 4 6 7 false true false true,
    .facIfAllNeg [1, 2, 3],
    .facIfAllPos [2, 3, 4],
    .facIfAllPos [2, 4, 5],
    .facIfAllPos [2, 5, 7],
    .facIfAllPos [5, 6, 7],
    .pathSideEq2 0 0,
    .pathSideEq2 0 1,
    .pathSideEq1 1 0,
    .pathSideEq1 1 1,
    .pathSideEq1 1 2,
    .pathSideEq1 1 3,
    .pathSideEq1 2 0,
    .pathSideEq2 2 1,
    .pathSideEq2 2 2,
    .pathSideEq2 2 3,
    .pathSideEq1 3 0,
    .pathSideEq1 3 1,
    .pathSideEq2 3 2,
    .pathSideEq2 3 3,
    .pathSideEq1 4 1,
    .pathSideEq1 4 2,
    .pathSideEq2 5 1,
    .pathSideEq2 5 2,
    .pathSideEq1 5 3,
    .pathSideEq2 6 0,
    .pathSideEq2 6 1,
    .pathSideEq2 6 2,
    .pathSideEq2 6 3,
    .orientFirst,
    .reachStart,
    .reachStep 0 [0, 1, 2] 0 3,
    .reachStep 1 [1, 2, 3] 1 4,
    .reachStep 2 [2, 3, 4] 3 5,
    .reachStep 3 [2, 4, 5] 4 7,
    .reachStep 4 [2, 5, 7] 2 6,
    .notReachEnd
  ]

private def threeDimEightVertexNuSteps : List (Clause × List ℕ) :=
  [
    ([⟨69, true⟩], [33, 10]),
    ([⟨90, false⟩], [33, 12]),
    ([⟨117, true⟩], [41, 11]),
    ([⟨138, false⟩], [42, 13]),
    ([⟨87, false⟩], [42, 16]),
    ([⟨180, true⟩], [42, 17]),
    ([⟨234, false⟩], [44, 14]),
    ([⟨276, true⟩], [46, 18]),
    ([⟨162, false⟩], [46, 21]),
    ([⟨348, true⟩], [46, 22]),
    ([⟨426, false⟩], [47, 15]),
    ([⟨468, true⟩], [48, 19]),
    ([⟨159, false⟩], [49, 20]),
    ([⟨135, false⟩], [33, 41, 43, 45, 53, 1]),
    ([⟨540, true⟩], [50, 23]),
    ([⟨43, true⟩], [33, 42, 44, 47, 51, 5]),
    ([⟨85, true⟩], [42, 45, 46, 48, 52, 6]),
    ([⟨171, false⟩], [53, 24]),
    ([⟨157, true⟩], [46, 49, 50, 53, 55, 7]),
    ([⟨339, false⟩], [58, 25]),
    ([⟨315, false⟩], [60, 27]),
    ([⟨675, false⟩], [60, 28]),
    ([⟨303, false⟩], [61, 26]),
    ([⟨678, false⟩], [62, 29]),
    ([⟨684, false⟩], [64, 30]),
    ([⟨495, false⟩], [50, 53, 55, 63, 65, 4]),
    ([⟨498, false⟩], [43, 49, 53, 55, 66, 2]),
    ([⟨516, true⟩], [46, 53, 54, 55, 66, 3]),
    ([⟨696, false⟩], [65, 31]),
    ([⟨720, false⟩], [69, 32]),
    ([⟨493, true⟩], [55, 65, 66, 67, 68, 8]),
    ([⟨673, true⟩], [62, 64, 65, 69, 70, 9]),
    ([⟨812, true⟩], [34, 56, 35]),
    ([⟨1622, true⟩], [57, 73, 36]),
    ([⟨2462, true⟩], [59, 74, 37]),
    ([⟨3566, true⟩], [71, 75, 38]),
    ([⟨4514, true⟩], [72, 76, 39]),
    ([], [40, 77])
  ]

private lemma threeDimEightVertexNu_valid : verifyPathRefutation 2 8 6 threeDimEightVertexNuPath threeDimEightVertexNuRules threeDimEightVertexNuSteps = true := by
  decide +kernel

private def threeDimEightVertexXiPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [2, 4, 5], [1, 4, 5], [1, 4, 6], [4, 6, 7]]

private def threeDimEightVertexXiRules : List ClauseRule :=
  [
    .gp [0, 1] 2 3 4 5 true true true true,
    .gp [0, 1] 2 4 5 6 true true true true,
    .gp [1, 2] 0 4 5 7 false true true true,
    .gp [1, 4] 0 2 3 5 false false true true,
    .gp [1, 5] 0 2 4 7 false false false true,
    .gp [3, 4] 0 1 2 6 true true false false,
    .gp [3, 4] 0 1 5 6 false true true true,
    .gp [3, 4] 0 2 5 6 true false false true,
    .gp [4, 6] 2 3 5 7 false true false true,
    .gp [4, 7] 1 2 5 6 true false true false,
    .facIfAllNeg [0, 1, 5],
    .facIfAllNeg [1, 4, 5],
    .facIfAllNeg [4, 6, 7],
    .pathSideEq2 0 0,
    .pathSideEq2 0 1,
    .pathSideEq2 0 2,
    .pathSideEq2 0 3,
    .pathSideEq1 1 0,
    .pathSideEq1 2 0,
    .pathSideEq2 2 1,
    .pathSideEq2 2 2,
    .pathSideEq1 3 1,
    .pathSideEq2 3 2,
    .pathSideEq2 3 3,
    .pathSideEq2 4 0,
    .pathSideEq1 4 1,
    .pathSideEq1 4 2,
    .pathSideEq1 4 3,
    .pathSideEq1 5 0,
    .pathSideEq1 5 1,
    .pathSideEq1 5 2,
    .pathSideEq2 5 3,
    .pathSideEq2 6 0,
    .pathSideEq1 6 1,
    .pathSideEq1 6 3,
    .pathSideEq2 6 3,
    .orientFirst,
    .reachStart,
    .reachStep 0 [0, 1, 2] 2 5,
    .reachStep 1 [0, 1, 5] 0 4,
    .reachStep 2 [1, 4, 5] 5 6,
    .reachStay 3 [1, 4, 6],
    .reachStep 4 [1, 4, 6] 1 7,
    .reachStay 4 [4, 6, 7],
    .notReachEnd,
    .ridgeSideEq1 [0, 1, 4] 1,
    .ridgeSideEq1 [1, 2, 4] 0,
    .ridgeSideEq1 [1, 3, 4] 2,
    .ridgeSideEq2 [1, 4, 7] 3,
    .ridgeSecondFacet [1, 4, 5] 5
  ]

private def threeDimEightVertexXiSteps : List (Clause × List ℕ) :=
  [
    ([⟨69, true⟩], [37, 14]),
    ([⟨90, false⟩], [37, 18]),
    ([⟨117, true⟩], [51, 15]),
    ([⟨87, false⟩], [52, 19]),
    ([⟨180, true⟩], [52, 20]),
    ([⟨213, true⟩], [53, 16]),
    ([⟨276, true⟩], [55, 21]),
    ([⟨162, false⟩], [55, 22]),
    ([⟨348, true⟩], [55, 23]),
    ([⟨405, true⟩], [56, 17]),
    ([⟨153, true⟩], [58, 25]),
    ([⟨174, false⟩], [58, 26]),
    ([⟨540, true⟩], [59, 24]),
    ([⟨81, true⟩], [51, 52, 58, 61, 62, 4]),
    ([⟨129, true⟩], [37, 51, 53, 61, 64, 1]),
    ([⟨342, false⟩], [62, 27]),
    ([⟨534, false⟩], [66, 28]),
    ([⟨270, true⟩], [66, 31]),
    ([⟨630, true⟩], [66, 32]),
    ([⟨151, true⟩], [58, 61, 62, 66, 67, 12]),
    ([⟨258, true⟩], [68, 30]),
    ([⟨267, true⟩], [52, 54, 57, 64, 68, 6]),
    ([⟨360, true⟩], [54, 55, 57, 62, 64, 68, 72, 7, 8]),
    ([⟨249, false⟩], [71, 29]),
    ([⟨627, true⟩], [69, 33]),
    ([⟨636, true⟩], [69, 34]),
    ([⟨720, false⟩], [57, 59, 73, 76, 35, 9]),
    ([⟨297, false⟩], [51, 53, 56, 61, 74, 2]),
    ([⟨247, true⟩], [51, 52, 61, 62, 64, 67, 68, 69, 70, 47, 48, 46, 49, 50]),
    ([⟨450, true⟩], [63, 67, 69, 76, 77, 10]),
    ([⟨648, true⟩], [77, 36]),
    ([⟨498, true⟩], [51, 53, 58, 60, 80, 3]),
    ([⟨625, true⟩], [69, 75, 76, 77, 81, 13]),
    ([⟨489, false⟩], [53, 58, 61, 67, 82, 5]),
    ([⟨106, true⟩], [53, 61, 65, 78, 84, 11]),
    ([⟨875, true⟩], [38, 85, 39]),
    ([⟨1688, true⟩], [70, 86, 40]),
    ([⟨2552, true⟩], [79, 87, 41]),
    ([⟨3320, true⟩], [88, 42]),
    ([⟨3698, true⟩], [45, 83, 89, 43]),
    ([⟨4466, true⟩], [90, 44]),
    ([], [45, 91])
  ]

private lemma threeDimEightVertexXi_valid : verifyPathRefutation 2 8 6 threeDimEightVertexXiPath threeDimEightVertexXiRules threeDimEightVertexXiSteps = true := by
  decide +kernel

private def threeDimEightVertexOmicronPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [2, 4, 5], [1, 4, 5], [1, 5, 6], [5, 6, 7]]

private def threeDimEightVertexOmicronRules : List ClauseRule :=
  [
    .gp [0, 1] 2 3 4 5 true true true true,
    .gp [1, 3] 0 2 4 7 false false true false,
    .gp [1, 3] 0 4 5 7 false true true true,
    .gp [1, 3] 2 4 5 6 false true true true,
    .gp [1, 4] 0 2 3 5 false false true true,
    .gp [1, 5] 2 3 6 7 true false true true,
    .gp [5, 6] 1 2 4 7 false false false false,
    .gp [5, 7] 1 2 4 6 true true false true,
    .facIfAllNeg [1, 2, 3],
    .facIfAllNeg [1, 3, 4],
    .facIfAllNeg [1, 4, 5],
    .facIfAllPos [5, 6, 7],
    .pathSideEq2 0 0,
    .pathSideEq2 0 1,
    .pathSideEq1 1 0,
    .pathSideEq1 1 1,
    .pathSideEq1 1 2,
    .pathSideEq1 1 3,
    .pathSideEq2 2 1,
    .pathSideEq1 3 1,
    .pathSideEq2 3 2,
    .pathSideEq2 3 3,
    .pathSideEq2 4 0,
    .pathSideEq1 4 1,
    .pathSideEq1 4 2,
    .pathSideEq1 4 3,
    .pathSideEq2 5 0,
    .pathSideEq2 5 1,
    .pathSideEq2 5 2,
    .pathSideEq1 5 3,
    .pathSideEq1 6 0,
    .pathSideEq2 6 1,
    .pathSideEq1 6 3,
    .orientFirst,
    .reachStart,
    .reachStep 0 [0, 1, 2] 0 3,
    .reachStep 1 [1, 2, 3] 2 4,
    .reachStep 2 [1, 3, 4] 3 5,
    .reachStep 3 [1, 4, 5] 4 6,
    .reachStep 4 [1, 5, 6] 1 7,
    .notReachEnd,
    .ridgeSideEq1 [0, 1, 5] 2,
    .ridgeSideEq1 [1, 2, 5] 0,
    .ridgeSideEq1 [1, 3, 5] 1,
    .ridgeSideEq1 [1, 5, 7] 3,
    .ridgeSecondFacet [1, 4, 5] 4
  ]

private def threeDimEightVertexOmicronSteps : List (Clause × List ℕ) :=
  [
    ([⟨69, true⟩], [34, 13]),
    ([⟨90, false⟩], [34, 15]),
    ([⟨117, true⟩], [47, 14]),
    ([⟨138, false⟩], [48, 16]),
    ([⟨180, true⟩], [48, 19]),
    ([⟨234, false⟩], [50, 17]),
    ([⟨162, false⟩], [51, 20]),
    ([⟨348, true⟩], [51, 21]),
    ([⟨426, false⟩], [52, 18]),
    ([⟨153, true⟩], [53, 23]),
    ([⟨174, false⟩], [53, 24]),
    ([⟨540, true⟩], [54, 22]),
    ([⟨43, true⟩], [34, 48, 50, 52, 55, 9]),
    ([⟨81, true⟩], [47, 48, 53, 56, 57, 5]),
    ([⟨129, true⟩], [34, 47, 49, 56, 60, 1]),
    ([⟨342, false⟩], [57, 25]),
    ([⟨534, false⟩], [62, 26]),
    ([⟨318, false⟩], [62, 29]),
    ([⟨678, false⟩], [62, 30]),
    ([⟨151, true⟩], [53, 56, 57, 62, 63, 11]),
    ([⟨270, false⟩], [48, 50, 52, 57, 64, 4]),
    ([⟨306, false⟩], [64, 28]),
    ([⟨675, false⟩], [65, 31]),
    ([⟨684, false⟩], [65, 32]),
    ([⟨720, false⟩], [54, 62, 65, 68, 70, 7]),
    ([⟨297, true⟩], [68, 27]),
    ([⟨498, false⟩], [58, 63, 65, 70, 71, 8]),
    ([⟨696, false⟩], [71, 33]),
    ([⟨295, true⟩], [49, 50, 56, 57, 63, 65, 66, 72, 43, 44, 42, 45, 46]),
    ([⟨510, false⟩], [50, 64, 65, 68, 73, 6]),
    ([⟨673, true⟩], [65, 69, 70, 71, 74, 12]),
    ([⟨462, false⟩], [34, 48, 55, 57, 60, 61, 76, 2, 3]),
    ([⟨79, true⟩], [48, 57, 60, 67, 78, 10]),
    ([⟨812, true⟩], [35, 59, 36]),
    ([⟨1616, true⟩], [79, 80, 37]),
    ([⟨2456, true⟩], [66, 81, 38]),
    ([⟨3368, true⟩], [75, 82, 39]),
    ([⟨4514, true⟩], [77, 83, 40]),
    ([], [41, 84])
  ]

private lemma threeDimEightVertexOmicron_valid : verifyPathRefutation 2 8 6 threeDimEightVertexOmicronPath threeDimEightVertexOmicronRules threeDimEightVertexOmicronSteps = true := by
  decide +kernel

private def threeDimEightVertexPiPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [2, 4, 5], [2, 5, 6], [2, 6, 7], [3, 6, 7]]

private def threeDimEightVertexPiRules : List ClauseRule :=
  [
    .gp [2, 3] 4 5 6 7 true true true true,
    .gp [2, 7] 0 1 3 4 true true false true,
    .gp [2, 7] 0 1 4 5 true true false true,
    .gp [2, 7] 0 1 5 6 true true false true,
    .gp [2, 7] 1 3 4 5 true true false true,
    .gp [2, 7] 1 3 5 6 true true false true,
    .facIfAllPos [0, 2, 7],
    .facIfAllPos [2, 4, 5],
    .facIfAllNeg [3, 6, 7],
    .pathSideEq2 0 0,
    .pathSideEq2 0 1,
    .pathSideEq2 0 2,
    .pathSideEq2 0 3,
    .pathSideEq1 1 0,
    .pathSideEq1 1 1,
    .pathSideEq1 1 2,
    .pathSideEq1 1 3,
    .pathSideEq2 2 1,
    .pathSideEq2 2 2,
    .pathSideEq2 2 3,
    .pathSideEq1 3 0,
    .pathSideEq1 3 1,
    .pathSideEq2 3 2,
    .pathSideEq2 3 3,
    .pathSideEq1 4 0,
    .pathSideEq1 4 1,
    .pathSideEq1 4 2,
    .pathSideEq2 4 3,
    .pathSideEq1 5 0,
    .pathSideEq1 5 1,
    .pathSideEq1 5 2,
    .pathSideEq1 5 3,
    .pathSideEq2 6 0,
    .pathSideEq2 6 1,
    .pathSideEq1 6 2,
    .pathSideEq1 6 3,
    .orientFirst,
    .reachStart,
    .reachStep 0 [0, 1, 2] 1 7,
    .reachStep 1 [0, 2, 7] 0 6,
    .reachStep 2 [2, 6, 7] 2 3,
    .reachStay 3 [3, 6, 7],
    .reachStay 4 [3, 6, 7],
    .notReachEnd,
    .ridgeSideEq2 [0, 2, 5] 2,
    .ridgeSideEq2 [0, 2, 6] 3,
    .ridgeSideEq1 [1, 2, 5] 0,
    .ridgeSideEq1 [1, 2, 6] 0,
    .ridgeSideEq2 [2, 3, 5] 1,
    .ridgeSideEq2 [2, 3, 6] 1
  ] ++
  [
    .ridgeSideEq2 [2, 4, 6] 2,
    .ridgeSideEq2 [2, 5, 7] 3,
    .ridgeSecondFacet [2, 4, 5] 4,
    .ridgeSecondFacet [2, 5, 6] 5
  ]

private def threeDimEightVertexPiSteps : List (Clause × List ℕ) :=
  [
    ([⟨69, true⟩], [37, 10]),
    ([⟨90, false⟩], [37, 14]),
    ([⟨117, true⟩], [55, 11]),
    ([⟨138, false⟩], [56, 15]),
    ([⟨180, true⟩], [56, 18]),
    ([⟨213, true⟩], [57, 12]),
    ([⟨234, false⟩], [58, 16]),
    ([⟨276, true⟩], [59, 19]),
    ([⟨162, false⟩], [59, 22]),
    ([⟨348, true⟩], [59, 23]),
    ([⟨405, true⟩], [60, 13]),
    ([⟨426, false⟩], [61, 17]),
    ([⟨468, true⟩], [62, 20]),
    ([⟨159, false⟩], [63, 21]),
    ([⟨540, true⟩], [64, 24]),
    ([⟨324, true⟩], [64, 27]),
    ([⟨684, true⟩], [64, 28]),
    ([⟨157, true⟩], [59, 63, 64, 68, 69, 8]),
    ([⟨306, false⟩], [70, 26]),
    ([⟨636, true⟩], [71, 32]),
    ([⟨303, false⟩], [73, 25]),
    ([⟨612, true⟩], [74, 31]),
    ([⟨516, true⟩], [59, 62, 67, 70, 76, 1]),
    ([⟨301, true⟩], [57, 58, 59, 68, 69, 71, 72, 75, 47, 49, 45, 52, 53]),
    ([⟨594, false⟩], [76, 30]),
    ([⟨606, true⟩], [76, 34]),
    ([⟨648, false⟩], [76, 35]),
    ([⟨498, false⟩], [66, 71, 76, 77, 79, 6]),
    ([⟨450, false⟩], [66, 67, 69, 77, 82, 5]),
    ([⟨591, false⟩], [79, 29]),
    ([⟨495, false⟩], [65, 71, 79, 82, 84, 4]),
    ([⟨447, false⟩], [65, 69, 82, 83, 85, 3]),
    ([⟨423, false⟩], [65, 66, 67, 83, 86, 2]),
    ([⟨603, true⟩], [80, 33]),
    ([⟨696, false⟩], [81, 36]),
    ([⟨589, true⟩], [60, 61, 62, 64, 75, 78, 84, 48, 50, 51, 46, 54]),
    ([⟨400, true⟩], [65, 84, 85, 86, 87, 7]),
    ([⟨601, true⟩], [76, 80, 81, 88, 89, 9]),
    ([⟨1169, true⟩], [38, 91, 39]),
    ([⟨2126, true⟩], [90, 93, 40]),
    ([⟨2906, true⟩], [92, 94, 41]),
    ([⟨3674, true⟩], [95, 42]),
    ([⟨4442, true⟩], [96, 43]),
    ([], [44, 97])
  ]

private lemma threeDimEightVertexPi_valid : verifyPathRefutation 2 8 6 threeDimEightVertexPiPath threeDimEightVertexPiRules threeDimEightVertexPiSteps = true := by
  decide +kernel

private def threeDimEightVertexRhoPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [2, 4, 5], [2, 5, 6], [3, 5, 6], [3, 6, 7]]

private def threeDimEightVertexRhoRules : List ClauseRule :=
  [
    .gp [0, 2] 1 3 4 5 true false false false,
    .gp [3, 4] 2 5 6 7 false true true true,
    .gp [3, 5] 0 2 4 6 false false true true,
    .gp [3, 5] 1 2 4 6 false false true true,
    .facIfAllNeg [1, 2, 3],
    .facIfAllPos [2, 3, 4],
    .facIfAllNeg [3, 4, 5],
    .facIfAllNeg [3, 5, 6],
    .facIfAllNeg [3, 6, 7],
    .pathSideEq2 0 0,
    .pathSideEq2 0 1,
    .pathSideEq1 1 0,
    .pathSideEq1 1 1,
    .pathSideEq1 1 2,
    .pathSideEq1 1 3,
    .pathSideEq1 2 0,
    .pathSideEq2 2 1,
    .pathSideEq2 2 2,
    .pathSideEq2 2 3,
    .pathSideEq1 3 0,
    .pathSideEq1 3 1,
    .pathSideEq2 3 2,
    .pathSideEq1 4 2,
    .pathSideEq2 5 0,
    .pathSideEq2 5 1,
    .pathSideEq1 5 2,
    .pathSideEq1 5 3,
    .pathSideEq2 6 0,
    .pathSideEq2 6 1,
    .pathSideEq2 6 2,
    .pathSideEq2 6 3,
    .orientFirst,
    .reachStart,
    .reachStep 0 [0, 1, 2] 0 3,
    .reachStep 1 [1, 2, 3] 1 4,
    .reachStep 2 [2, 3, 4] 2 5,
    .reachStep 3 [3, 4, 5] 4 6,
    .reachStep 4 [3, 5, 6] 5 7,
    .notReachEnd
  ]

private def threeDimEightVertexRhoSteps : List (Clause × List ℕ) :=
  [
    ([⟨69, true⟩], [32, 10]),
    ([⟨90, false⟩], [32, 12]),
    ([⟨117, true⟩], [40, 11]),
    ([⟨138, false⟩], [41, 13]),
    ([⟨87, false⟩], [41, 16]),
    ([⟨180, true⟩], [41, 17]),
    ([⟨234, false⟩], [43, 14]),
    ([⟨276, true⟩], [45, 18]),
    ([⟨162, false⟩], [45, 21]),
    ([⟨348, true⟩], [45, 22]),
    ([⟨426, false⟩], [46, 15]),
    ([⟨468, true⟩], [47, 19]),
    ([⟨159, false⟩], [48, 20]),
    ([⟨135, false⟩], [32, 40, 42, 44, 52, 1]),
    ([⟨324, true⟩], [49, 23]),
    ([⟨43, true⟩], [32, 41, 43, 46, 50, 5]),
    ([⟨85, true⟩], [41, 44, 45, 47, 51, 6]),
    ([⟨318, true⟩], [54, 25]),
    ([⟨360, false⟩], [54, 26]),
    ([⟨315, true⟩], [57, 24]),
    ([⟨171, true⟩], [45, 53, 54, 58, 59, 3]),
    ([⟨174, true⟩], [43, 45, 54, 57, 58, 4]),
    ([⟨696, false⟩], [58, 27]),
    ([⟨648, false⟩], [62, 31]),
    ([⟨313, true⟩], [54, 57, 58, 59, 62, 8]),
    ([⟨552, false⟩], [45, 47, 51, 58, 63, 2]),
    ([⟨612, true⟩], [63, 30]),
    ([⟨169, true⟩], [45, 58, 60, 61, 65, 7]),
    ([⟨606, true⟩], [66, 29]),
    ([⟨603, true⟩], [68, 28]),
    ([⟨601, true⟩], [62, 63, 66, 68, 69, 9]),
    ([⟨812, true⟩], [33, 55, 34]),
    ([⟨1622, true⟩], [56, 71, 35]),
    ([⟨2474, true⟩], [67, 72, 36]),
    ([⟨3386, true⟩], [64, 73, 37]),
    ([⟨4442, true⟩], [70, 74, 38]),
    ([], [39, 75])
  ]

private lemma threeDimEightVertexRho_valid : verifyPathRefutation 2 8 6 threeDimEightVertexRhoPath threeDimEightVertexRhoRules threeDimEightVertexRhoSteps = true := by
  decide +kernel

private def threeDimEightVertexSigmaPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [2, 4, 5], [2, 5, 6], [5, 6, 7], [3, 6, 7]]

private def threeDimEightVertexSigmaRules : List ClauseRule :=
  [
    .gp [2, 6] 0 1 3 4 true true false true,
    .gp [2, 6] 0 1 4 5 true true false true,
    .gp [2, 6] 0 1 5 7 false true true false,
    .gp [2, 6] 1 3 4 5 true true false true,
    .gp [2, 6] 1 3 5 7 false true true false,
    .facIfAllPos [0, 2, 6],
    .facIfAllPos [2, 4, 5],
    .facIfAllPos [3, 6, 7],
    .facIfAllNeg [5, 6, 7],
    .pathSideEq2 0 0,
    .pathSideEq2 0 1,
    .pathSideEq2 0 2,
    .pathSideEq1 1 0,
    .pathSideEq1 1 1,
    .pathSideEq1 1 2,
    .pathSideEq2 2 1,
    .pathSideEq2 2 2,
    .pathSideEq1 3 0,
    .pathSideEq1 3 1,
    .pathSideEq2 3 2,
    .pathSideEq2 3 3,
    .pathSideEq1 4 0,
    .pathSideEq1 4 1,
    .pathSideEq1 4 2,
    .pathSideEq2 4 3,
    .pathSideEq2 5 0,
    .pathSideEq2 5 1,
    .pathSideEq1 5 2,
    .pathSideEq1 5 3,
    .pathSideEq1 6 0,
    .pathSideEq1 6 1,
    .pathSideEq1 6 2,
    .pathSideEq1 6 3,
    .orientFirst,
    .reachStart,
    .reachStep 0 [0, 1, 2] 1 6,
    .reachStep 1 [0, 2, 6] 0 5,
    .reachStep 2 [2, 5, 6] 2 7,
    .reachStay 3 [5, 6, 7],
    .reachStay 4 [3, 6, 7],
    .reachStep 4 [5, 6, 7] 5 3,
    .notReachEnd,
    .ridgeSideEq2 [0, 2, 5] 2,
    .ridgeSideEq1 [1, 2, 5] 0,
    .ridgeSideEq2 [2, 3, 5] 1,
    .ridgeSideEq2 [2, 5, 7] 3,
    .ridgeSecondFacet [2, 4, 5] 4
  ]

private def threeDimEightVertexSigmaSteps : List (Clause × List ℕ) :=
  [
    ([⟨69, true⟩], [34, 10]),
    ([⟨90, false⟩], [34, 13]),
    ([⟨117, true⟩], [48, 11]),
    ([⟨138, false⟩], [49, 14]),
    ([⟨180, true⟩], [49, 16]),
    ([⟨213, true⟩], [50, 12]),
    ([⟨234, false⟩], [51, 15]),
    ([⟨276, true⟩], [52, 17]),
    ([⟨162, false⟩], [52, 19]),
    ([⟨348, true⟩], [52, 20]),
    ([⟨159, false⟩], [56, 18]),
    ([⟨540, true⟩], [57, 21]),
    ([⟨324, true⟩], [57, 24]),
    ([⟨684, true⟩], [57, 25]),
    ([⟨157, true⟩], [52, 56, 57, 58, 59, 7]),
    ([⟨306, false⟩], [60, 23]),
    ([⟨258, false⟩], [54, 55, 57, 60, 63, 4]),
    ([⟨678, true⟩], [61, 27]),
    ([⟨696, true⟩], [61, 28]),
    ([⟨303, false⟩], [63, 22]),
    ([⟨255, false⟩], [53, 57, 63, 64, 67, 2]),
    ([⟨231, false⟩], [53, 54, 55, 64, 68, 1]),
    ([⟨675, true⟩], [65, 26]),
    ([⟨720, true⟩], [66, 29]),
    ([⟨648, true⟩], [66, 33]),
    ([⟨301, true⟩], [50, 51, 52, 58, 59, 61, 62, 67, 44, 45, 43, 46, 47]),
    ([⟨673, true⟩], [61, 65, 66, 70, 71, 9]),
    ([⟨612, false⟩], [72, 32]),
    ([⟨606, false⟩], [75, 31]),
    ([⟨594, true⟩], [54, 60, 61, 63, 75, 5]),
    ([⟨591, true⟩], [53, 61, 63, 67, 77, 3]),
    ([⟨603, false⟩], [76, 30]),
    ([⟨208, true⟩], [53, 67, 68, 69, 78, 6]),
    ([⟨601, true⟩], [66, 72, 75, 76, 79, 8]),
    ([⟨977, true⟩], [35, 80, 36]),
    ([⟨1838, true⟩], [73, 82, 37]),
    ([⟨2978, true⟩], [74, 83, 38]),
    ([⟨3746, true⟩], [84, 39]),
    ([⟨3674, true⟩], [42, 81, 85, 41]),
    ([⟨4442, true⟩], [86, 40]),
    ([], [42, 87])
  ]

private lemma threeDimEightVertexSigma_valid : verifyPathRefutation 2 8 6 threeDimEightVertexSigmaPath threeDimEightVertexSigmaRules threeDimEightVertexSigmaSteps = true := by
  decide +kernel

private def threeDimEightVertexTauPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [2, 4, 5], [4, 5, 6], [3, 5, 6], [3, 6, 7]]

private def threeDimEightVertexTauRules : List ClauseRule :=
  [
    .gp [0, 2] 1 3 4 5 true false false false,
    .gp [2, 3] 0 1 5 6 false true false true,
    .gp [2, 3] 0 1 6 7 false true false true,
    .gp [3, 4] 1 2 6 7 false false true false,
    .gp [3, 4] 2 5 6 7 true true true true,
    .gp [3, 6] 0 1 2 4 false true false true,
    .gp [3, 6] 0 1 4 5 false false true true,
    .gp [3, 6] 0 4 5 7 true false true true,
    .gp [3, 6] 1 2 4 5 false false true true,
    .gp [3, 6] 1 2 5 7 true false true true,
    .gp [3, 6] 2 4 5 7 true false true true,
    .gp [3, 7] 0 2 4 6 false false true true,
    .facIfAllNeg [1, 2, 3],
    .facIfAllPos [2, 3, 4],
    .facIfAllNeg [3, 4, 7],
    .facIfAllPos [3, 6, 7],
    .pathSideEq2 0 0,
    .pathSideEq2 0 1,
    .pathSideEq1 1 0,
    .pathSideEq1 1 1,
    .pathSideEq1 1 2,
    .pathSideEq1 1 3,
    .pathSideEq1 2 0,
    .pathSideEq2 2 1,
    .pathSideEq2 2 2,
    .pathSideEq2 2 3,
    .pathSideEq1 3 0,
    .pathSideEq1 3 1,
    .pathSideEq2 3 2,
    .pathSideEq1 4 2,
    .pathSideEq1 5 0,
    .pathSideEq1 5 1,
    .pathSideEq1 5 2,
    .pathSideEq2 5 3,
    .pathSideEq1 6 3,
    .orientFirst,
    .reachStart,
    .reachStep 0 [0, 1, 2] 0 3,
    .reachStep 1 [1, 2, 3] 1 4,
    .reachStep 2 [2, 3, 4] 2 7,
    .reachStay 3 [3, 4, 7],
    .reachStep 4 [3, 4, 7] 4 6,
    .reachStay 4 [3, 6, 7],
    .reachStep 4 [4, 6, 7] 4 3,
    .notReachEnd
  ]

private def threeDimEightVertexTauSteps : List (Clause × List ℕ) :=
  [
    ([⟨69, true⟩], [36, 17]),
    ([⟨90, false⟩], [36, 19]),
    ([⟨117, true⟩], [46, 18]),
    ([⟨138, false⟩], [47, 20]),
    ([⟨87, false⟩], [47, 23]),
    ([⟨180, true⟩], [47, 24]),
    ([⟨234, false⟩], [49, 21]),
    ([⟨276, true⟩], [51, 25]),
    ([⟨162, false⟩], [51, 28]),
    ([⟨348, true⟩], [51, 29]),
    ([⟨426, false⟩], [52, 22]),
    ([⟨468, true⟩], [53, 26]),
    ([⟨159, false⟩], [54, 27]),
    ([⟨135, false⟩], [36, 46, 48, 50, 58, 1]),
    ([⟨360, true⟩], [55, 30]),
    ([⟨43, true⟩], [36, 47, 49, 52, 56, 13]),
    ([⟨85, true⟩], [47, 50, 51, 53, 57, 14]),
    ([⟨324, false⟩], [60, 33]),
    ([⟨696, true⟩], [60, 34]),
    ([⟨231, false⟩], [36, 49, 52, 59, 63, 2]),
    ([⟨318, false⟩], [63, 32]),
    ([⟨270, true⟩], [52, 53, 60, 63, 66, 9]),
    ([⟨648, true⟩], [64, 35]),
    ([⟨315, false⟩], [66, 31]),
    ([⟨462, true⟩], [47, 53, 57, 67, 68, 4]),
    ([⟨552, true⟩], [51, 53, 57, 60, 68, 5]),
    ([⟨612, false⟩], [53, 60, 63, 64, 68, 11]),
    ([⟨606, false⟩], [52, 63, 64, 66, 72, 10]),
    ([⟨267, true⟩], [52, 53, 60, 65, 66, 67, 69, 6, 7]),
    ([⟨423, false⟩], [36, 52, 56, 65, 72, 3]),
    ([⟨603, false⟩], [60, 64, 68, 69, 74, 8]),
    ([⟨459, true⟩], [57, 68, 72, 75, 76, 12]),
    ([⟨601, true⟩], [64, 68, 72, 73, 76, 16]),
    ([⟨457, true⟩], [57, 68, 70, 71, 77, 15]),
    ([⟨812, true⟩], [37, 61, 38]),
    ([⟨1622, true⟩], [62, 80, 39]),
    ([⟨2762, true⟩], [79, 81, 40]),
    ([⟨3530, true⟩], [82, 41]),
    ([⟨3698, true⟩], [45, 78, 83, 42]),
    ([⟨3674, true⟩], [45, 78, 84, 44]),
    ([⟨4442, true⟩], [85, 43]),
    ([], [45, 86])
  ]

private lemma threeDimEightVertexTau_valid : verifyPathRefutation 2 8 6 threeDimEightVertexTauPath threeDimEightVertexTauRules threeDimEightVertexTauSteps = true := by
  decide +kernel

private def threeDimEightVertexUpsilonPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [2, 4, 5], [4, 5, 6], [4, 6, 7], [3, 6, 7]]

private def threeDimEightVertexUpsilonRules : List ClauseRule :=
  [
    .gp [0, 1] 2 3 4 7 false true true true,
    .gp [0, 3] 1 2 4 7 false true false false,
    .gp [3, 4] 2 5 6 7 true true true true,
    .gp [3, 7] 0 1 2 4 false true false true,
    .gp [3, 7] 0 1 4 6 false false true true,
    .gp [3, 7] 1 2 4 6 false false true true,
    .gp [4, 7] 0 1 3 6 false true false false,
    .gp [4, 7] 2 3 5 6 false true false true,
    .facIfAllNeg [1, 2, 3],
    .facIfAllPos [2, 3, 4],
    .facIfAllNeg [3, 4, 7],
    .facIfAllPos [3, 6, 7],
    .pathSideEq2 0 0,
    .pathSideEq2 0 1,
    .pathSideEq2 0 2,
    .pathSideEq2 0 3,
    .pathSideEq1 1 0,
    .pathSideEq1 1 1,
    .pathSideEq1 1 2,
    .pathSideEq1 1 3,
    .pathSideEq1 2 0,
    .pathSideEq2 2 1,
    .pathSideEq2 2 2,
    .pathSideEq2 2 3,
    .pathSideEq2 3 2,
    .pathSideEq2 3 3,
    .pathSideEq1 4 2,
    .pathSideEq1 4 3,
    .pathSideEq2 5 0,
    .pathSideEq2 5 1,
    .pathSideEq2 5 3,
    .pathSideEq1 6 0,
    .pathSideEq1 6 1,
    .pathSideEq1 6 2,
    .pathSideEq2 6 3,
    .orientFirst,
    .reachStart,
    .reachStep 0 [0, 1, 2] 0 3,
    .reachStep 1 [1, 2, 3] 1 4,
    .reachStep 2 [2, 3, 4] 2 7,
    .reachStay 3 [3, 4, 7],
    .reachStep 4 [3, 4, 7] 4 6,
    .notReachEnd
  ]

private def threeDimEightVertexUpsilonSteps : List (Clause × List ℕ) :=
  [
    ([⟨69, true⟩], [36, 13]),
    ([⟨90, false⟩], [36, 17]),
    ([⟨117, true⟩], [44, 14]),
    ([⟨138, false⟩], [45, 18]),
    ([⟨87, false⟩], [45, 21]),
    ([⟨180, true⟩], [45, 22]),
    ([⟨213, true⟩], [46, 15]),
    ([⟨234, false⟩], [47, 19]),
    ([⟨276, true⟩], [49, 23]),
    ([⟨348, true⟩], [49, 25]),
    ([⟨405, true⟩], [50, 16]),
    ([⟨426, false⟩], [51, 20]),
    ([⟨468, true⟩], [52, 24]),
    ([⟨540, true⟩], [53, 26]),
    ([⟨360, true⟩], [53, 27]),
    ([⟨43, true⟩], [36, 45, 47, 51, 55, 9]),
    ([⟨85, true⟩], [45, 48, 49, 52, 56, 10]),
    ([⟨720, false⟩], [58, 28]),
    ([⟨648, true⟩], [61, 31]),
    ([⟨552, true⟩], [49, 52, 56, 58, 62, 3]),
    ([⟨636, true⟩], [56, 57, 61, 62, 63, 8]),
    ([⟨612, false⟩], [62, 34]),
    ([⟨696, true⟩], [62, 35]),
    ([⟨630, true⟩], [64, 30]),
    ([⟨606, false⟩], [65, 33]),
    ([⟨462, true⟩], [55, 56, 62, 65, 68, 6]),
    ([⟨627, true⟩], [67, 29]),
    ([⟨603, false⟩], [68, 32]),
    ([⟨601, true⟩], [62, 65, 66, 68, 71, 12]),
    ([⟨812, true⟩], [37, 59, 38]),
    ([⟨1622, true⟩], [60, 73, 39]),
    ([⟨457, false⟩, ⟨2762, true⟩], [74, 40]),
    ([⟨457, false⟩, ⟨3530, true⟩], [75, 41]),
    ([⟨3530, false⟩], [43, 72, 42]),
    ([⟨457, false⟩], [77, 76]),
    ([⟨459, false⟩], [56, 62, 63, 69, 78, 11]),
    ([⟨417, true⟩], [62, 68, 69, 71, 79, 5]),
    ([⟨423, true⟩], [55, 56, 69, 79, 80, 4]),
    ([⟨441, false⟩], [62, 67, 69, 70, 79, 7]),
    ([⟨81, false⟩], [36, 48, 79, 80, 81, 2]),
    ([], [36, 44, 54, 80, 82, 83, 1])
  ]

private lemma threeDimEightVertexUpsilon_valid : verifyPathRefutation 2 8 6 threeDimEightVertexUpsilonPath threeDimEightVertexUpsilonRules threeDimEightVertexUpsilonSteps = true := by
  decide +kernel

private def threeDimEightVertexPhiPath : List (List ℕ) :=
  [[0, 1, 2], [1, 2, 3], [2, 3, 4], [2, 4, 5], [4, 5, 6], [5, 6, 7], [3, 6, 7]]

private def threeDimEightVertexPhiRules : List ClauseRule :=
  [
    .gp [0, 1] 2 3 4 6 false true true true,
    .gp [0, 3] 1 2 4 6 false true false false,
    .gp [3, 6] 0 1 2 4 false true false true,
    .gp [3, 6] 0 1 4 7 false false true true,
    .gp [3, 6] 1 2 4 7 false false true true,
    .gp [4, 6] 0 1 3 7 false true false false,
    .gp [4, 6] 0 1 5 7 true true false false,
    .gp [4, 6] 0 3 5 7 false false false true,
    .facIfAllNeg [1, 2, 3],
    .facIfAllPos [2, 3, 4],
    .facIfAllNeg [3, 4, 6],
    .facIfAllNeg [3, 6, 7],
    .pathSideEq2 0 0,
    .pathSideEq2 0 1,
    .pathSideEq2 0 2,
    .pathSideEq1 1 0,
    .pathSideEq1 1 1,
    .pathSideEq1 1 2,
    .pathSideEq1 1 3,
    .pathSideEq1 2 0,
    .pathSideEq2 2 1,
    .pathSideEq2 2 2,
    .pathSideEq2 2 3,
    .pathSideEq2 3 2,
    .pathSideEq2 4 0,
    .pathSideEq2 4 1,
    .pathSideEq1 4 2,
    .pathSideEq1 4 3,
    .pathSideEq1 5 3,
    .pathSideEq2 6 0,
    .pathSideEq2 6 1,
    .pathSideEq2 6 2,
    .pathSideEq2 6 3,
    .orientFirst,
    .reachStart,
    .reachStep 0 [0, 1, 2] 0 3,
    .reachStep 1 [1, 2, 3] 1 4,
    .reachStep 2 [2, 3, 4] 2 6,
    .reachStay 3 [3, 4, 6],
    .reachStep 4 [3, 4, 6] 4 7,
    .notReachEnd
  ]

private def threeDimEightVertexPhiSteps : List (Clause × List ℕ) :=
  [
    ([⟨69, true⟩], [34, 13]),
    ([⟨90, false⟩], [34, 16]),
    ([⟨117, true⟩], [42, 14]),
    ([⟨138, false⟩], [43, 17]),
    ([⟨87, false⟩], [43, 20]),
    ([⟨180, true⟩], [43, 21]),
    ([⟨213, true⟩], [44, 15]),
    ([⟨234, false⟩], [45, 18]),
    ([⟨276, true⟩], [47, 22]),
    ([⟨348, true⟩], [47, 24]),
    ([⟨426, false⟩], [49, 19]),
    ([⟨468, true⟩], [50, 23]),
    ([⟨342, true⟩], [51, 26]),
    ([⟨360, true⟩], [51, 27]),
    ([⟨43, true⟩], [34, 43, 45, 49, 52, 9]),
    ([⟨85, true⟩], [43, 46, 47, 50, 53, 10]),
    ([⟨339, true⟩], [54, 25]),
    ([⟨720, false⟩], [55, 28]),
    ([⟨696, false⟩], [59, 29]),
    ([⟨648, false⟩], [60, 33]),
    ([⟨612, true⟩], [61, 32]),
    ([⟨606, true⟩], [62, 31]),
    ([⟨270, true⟩], [49, 50, 61, 62, 63, 5]),
    ([⟨603, true⟩], [63, 30]),
    ([⟨601, true⟩], [60, 61, 62, 63, 65, 12]),
    ([⟨812, true⟩], [35, 56, 36]),
    ([⟨1622, true⟩], [57, 67, 37]),
    ([⟨265, false⟩, ⟨2570, true⟩], [68, 38]),
    ([⟨265, false⟩, ⟨3338, true⟩], [69, 39]),
    ([⟨3338, false⟩], [41, 66, 40]),
    ([⟨265, false⟩], [71, 70]),
    ([⟨267, false⟩], [50, 55, 61, 64, 72, 11]),
    ([⟨627, false⟩], [55, 58, 59, 61, 73, 8]),
    ([⟨249, false⟩], [54, 58, 59, 61, 64, 73, 74, 7, 6]),
    ([⟨225, true⟩], [61, 63, 64, 65, 73, 4]),
    ([⟨231, true⟩], [49, 50, 64, 73, 76, 3]),
    ([⟨81, false⟩], [34, 46, 73, 76, 77, 2]),
    ([], [34, 42, 48, 75, 76, 78, 1])
  ]

private lemma threeDimEightVertexPhi_valid : verifyPathRefutation 2 8 6 threeDimEightVertexPhiPath threeDimEightVertexPhiRules threeDimEightVertexPhiSteps = true := by
  decide +kernel

private def threeDimEightVertexCertificates : List (List (List ℕ) × List ClauseRule × List (Clause × List ℕ)) :=
  [
  (threeDimEightVertexAlphaPath, threeDimEightVertexAlphaRules, threeDimEightVertexAlphaSteps),
  (threeDimEightVertexBetaPath, threeDimEightVertexBetaRules, threeDimEightVertexBetaSteps),
  (threeDimEightVertexGammaPath, threeDimEightVertexGammaRules, threeDimEightVertexGammaSteps),
  (threeDimEightVertexDeltaPath, threeDimEightVertexDeltaRules, threeDimEightVertexDeltaSteps),
  (threeDimEightVertexEpsilonPath, threeDimEightVertexEpsilonRules, threeDimEightVertexEpsilonSteps),
  (threeDimEightVertexZetaPath, threeDimEightVertexZetaRules, threeDimEightVertexZetaSteps),
  (threeDimEightVertexEtaPath, threeDimEightVertexEtaRules, threeDimEightVertexEtaSteps),
  (threeDimEightVertexThetaPath, threeDimEightVertexThetaRules, threeDimEightVertexThetaSteps),
  (threeDimEightVertexIotaPath, threeDimEightVertexIotaRules, threeDimEightVertexIotaSteps),
  (threeDimEightVertexKappaPath, threeDimEightVertexKappaRules, threeDimEightVertexKappaSteps),
  (threeDimEightVertexLambdaPath, threeDimEightVertexLambdaRules, threeDimEightVertexLambdaSteps),
  (threeDimEightVertexMuPath, threeDimEightVertexMuRules, threeDimEightVertexMuSteps),
  (threeDimEightVertexNuPath, threeDimEightVertexNuRules, threeDimEightVertexNuSteps),
  (threeDimEightVertexXiPath, threeDimEightVertexXiRules, threeDimEightVertexXiSteps),
  (threeDimEightVertexOmicronPath, threeDimEightVertexOmicronRules, threeDimEightVertexOmicronSteps),
  (threeDimEightVertexPiPath, threeDimEightVertexPiRules, threeDimEightVertexPiSteps),
  (threeDimEightVertexRhoPath, threeDimEightVertexRhoRules, threeDimEightVertexRhoSteps),
  (threeDimEightVertexSigmaPath, threeDimEightVertexSigmaRules, threeDimEightVertexSigmaSteps),
  (threeDimEightVertexTauPath, threeDimEightVertexTauRules, threeDimEightVertexTauSteps),
  (threeDimEightVertexUpsilonPath, threeDimEightVertexUpsilonRules, threeDimEightVertexUpsilonSteps),
  (threeDimEightVertexPhiPath, threeDimEightVertexPhiRules, threeDimEightVertexPhiSteps)
]

private theorem threeDimEightVertexCertificates_valid : verifyPathBatch 2 8 6 threeDimEightVertexCertificates = true := by
  simp [verifyPathBatch, threeDimEightVertexCertificates, threeDimEightVertexAlpha_valid, threeDimEightVertexBeta_valid, threeDimEightVertexGamma_valid, threeDimEightVertexDelta_valid, threeDimEightVertexEpsilon_valid, threeDimEightVertexZeta_valid, threeDimEightVertexEta_valid, threeDimEightVertexTheta_valid, threeDimEightVertexIota_valid, threeDimEightVertexKappa_valid, threeDimEightVertexLambda_valid, threeDimEightVertexMu_valid, threeDimEightVertexNu_valid, threeDimEightVertexXi_valid, threeDimEightVertexOmicron_valid, threeDimEightVertexPi_valid, threeDimEightVertexRho_valid, threeDimEightVertexSigma_valid, threeDimEightVertexTau_valid, threeDimEightVertexUpsilon_valid, threeDimEightVertexPhi_valid]

private lemma threeDimEightVertex_types_eq :
    enumerateTypes 3 8 6 = threeDimEightVertexCertificates.map Prod.fst := by
  decide +kernel

/-- No rank-`4` uniform chirotope on `8` elements (`d = 3, n = 8`) admits an end-disjoint facet
geodesic of length `6`. -/
theorem no_disjoint_geodesic_three_dim_eight_vertices (C : UniformChirotope 2 8)
    (P : Fin 7 → Finset (Fin 8)) : ¬ C.IsDisjointFacetGeodesic P :=
  no_disjoint_geodesic_of_every_type_refuted (by omega) threeDimEightVertex_types_eq
    (exists_refutation_of_verifyPathBatch _ threeDimEightVertexCertificates_valid) C P

end TruthMines.FewFacetPolytopeDiameter
