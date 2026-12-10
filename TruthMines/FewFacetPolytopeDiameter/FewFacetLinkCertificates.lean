import TruthMines.FewFacetPolytopeDiameter.FiveStepTheorem
import TruthMines.FewFacetPolytopeDiameter.FourDimNineVertexRevisitRetainOriginCertificates
import TruthMines.FewFacetPolytopeDiameter.FourDimNineVertexRevisitDropOriginCertificates
import TruthMines.FewFacetPolytopeDiameter.FourDimNineVertexFreshEarlyReturnCertificates
import TruthMines.FewFacetPolytopeDiameter.FourDimNineVertexFreshForwardStepCertificates

/-!
# Unified Geodesic Exclusion Across the Few-Facet Hirsch Triangle `1 ≤ n - d ≤ 5`

Combines:
1. Pigeonhole exclusion when `n < 2 * (m + 1)` (`no_disjoint_geodesic_of_lt_two_mul`),
2. One-dimensional exclusion for all `k ≥ 2` (`no_disjoint_geodesic_dim_one_ge_two`),
3. Two-dimensional zero-type exclusions `(2, 4 .. 7)`,
4. Three-dimensional trimmed pure-RUP exclusions `(3, 6, 4)`, `(3, 7, 5)`, and `(3, 8, 6)`,
5. Four-dimensional trimmed pure-RUP exclusions `(4, 8, 5)` and `(4, 9, 6)` (`6 + 7 + 7 + 7 = 27`
   canonical path types),
6. Five-dimensional trimmed pure-RUP exclusion `(5, 10, 6)`,

into **`no_disjoint_geodesic_few_facets_le_five`**: for every dimension `d = m + 1 ≥ 1` and element
count `m + 2 ≤ n ≤ m + 6` (`1 ≤ n - d ≤ 5`), no `UniformChirotope m n` admits an end-disjoint
facet geodesic of length `(n - d) + 1 = n - m`.
-/

set_option autoImplicit false

namespace TruthMines.FewFacetPolytopeDiameter

/-- When `n < 2 * (m + 1)`, two `(m + 1)`-element facets cannot be disjoint inside `Fin n`. -/
theorem no_disjoint_geodesic_of_lt_two_mul {m n k : ℕ} (hlt : n < 2 * (m + 1))
    (C : UniformChirotope m n) (P : Fin (k + 1) → Finset (Fin n)) :
    ¬ C.IsDisjointFacetGeodesic P := by
  intro hP
  have h0 : (P 0).card = m + 1 := (hP.isFacet 0).card_eq
  have hk : (P (Fin.last k)).card = m + 1 := (hP.isFacet (Fin.last k)).card_eq
  have hunion : (P 0 ∪ P (Fin.last k)).card = (P 0).card + (P (Fin.last k)).card :=
    Finset.card_union_of_disjoint hP.disjoint_ends
  have hle : (P 0 ∪ P (Fin.last k)).card ≤ n := by
    simpa using Finset.card_le_univ (P 0 ∪ P (Fin.last k))
  omega

/-- No `1`-dimensional uniform chirotope (`m = 0`) admits an end-disjoint facet geodesic of any
length `k ≥ 2`, since any two disjoint singleton facets share the `0`-element empty ridge. -/
theorem no_disjoint_geodesic_dim_one_ge_two {n k : ℕ} (hk : 2 ≤ k)
    (C : UniformChirotope 0 n) (P : Fin (k + 1) → Finset (Fin n)) :
    ¬ C.IsDisjointFacetGeodesic P := by
  intro hP
  have hinter : P 0 ∩ P (Fin.last k) = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp hP.disjoint_ends
  have hreach1 : C.ReachWithin (P 0) 1 (P (Fin.last k)) :=
    Or.inr ⟨P 0, rfl, hP.isFacet (Fin.last k), by rw [hinter]; rfl⟩
  exact hP.shortest (by omega) (C.reachWithin_mono (by omega) hreach1)

/-- No rank-`3` uniform chirotope on `5` elements (`d = 2, n = 5`) admits an end-disjoint facet
geodesic of length `4`. -/
theorem no_disjoint_geodesic_two_dim_five_vertices (C : UniformChirotope 1 5)
    (P : Fin 5 → Finset (Fin 5)) : ¬ C.IsDisjointFacetGeodesic P :=
  no_disjoint_geodesic_of_all_types_refuted (by omega) (certs := []) (by decide +kernel) C P

/-- No rank-`3` uniform chirotope on `6` elements (`d = 2, n = 6`) admits an end-disjoint facet
geodesic of length `5`. -/
theorem no_disjoint_geodesic_two_dim_six_vertices (C : UniformChirotope 1 6)
    (P : Fin 6 → Finset (Fin 6)) : ¬ C.IsDisjointFacetGeodesic P :=
  no_disjoint_geodesic_of_all_types_refuted (by omega) (certs := []) (by decide +kernel) C P

/-- No rank-`3` uniform chirotope on `7` elements (`d = 2, n = 7`) admits an end-disjoint facet
geodesic of length `6`. -/
theorem no_disjoint_geodesic_two_dim_seven_vertices (C : UniformChirotope 1 7)
    (P : Fin 7 → Finset (Fin 7)) : ¬ C.IsDisjointFacetGeodesic P :=
  no_disjoint_geodesic_of_all_types_refuted (by omega) (certs := []) (by decide +kernel) C P

private def fourDimNineVertexAllCertificates :
    List (List (List ℕ) × List ClauseRule × List (Clause × List ℕ)) :=
  fourDimNineVertexRevisitRetainOriginCertificates ++ fourDimNineVertexRevisitDropOriginCertificates ++ fourDimNineVertexFreshEarlyReturnCertificates ++ fourDimNineVertexFreshForwardStepCertificates

private lemma fourDimNineVertex_types_subset :
    (enumerateTypes 4 9 6).all
      (fun p => decide (p ∈ fourDimNineVertexAllCertificates.map Prod.fst)) = true := by
  decide +kernel

private lemma fourDimNineVertex_all_valid :
    verifyPathBatch 3 9 6 fourDimNineVertexAllCertificates = true := by
  dsimp only [fourDimNineVertexAllCertificates]
  simp only [verifyPathBatch_append, Bool.and_eq_true]
  exact ⟨⟨⟨fourDimNineVertexRevisitRetainOriginCertificates_valid, fourDimNineVertexRevisitDropOriginCertificates_valid⟩, fourDimNineVertexFreshEarlyReturnCertificates_valid⟩, fourDimNineVertexFreshForwardStepCertificates_valid⟩

/-- No rank-`5` uniform chirotope on `9` elements (`d = 4, n = 9`) admits an end-disjoint facet
geodesic of length `6`. -/
theorem no_disjoint_geodesic_four_dim_nine_vertices (C : UniformChirotope 3 9)
    (P : Fin 7 → Finset (Fin 9)) : ¬ C.IsDisjointFacetGeodesic P := by
  refine no_disjoint_geodesic_of_every_type_refuted (certs := enumerateTypes 4 9 6) (by omega) rfl
    (fun path hmem => ?_) C P
  have hsub : path ∈ fourDimNineVertexAllCertificates.map Prod.fst := by
    have hall := List.all_eq_true.mp fourDimNineVertex_types_subset path hmem
    exact of_decide_eq_true hall
  exact exists_refutation_of_verifyPathBatch _ fourDimNineVertex_all_valid path hsub

/-- **All-Dimension Few-Facet No-Disjoint-Geodesic Theorem (`1 ≤ n - d ≤ 5`)**:
For every dimension `d = m + 1 ≥ 1`, every element count `n` with `m + 2 ≤ n ≤ m + 6`
(`1 ≤ n - d ≤ 5`), and every uniform chirotope `C : UniformChirotope m n`, `C` admits no
end-disjoint facet geodesic of length `(n - d) + 1 = n - m`. -/
theorem no_disjoint_geodesic_few_facets_le_five {m n : ℕ} (hlo : m + 2 ≤ n) (hhi : n ≤ m + 6)
    (C : UniformChirotope m n) (P : Fin (n - m + 1) → Finset (Fin n)) :
    ¬ C.IsDisjointFacetGeodesic P := by
  by_cases hlt : n < 2 * (m + 1)
  · exact no_disjoint_geodesic_of_lt_two_mul hlt C P
  · have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl
    · exact no_disjoint_geodesic_dim_one_ge_two (by omega) C P
    · have hn_cases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases hn_cases with rfl | rfl | rfl | rfl
      · exact no_disjoint_geodesic_dim_two C P
      · exact no_disjoint_geodesic_two_dim_five_vertices C P
      · exact no_disjoint_geodesic_two_dim_six_vertices C P
      · exact no_disjoint_geodesic_two_dim_seven_vertices C P
    · have hn_cases : n = 6 ∨ n = 7 ∨ n = 8 := by omega
      rcases hn_cases with rfl | rfl | rfl
      · exact no_disjoint_geodesic_dim_three C P
      · exact no_disjoint_geodesic_three_dim_seven_vertices C P
      · exact no_disjoint_geodesic_three_dim_eight_vertices C P
    · have hn_cases : n = 8 ∨ n = 9 := by omega
      rcases hn_cases with rfl | rfl
      · exact no_disjoint_geodesic_dim_four C P
      · exact no_disjoint_geodesic_four_dim_nine_vertices C P
    · have hn_eq : n = 10 := by omega
      subst hn_eq
      exact no_disjoint_geodesic_dim_five C P

end TruthMines.FewFacetPolytopeDiameter
