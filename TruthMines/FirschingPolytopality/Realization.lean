import TruthMines.FirschingPolytopality.Combinatorics
import TruthMines.FirschingPolytopality.ConvexGeometry

/-!
# Polytopal Realization of Firsching's Neighborly 3-Sphere `F374225`

This module verifies in the Lean kernel (with `decide`, zero `native_decide`, zero `sorry`) that
the 12 integer points `f374225Point : Fin 12 → (Fin 4 → ℝ)` realize Firsching's neighborly
3-sphere `F374225` as the exact boundary complex of the 4-dimensional convex polytope
`f374225Polytope := convexHull ℝ (Set.range f374225Point)`:

1. **Strict general position**: all `792 = C(12, 5)` five-point subsets are affinely independent
   (`f374225_affineIndependent_five`), all `495 = C(12, 4)` four-point subsets are affinely
   independent (`f374225_affineIndependent_four`), `f374225Point` is injective, every nontrivial
   hyperplane contains at most `4` vertices (`f374225_hyperplane_card_le_four`), and
   `affineSpan ℝ f374225Polytope = ⊤` (full 4-dimensionality).
2. **Exact facet realization and extreme points**: every `F ∈ f374225Facets` determines a strict
   supporting hyperplane `H_F` of `f374225Polytope` such that
   `f374225Polytope ∩ H_F = convexHull ℝ (f374225Point '' F)` is a 3-simplex facet
   (`f374225_facet_realized`), and `Set.extremePoints ℝ f374225Polytope = Set.range f374225Point`
   (`f374225_extremePoints_eq_range`).
3. **Complete facet classification**:
   * For every 4-element subset `F ⊆ Fin 12`, all 8 remaining vertices lie strictly on one side of
     a hyperplane through `F` if and only if `F ∈ f374225Facets` (`f374225_fourSubset_oneSided_iff`).
   * Every nontrivial supporting hyperplane `H` of `f374225Polytope` containing at least `4`
     vertices satisfies `H ∩ Set.range f374225Point = f374225Point '' F` and
     `f374225Polytope ∩ H = convexHull ℝ (f374225Point '' F)` for a **unique** `F ∈ f374225Facets`
     (`f374225_supportingHyperplane_four_vertices_unique_facet`).
-/

namespace TruthMines.FirschingPolytopality

/-- The 4-dimensional convex polytope spanned by the 12 explicit vertices of `F374225`. -/
abbrev f374225Polytope : Set (Fin 4 → ℝ) :=
  convexHull ℝ (Set.range f374225Point)

/-! ### Single-pass kernel check over all 495 four-tuples (covering all 792 five-tuples) -/

/-- Computable per-quadruplet kernel check: computes the 4D cross-product normal `n` once per
4-tuple `(a, b, c, d)` and checks both non-vanishing on all 8 other vertices (hence all 792
5-point orientations are nonzero) and exact one-sidedness iff `(a, b, c, d) ∈ f374225FacetTuples`. -/
def checkQuadKernel (a b c d : Fin 12) : Bool :=
  let n := facetNormalInt a b c d
  let pa := f374225IntPoint a
  let others := (List.finRange 12).filter (fun v ↦ v != a && v != b && v != c && v != d)
  let vals := others.map (fun v ↦ dot4 n (f374225IntPoint v - pa))
  let allNz := vals.all (fun z ↦ z != 0)
  let allPos := vals.all (fun z ↦ decide (0 < z))
  let allNeg := vals.all (fun z ↦ decide (z < 0))
  allNz && ((allPos || allNeg) == (f374225FacetTuples.contains (a, b, c, d)))

private lemma checkQuadKernel_all :
    ∀ a : Fin 12, ∀ b : Fin 12, a < b → ∀ c : Fin 12, b < c → ∀ d : Fin 12, c < d →
      checkQuadKernel a b c d = true := by
  decide

private lemma checkQuadKernel_spec {a b c d : Fin 12} (h : checkQuadKernel a b c d = true) :
    (∀ v : Fin 12, v ≠ a → v ≠ b → v ≠ c → v ≠ d → sideValInt a b c d v ≠ 0) ∧
    (((∀ v : Fin 12, v ≠ a → v ≠ b → v ≠ c → v ≠ d → 0 < sideValInt a b c d v) ∨
      (∀ v : Fin 12, v ≠ a → v ≠ b → v ≠ c → v ≠ d → sideValInt a b c d v < 0)) ↔
      (a, b, c, d) ∈ f374225FacetTuples) := by
  unfold checkQuadKernel at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hNz, hIff⟩ := h
  rw [beq_iff_eq] at hIff
  have hmem_others : ∀ v : Fin 12,
      v ∈ (List.finRange 12).filter (fun w ↦ w != a && w != b && w != c && w != d) ↔
        v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d := by
    intro v
    simp [List.mem_filter, List.mem_finRange, and_assoc]
  have hNz' : ∀ v : Fin 12, v ≠ a → v ≠ b → v ≠ c → v ≠ d → sideValInt a b c d v ≠ 0 := by
    intro v hva hvb hvc hvd
    rw [List.all_eq_true] at hNz
    have hv_in := (hmem_others v).mpr ⟨hva, hvb, hvc, hvd⟩
    have hval := hNz (sideValInt a b c d v) (List.mem_map_of_mem hv_in)
    simpa [sideValInt] using hval
  have hPos_iff :
      (((List.finRange 12).filter (fun w ↦ w != a && w != b && w != c && w != d)).map
          (fun v ↦ dot4 (facetNormalInt a b c d) (f374225IntPoint v - f374225IntPoint a))).all
        (fun z ↦ decide (0 < z)) = true ↔
      ∀ v : Fin 12, v ≠ a → v ≠ b → v ≠ c → v ≠ d → 0 < sideValInt a b c d v := by
    rw [List.all_eq_true]
    constructor
    · intro hp v hva hvb hvc hvd
      have hv_in := (hmem_others v).mpr ⟨hva, hvb, hvc, hvd⟩
      exact of_decide_eq_true (hp _ (List.mem_map_of_mem hv_in))
    · intro hp z hz
      rw [List.mem_map] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      obtain ⟨hva, hvb, hvc, hvd⟩ := (hmem_others v).mp hv
      exact decide_eq_true (hp v hva hvb hvc hvd)
  have hNeg_iff :
      (((List.finRange 12).filter (fun w ↦ w != a && w != b && w != c && w != d)).map
          (fun v ↦ dot4 (facetNormalInt a b c d) (f374225IntPoint v - f374225IntPoint a))).all
        (fun z ↦ decide (z < 0)) = true ↔
      ∀ v : Fin 12, v ≠ a → v ≠ b → v ≠ c → v ≠ d → sideValInt a b c d v < 0 := by
    rw [List.all_eq_true]
    constructor
    · intro hn v hva hvb hvc hvd
      have hv_in := (hmem_others v).mpr ⟨hva, hvb, hvc, hvd⟩
      exact of_decide_eq_true (hn _ (List.mem_map_of_mem hv_in))
    · intro hn z hz
      rw [List.mem_map] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      obtain ⟨hva, hvb, hvc, hvd⟩ := (hmem_others v).mp hv
      exact decide_eq_true (hn v hva hvb hvc hvd)
  refine ⟨hNz', ?_⟩
  rw [← hPos_iff, ← hNeg_iff, ← Bool.or_eq_true, hIff, List.contains_iff_mem]

lemma sideValInt_ne_zero_of_strict {a b c d v : Fin 12}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hvd : v ≠ d) :
    sideValInt a b c d v ≠ 0 :=
  (checkQuadKernel_spec (checkQuadKernel_all a b hab c hbc d hcd)).1 v hva hvb hvc hvd

/-! ### Requirement (a): Strict general position and full 4-dimensionality -/

/-- All `792 = C(12, 5)` strictly increasing 5-tuples have nonzero affine orientation determinant. -/
theorem f374225_orient5_ne_zero :
    ∀ a b c d e : Fin 12, a < b → b < c → c < d → d < e →
      orient5 f374225Point a b c d e ≠ 0 := by
  intro a b c d e hab hbc hcd hde
  rw [orient5_f374225Point_eq_intCast, ← sideValInt_eq_orient5]
  have hne : sideValInt a b c d e ≠ 0 :=
    sideValInt_ne_zero_of_strict hab hbc hcd
      (ne_of_gt (lt_trans (lt_trans (lt_trans hab hbc) hcd) hde))
      (ne_of_gt (lt_trans (lt_trans hbc hcd) hde))
      (ne_of_gt (lt_trans hcd hde))
      (ne_of_gt hde)
  exact Int.cast_ne_zero.mpr hne

/-- The 12 vertices of the realization are pairwise distinct. -/
theorem f374225Point_injective : Function.Injective f374225Point :=
  injective_of_general_position f374225_orient5_ne_zero

/-- Every 5-element subset of the 12 vertices is affinely independent (non-coplanar). -/
theorem f374225_affineIndependent_five :
    ∀ S : Finset (Fin 12), S.card = 5 → AffineIndependent ℝ (fun i : S ↦ f374225Point i) :=
  fun _ hS ↦ affineIndependent_five_of_general_position f374225_orient5_ne_zero hS

/-- Every 4-element subset of the 12 vertices is affinely independent (spans a unique hyperplane). -/
theorem f374225_affineIndependent_four :
    ∀ F : Finset (Fin 12), F.card = 4 → AffineIndependent ℝ (fun i : F ↦ f374225Point i) :=
  fun _ hF ↦ affineIndependent_four_of_general_position f374225_orient5_ne_zero hF

/-- Every nontrivial affine hyperplane in `ℝ^4` contains at most `4` of the 12 vertices. -/
theorem f374225_hyperplane_card_le_four :
    ∀ (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ), φ ≠ 0 →
      (Finset.univ.filter (fun i : Fin 12 ↦ φ (f374225Point i) = c)).card ≤ 4 :=
  hyperplane_card_le_four_of_general_position f374225_orient5_ne_zero

/-- `f374225Polytope` is full-dimensional in `ℝ^4` (`affineSpan ℝ f374225Polytope = ⊤`). -/
theorem f374225_full_dimensional : affineSpan ℝ f374225Polytope = ⊤ := by
  let q : Fin 5 → (Fin 4 → ℝ) :=
    ![f374225Point 0, f374225Point 1, f374225Point 2, f374225Point 3, f374225Point 4]
  have hdet : det4 (q 1 - q 0) (q 2 - q 0) (q 3 - q 0) (q 4 - q 0) ≠ 0 :=
    f374225_orient5_ne_zero 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
  have htop : affineSpan ℝ (Set.range q) = ⊤ := affineSpan_five_eq_top_of_det4_ne_zero q hdet
  have hsub : Set.range q ⊆ f374225Polytope := by
    rintro _ ⟨k, rfl⟩
    refine subset_convexHull ℝ (Set.range f374225Point) ?_
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  exact top_unique (htop ▸ affineSpan_mono ℝ hsub)

/-! ### Real hyperplane functionals from exact integer facet normals -/

/-- Real linear functional induced by `facetNormalInt a b c d`. -/
def facetNormalLinear (a b c d : Fin 12) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  dotLinear (fun k ↦ (facetNormalInt a b c d k : ℝ))

/-- Hyperplane level `⟨n_{a,b,c,d}, p(a)⟩ ∈ ℝ`. -/
def facetLevel (a b c d : Fin 12) : ℝ :=
  facetNormalLinear a b c d (f374225Point a)

lemma facetNormalLinear_eq_cross4 (a b c d : Fin 12) (x : Fin 4 → ℝ) :
    facetNormalLinear a b c d x =
      dot4 (cross4 (f374225Point b - f374225Point a)
                   (f374225Point c - f374225Point a)
                   (f374225Point d - f374225Point a)) x := by
  have hsub : ∀ i j : Fin 12,
      f374225Point i - f374225Point j =
        fun k ↦ ((f374225IntPoint i - f374225IntPoint j) k : ℝ) := by
    intro i j; ext k; simp [f374225Point]
  simp only [facetNormalLinear, dotLinear_apply, facetNormalInt]
  rw [hsub, hsub, hsub]
  have hc : ∀ k : Fin 4,
      cross4 (fun j ↦ ((f374225IntPoint b - f374225IntPoint a) j : ℝ))
             (fun j ↦ ((f374225IntPoint c - f374225IntPoint a) j : ℝ))
             (fun j ↦ ((f374225IntPoint d - f374225IntPoint a) j : ℝ)) k =
      ((cross4 (f374225IntPoint b - f374225IntPoint a)
               (f374225IntPoint c - f374225IntPoint a)
               (f374225IntPoint d - f374225IntPoint a) k : ℤ) : ℝ) :=
    cross4_intCast _ _ _
  unfold dot4
  rw [hc 0, hc 1, hc 2, hc 3]

lemma facetNormalLinear_sub_level (a b c d v : Fin 12) :
    facetNormalLinear a b c d (f374225Point v) - facetLevel a b c d =
      (sideValInt a b c d v : ℝ) := by
  unfold facetLevel
  rw [← map_sub]
  have hsub : f374225Point v - f374225Point a =
      fun k ↦ ((f374225IntPoint v - f374225IntPoint a) k : ℝ) := by
    ext k; simp [f374225Point]
  rw [hsub, facetNormalLinear, dotLinear_apply, dot4_intCast]
  rfl

lemma facetNormalLinear_eq_level_on_quad {a b c d u : Fin 12}
    (hu : u ∈ ({a, b, c, d} : Finset (Fin 12))) :
    facetNormalLinear a b c d (f374225Point u) = facetLevel a b c d := by
  have hdiff : facetNormalLinear a b c d (f374225Point u) - facetLevel a b c d = 0 := by
    unfold facetLevel
    rw [← map_sub, facetNormalLinear_eq_cross4]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rw [sub_self]; unfold dot4; simp
    · exact dot4_cross4_left _ _ _
    · exact dot4_cross4_mid _ _ _
    · exact dot4_cross4_right _ _ _
  linarith

private lemma exists_not_mem_of_card_four {F : Finset (Fin 12)} (hF : F.card = 4) :
    ∃ v : Fin 12, v ∉ F := by
  by_contra hall
  push Not at hall
  have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin 12)) ⊆ F from fun v _ ↦ hall v)
  simp [hF] at hle

/-! ### Requirement (c), part 1: Exact 4-subset one-sidedness characterization -/

/-- For every 4-element subset `F ⊆ Fin 12`, all 8 remaining vertices lie strictly on one side of
a nontrivial hyperplane through `F` if and only if `F ∈ f374225Facets`. -/
theorem f374225_fourSubset_oneSided_iff :
    ∀ F : Finset (Fin 12), F.card = 4 →
      ((∃ (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
        φ ≠ 0 ∧ (∀ u ∈ F, φ (f374225Point u) = c) ∧
        ((∀ v ∉ F, φ (f374225Point v) < c) ∨ (∀ v ∉ F, c < φ (f374225Point v)))) ↔
      F ∈ f374225Facets) := by
  intro F hF
  obtain ⟨a, b, c₀, d, hab, hbc, hcd, rfl⟩ := exists_strict_quad_of_card_four hF
  have hspec := checkQuadKernel_spec (checkQuadKernel_all a b hab c₀ hbc d hcd)
  have hnot_mem_iff : ∀ v : Fin 12,
      v ∉ ({a, b, c₀, d} : Finset (Fin 12)) ↔ v ≠ a ∧ v ≠ b ∧ v ≠ c₀ ∧ v ≠ d := by
    intro v; simp [not_or]
  constructor
  · rintro ⟨φ, c, hφ, hEq, hSide⟩
    obtain ⟨v₀, hv₀⟩ := exists_not_mem_of_card_four hF
    obtain ⟨hv0a, hv0b, hv0c, hv0d⟩ := (hnot_mem_iff v₀).mp hv₀
    have hdet : orient5 f374225Point a b c₀ d v₀ ≠ 0 := by
      rw [orient5_f374225Point_eq_intCast, ← sideValInt_eq_orient5]
      exact Int.cast_ne_zero.mpr (hspec.1 v₀ hv0a hv0b hv0c hv0d)
    obtain ⟨r, hr_ne, hr_eq⟩ := linearMap_eq_scale_cross4
      (hEq a (by simp)) (hEq b (by simp)) (hEq c₀ (by simp)) (hEq d (by simp)) hdet
    have hr0 : r ≠ 0 := hr_ne hφ
    have hval_eq : ∀ v : Fin 12, φ (f374225Point v) - c = r * (sideValInt a b c₀ d v : ℝ) := by
      intro v
      rw [hr_eq (f374225Point v), ← facetNormalLinear_eq_cross4, map_sub]
      change r * (facetNormalLinear a b c₀ d (f374225Point v) - facetLevel a b c₀ d) = _
      rw [facetNormalLinear_sub_level]
    have hmem_tuple : (a, b, c₀, d) ∈ f374225FacetTuples := by
      rw [← hspec.2]
      rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
      · rcases hSide with hLt | hGt
        · left
          intro v hva hvb hvc hvd
          have hv : v ∉ ({a, b, c₀, d} : Finset (Fin 12)) := (hnot_mem_iff v).mpr ⟨hva, hvb, hvc, hvd⟩
          have hlt : φ (f374225Point v) - c < 0 := sub_neg.mpr (hLt v hv)
          rw [hval_eq v] at hlt
          have hpos_r : (0 : ℝ) < (sideValInt a b c₀ d v : ℝ) := by nlinarith
          exact_mod_cast hpos_r
        · right
          intro v hva hvb hvc hvd
          have hv : v ∉ ({a, b, c₀, d} : Finset (Fin 12)) := (hnot_mem_iff v).mpr ⟨hva, hvb, hvc, hvd⟩
          have hgt : 0 < φ (f374225Point v) - c := sub_pos.mpr (hGt v hv)
          rw [hval_eq v] at hgt
          have hneg_r : (sideValInt a b c₀ d v : ℝ) < 0 := by nlinarith
          exact_mod_cast hneg_r
      · rcases hSide with hLt | hGt
        · right
          intro v hva hvb hvc hvd
          have hv : v ∉ ({a, b, c₀, d} : Finset (Fin 12)) := (hnot_mem_iff v).mpr ⟨hva, hvb, hvc, hvd⟩
          have hlt : φ (f374225Point v) - c < 0 := sub_neg.mpr (hLt v hv)
          rw [hval_eq v] at hlt
          have hneg_r : (sideValInt a b c₀ d v : ℝ) < 0 := by nlinarith
          exact_mod_cast hneg_r
        · left
          intro v hva hvb hvc hvd
          have hv : v ∉ ({a, b, c₀, d} : Finset (Fin 12)) := (hnot_mem_iff v).mpr ⟨hva, hvb, hvc, hvd⟩
          have hgt : 0 < φ (f374225Point v) - c := sub_pos.mpr (hGt v hv)
          rw [hval_eq v] at hgt
          have hpos_r : (0 : ℝ) < (sideValInt a b c₀ d v : ℝ) := by nlinarith
          exact_mod_cast hpos_r
    exact (quadFinset_mem_f374225Facets_iff hab hbc hcd).mpr hmem_tuple
  · intro hmem
    have hmem_tuple : (a, b, c₀, d) ∈ f374225FacetTuples :=
      (quadFinset_mem_f374225Facets_iff hab hbc hcd).mp hmem
    have hside := hspec.2.mpr hmem_tuple
    obtain ⟨v₀, hv₀⟩ := exists_not_mem_of_card_four hF
    obtain ⟨hv0a, hv0b, hv0c, hv0d⟩ := (hnot_mem_iff v₀).mp hv₀
    have hφ_ne : facetNormalLinear a b c₀ d ≠ 0 := by
      intro h0
      have hsub := facetNormalLinear_sub_level a b c₀ d v₀
      unfold facetLevel at hsub
      rw [h0] at hsub
      simp only [LinearMap.zero_apply, sub_self] at hsub
      exact (Int.cast_ne_zero (α := ℝ)).mpr (hspec.1 v₀ hv0a hv0b hv0c hv0d) hsub.symm
    refine ⟨facetNormalLinear a b c₀ d, facetLevel a b c₀ d, hφ_ne,
      fun u hu ↦ facetNormalLinear_eq_level_on_quad hu, ?_⟩
    rcases hside with hPos | hNeg
    · right
      intro v hv
      obtain ⟨hva, hvb, hvc, hvd⟩ := (hnot_mem_iff v).mp hv
      have hpos : (0 : ℝ) < (sideValInt a b c₀ d v : ℝ) := by exact_mod_cast hPos v hva hvb hvc hvd
      linarith [facetNormalLinear_sub_level a b c₀ d v]
    · left
      intro v hv
      obtain ⟨hva, hvb, hvc, hvd⟩ := (hnot_mem_iff v).mp hv
      have hneg : (sideValInt a b c₀ d v : ℝ) < 0 := by exact_mod_cast hNeg v hva hvb hvc hvd
      linarith [facetNormalLinear_sub_level a b c₀ d v]

/-! ### Requirement (b): Every facet is a 3-simplex facet of `P`, and extreme points = 12 vertices -/

/-- Each of the 54 facets `F ∈ f374225Facets` spans a strict supporting hyperplane `H_F` of
`f374225Polytope` with `f374225Polytope ∩ H_F = convexHull ℝ (f374225Point '' F)` and affinely
independent vertices (a 3-simplex facet). -/
theorem f374225_facet_realized {F : Finset (Fin 12)} (hF : F ∈ f374225Facets) :
    ∃ (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
      IsStrictSupportingHyperplane f374225Polytope φ c ∧
      (∀ u ∈ F, φ (f374225Point u) = c) ∧
      (∀ v ∉ F, φ (f374225Point v) < c) ∧
      f374225Polytope ∩ hyperplane φ c = convexHull ℝ (f374225Point '' (F : Set (Fin 12))) ∧
      AffineIndependent ℝ (fun i : F ↦ f374225Point i) := by
  have hcard : F.card = 4 := card_eq_four_of_mem_f374225Facets hF
  obtain ⟨φ₀, c₀, hφ₀, hEq₀, hSide₀⟩ := (f374225_fourSubset_oneSided_iff F hcard).mpr hF
  -- Orient `(φ, c)` so that `φ (p v) < c` for all `v ∉ F`
  have horient : ∃ (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
      φ ≠ 0 ∧ (∀ u ∈ F, φ (f374225Point u) = c) ∧ (∀ v ∉ F, φ (f374225Point v) < c) := by
    rcases hSide₀ with hLt | hGt
    · exact ⟨φ₀, c₀, hφ₀, hEq₀, hLt⟩
    · refine ⟨-φ₀, -c₀, neg_ne_zero.mpr hφ₀, fun u hu ↦ by simp [hEq₀ u hu],
        fun v hv ↦ by simp [hGt v hv]⟩
  obtain ⟨φ, c, hφ, hEq, hLt⟩ := horient
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  obtain ⟨v₀, hv₀⟩ := exists_not_mem_of_card_four hcard
  have hle : ∀ i : Fin 12, φ (f374225Point i) ≤ c := fun i ↦
    if hi : i ∈ F then le_of_eq (hEq i hi) else le_of_lt (hLt i hi)
  have hsup : IsStrictSupportingHyperplane f374225Polytope φ c :=
    ⟨⟨hφ, ⟨f374225Point u₀, subset_convexHull ℝ _ ⟨u₀, rfl⟩, hEq u₀ hu₀⟩,
      Or.inl (convexHull_le_of_forall_le hle)⟩,
     ⟨f374225Point v₀, subset_convexHull ℝ _ ⟨v₀, rfl⟩, ne_of_lt (hLt v₀ hv₀)⟩⟩
  exact ⟨φ, c, hsup, hEq, hLt, convexHull_inter_hyperplane_eq_of_lt hEq hLt,
    f374225_affineIndependent_four F hcard⟩

/-- The extreme points (vertices) of `f374225Polytope` are precisely the 12 points `f374225Point`. -/
theorem f374225_extremePoints_eq_range :
    Set.extremePoints ℝ f374225Polytope = Set.range f374225Point := by
  apply Set.Subset.antisymm
  · exact extremePoints_convexHull_subset
  · rintro _ ⟨i, rfl⟩
    obtain ⟨F, hF, hiF⟩ := vertex_mem_some_facet i
    obtain ⟨φ, c, _, hEq, hLt, _, hInd⟩ := f374225_facet_realized hF
    exact mem_extremePoints_of_supported_simplex hEq hLt hInd hiF

/-! ### Requirement (c), part 2: Every nontrivial supporting hyperplane with ≥ 4 vertices is a unique facet -/

/-- Every nontrivial supporting hyperplane `H = {x | φ x = c}` of `f374225Polytope` cuts out the
exact convex hull `convexHull ℝ (f374225Point '' S_H)` of the vertex set `S_H` lying on `H`, with
`S_H.card ≤ 4`. -/
theorem f374225_supportingHyperplane_face_eq_convexHull
    (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ)
    (hsup : IsSupportingHyperplane f374225Polytope φ c) :
    let S := Finset.univ.filter (fun i : Fin 12 ↦ φ (f374225Point i) = c)
    S.card ≤ 4 ∧
    hyperplane φ c ∩ Set.range f374225Point = f374225Point '' (S : Set (Fin 12)) ∧
    f374225Polytope ∩ hyperplane φ c = convexHull ℝ (f374225Point '' (S : Set (Fin 12))) := by
  obtain ⟨hφ, _, hhalf⟩ := hsup
  let S : Finset (Fin 12) := Finset.univ.filter (fun i : Fin 12 ↦ φ (f374225Point i) = c)
  have hle4 : S.card ≤ 4 := f374225_hyperplane_card_le_four φ c hφ
  have hEq : ∀ u ∈ S, φ (f374225Point u) = c := fun u hu ↦ (Finset.mem_filter.mp hu).2
  have hNe : ∀ v ∉ S, φ (f374225Point v) ≠ c := fun v hv heq ↦
    hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, heq⟩)
  have hSide : (∀ v ∉ S, φ (f374225Point v) < c) ∨ (∀ v ∉ S, c < φ (f374225Point v)) := by
    rcases hhalf with hleP | hgeP
    · left
      intro v hv
      exact lt_of_le_of_ne (hleP (f374225Point v) (subset_convexHull ℝ _ ⟨v, rfl⟩)) (hNe v hv)
    · right
      intro v hv
      exact lt_of_le_of_ne (hgeP (f374225Point v) (subset_convexHull ℝ _ ⟨v, rfl⟩)) (Ne.symm (hNe v hv))
  have hInterPts : hyperplane φ c ∩ Set.range f374225Point = f374225Point '' (S : Set (Fin 12)) := by
    ext x
    constructor
    · rintro ⟨hxH, ⟨i, rfl⟩⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxH⟩, rfl⟩
    · rintro ⟨i, hiS, rfl⟩
      exact ⟨hEq i hiS, ⟨i, rfl⟩⟩
  have hInterP : f374225Polytope ∩ hyperplane φ c =
      convexHull ℝ (f374225Point '' (S : Set (Fin 12))) := by
    rcases hSide with hLt | hGt
    · exact convexHull_inter_hyperplane_eq_of_lt hEq hLt
    · exact convexHull_inter_hyperplane_eq_of_gt hEq hGt
  exact ⟨hle4, hInterPts, hInterP⟩

/-- Every nontrivial supporting hyperplane `H = {x | φ x = c}` of `f374225Polytope` that contains at
least `4` vertices meets `Set.range f374225Point` in `f374225Point '' F` and meets
`f374225Polytope` in `convexHull ℝ (f374225Point '' F)` for a **unique** `F ∈ f374225Facets`. -/
theorem f374225_supportingHyperplane_four_vertices_unique_facet
    (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ)
    (hsup : IsSupportingHyperplane f374225Polytope φ c)
    (hge4 : 4 ≤ (Finset.univ.filter (fun i : Fin 12 ↦ φ (f374225Point i) = c)).card) :
    ∃! F : Finset (Fin 12),
      F ∈ f374225Facets ∧
      hyperplane φ c ∩ Set.range f374225Point = f374225Point '' (F : Set (Fin 12)) ∧
      f374225Polytope ∩ hyperplane φ c = convexHull ℝ (f374225Point '' (F : Set (Fin 12))) := by
  obtain ⟨hle4, hInterPts, hInterP⟩ := f374225_supportingHyperplane_face_eq_convexHull φ c hsup
  obtain ⟨hφ, _, hhalf⟩ := hsup
  let F : Finset (Fin 12) := Finset.univ.filter (fun i : Fin 12 ↦ φ (f374225Point i) = c)
  have hF_card : F.card = 4 := le_antisymm hle4 hge4
  have hEq : ∀ u ∈ F, φ (f374225Point u) = c := fun u hu ↦ (Finset.mem_filter.mp hu).2
  have hNe : ∀ v ∉ F, φ (f374225Point v) ≠ c := fun v hv heq ↦
    hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, heq⟩)
  have hSide : (∀ v ∉ F, φ (f374225Point v) < c) ∨ (∀ v ∉ F, c < φ (f374225Point v)) := by
    rcases hhalf with hleP | hgeP
    · left
      intro v hv
      exact lt_of_le_of_ne (hleP (f374225Point v) (subset_convexHull ℝ _ ⟨v, rfl⟩)) (hNe v hv)
    · right
      intro v hv
      exact lt_of_le_of_ne (hgeP (f374225Point v) (subset_convexHull ℝ _ ⟨v, rfl⟩)) (Ne.symm (hNe v hv))
  have hF_mem : F ∈ f374225Facets :=
    (f374225_fourSubset_oneSided_iff F hF_card).mp ⟨φ, c, hφ, hEq, hSide⟩
  refine ⟨F, ⟨hF_mem, hInterPts, hInterP⟩, ?_⟩
  rintro F' ⟨_, hInterPts', _⟩
  have hImg : f374225Point '' (F' : Set (Fin 12)) = f374225Point '' (F : Set (Fin 12)) :=
    hInterPts'.symm.trans hInterPts
  have hSet : (F' : Set (Fin 12)) = (F : Set (Fin 12)) :=
    f374225Point_injective.image_injective hImg
  exact Finset.coe_injective hSet

end TruthMines.FirschingPolytopality
