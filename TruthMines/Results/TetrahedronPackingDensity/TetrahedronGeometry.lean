module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import TruthMines.Results.TetrahedronPackingDensity.CapReplacement
public import TruthMines.Results.TetrahedronPackingDensity.WedgeSurfaceLowerBound


/-!
# Euclidean Geometry, Half-Space Representation, Volume, and Edge/Vertex Lemmas for Regular Tetrahedra

This module derives all local and volumetric properties of arbitrary congruent regular tetrahedra
in `ℝ³` directly from `Defs.lean` (`IsRegularTetrahedron`):

1. Volume of axis-aligned cubes `closedCube c L` (`L ^ 3`).
2. Centroid, outward unit face normals `tetNormal v i`, face offsets `tetFaceOffset v i`, frame
   identity `y = ∑ i, 2 * ⟪y, v i - c⟫ • (v i - c)`, and exact half-space characterization of
   `convexHull ℝ (Set.range v)` and `interior (convexHull ℝ (Set.range v))`.
3. Explicit orthogonal isometry (`LinearIsometryEquiv`) with `stdRegularTetrahedron 1` and exact
   3D Lebesgue measure `volume T = volume (interior T) = ENNReal.ofReal (1 / (6 * √2))` for every
   unit regular tetrahedron `T`.
4. Vertex solid-angle cone identification (`openVertexCone`), trimmed-edge central-wedge
   identification (`openWedge ... 0 0`), distinct-edge separation (`≥ globalEdgeTrim`), shifted
   wedge surface lower bound (`wedgeSurfaceLower`), and the 3-plane vertex exclusion theorem
   (`dist p (v l) < 3 * u / √2`) yielding `LocalSlot` classification at every good edge point.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators

namespace TruthMines.Results.TetrahedronPackingDensity

private lemma fin3_mk0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
private lemma fin3_mk1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
private lemma fin3_mk2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
private lemma fin4_mk0 (h : 0 < 4) : (⟨0, h⟩ : Fin 4) = 0 := rfl
private lemma fin4_mk1 (h : 1 < 4) : (⟨1, h⟩ : Fin 4) = 1 := rfl
private lemma fin4_mk2 (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl
private lemma fin4_mk3 (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl

/-! ## Closed Axis-Aligned Cubes: Measurability and Volume -/

lemma isClosed_closedCube (c : E3) (L : ℝ) : IsClosed (closedCube c L) := by
  have heq : closedCube c L = ⋂ k : Fin 3, {x : E3 | |x k - c k| ≤ L / 2} := by
    ext x; simp [closedCube]
  rw [heq]
  refine isClosed_iInter fun k => isClosed_le ?_ continuous_const
  exact (((EuclideanSpace.proj k).continuous).sub continuous_const).abs

lemma measurableSet_closedCube (c : E3) (L : ℝ) : MeasurableSet (closedCube c L) :=
  (isClosed_closedCube c L).measurableSet

theorem volume_closedCube (c : E3) {L : ℝ} (hL : 0 ≤ L) :
    volume (closedCube c L) = ENNReal.ofReal (L ^ 3) := by
  let equiv : E3 ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans fin3SplitEquiv
  have hmp : MeasurePreserving equiv volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
      measurePreserving_fin3SplitEquiv
  let I0 : Set ℝ := Icc (c 0 - L / 2) (c 0 + L / 2)
  let I1 : Set ℝ := Icc (c 1 - L / 2) (c 1 + L / 2)
  let I2 : Set ℝ := Icc (c 2 - L / 2) (c 2 + L / 2)
  let S : Set (ℝ × (ℝ × ℝ)) := I2 ×ˢ (I0 ×ˢ I1)
  have hSm : MeasurableSet S :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hpre : equiv ⁻¹' S = closedCube c L := by
    ext x
    simp only [mem_preimage, S, I0, I1, I2, mem_prod, mem_Icc, closedCube, mem_ofPred_eq]
    have hx0 : equiv x = (x 2, (x 0, x 1)) := rfl
    rw [hx0]
    constructor
    · rintro ⟨⟨h2a, h2b⟩, ⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ k
      fin_cases k <;> simp only [fin3_mk0, fin3_mk1, fin3_mk2] at * <;>
        rw [abs_le] <;> constructor <;> linarith
    · intro h
      have h0 := abs_le.mp (h 0)
      have h1 := abs_le.mp (h 1)
      have h2 := abs_le.mp (h 2)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [← hpre, hmp.measure_preimage hSm.nullMeasurableSet]
  dsimp [S, I0, I1, I2]
  rw [Measure.volume_eq_prod, Measure.prod_prod,
    Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc, Real.volume_Icc]
  have e0 : (c 0 + L / 2) - (c 0 - L / 2) = L := by ring
  have e1 : (c 1 + L / 2) - (c 1 - L / 2) = L := by ring
  have e2 : (c 2 + L / 2) - (c 2 - L / 2) = L := by ring
  rw [e0, e1, e2, ← ENNReal.ofReal_mul hL, ← ENNReal.ofReal_mul hL]
  congr 1; ring

/-! ## Compactness and Diameter of a Unit Regular Tetrahedron -/

lemma isCompact_unitTet (v : Fin 4 → E3) : IsCompact (convexHull ℝ (Set.range v)) :=
  (Set.finite_range v).isCompact_convexHull ℝ

lemma measurableSet_unitTet (v : Fin 4 → E3) : MeasurableSet (convexHull ℝ (Set.range v)) :=
  (isCompact_unitTet v).isClosed.measurableSet

lemma dist_le_one_of_mem_unitTet {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1)
    {x y : E3} (hx : x ∈ convexHull ℝ (Set.range v)) (hy : y ∈ convexHull ℝ (Set.range v)) :
    dist x y ≤ 1 := by
  have hvy : ∀ i : Fin 4, y ∈ Metric.closedBall (v i) 1 := by
    intro i
    refine convexHull_min ?_ (convex_closedBall (v i) 1) hy
    rintro _ ⟨j, rfl⟩
    rw [Metric.mem_closedBall]
    by_cases hji : j = i
    · subst hji; simp
    · rw [hv j i hji]
  have hxy : x ∈ Metric.closedBall y 1 := by
    refine convexHull_min ?_ (convex_closedBall y 1) hx
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_comm]
    exact Metric.mem_closedBall.mp (hvy i)
  exact Metric.mem_closedBall.mp hxy

/-! ## Centroid, Outward Unit Face Normals, and Frame Identities -/

/-- Centroid `(1 / 4) • ∑ k, v k` of four vertices in `E3`. -/
noncomputable def tetCentroid (v : Fin 4 → E3) : E3 :=
  (1 / 4 : ℝ) • ∑ k : Fin 4, v k

/-- Outward unit normal to the face opposite `v i` for a unit regular tetrahedron. -/
noncomputable def tetNormal (v : Fin 4 → E3) (i : Fin 4) : E3 :=
  -(2 * √(2 / 3) : ℝ) • (v i - tetCentroid v)

/-- Signed offset of the face plane opposite `v i` (`⟪v k, tetNormal v i⟫ = tetFaceOffset v i`
for all `k ≠ i`). -/
noncomputable def tetFaceOffset (v : Fin 4 → E3) (i : Fin 4) : ℝ :=
  @inner ℝ E3 _ (tetCentroid v) (tetNormal v i) + (1 / 4 : ℝ) * √(2 / 3)

lemma sum_sub_tetCentroid (v : Fin 4 → E3) :
    (∑ i : Fin 4, (v i - tetCentroid v)) = 0 := by
  ext m
  simp [tetCentroid, Fin.sum_univ_four]

lemma sum_tetNormal (v : Fin 4 → E3) :
    (∑ i : Fin 4, tetNormal v i) = 0 := by
  unfold tetNormal
  rw [← Finset.smul_sum, sum_sub_tetCentroid, smul_zero]

private lemma inner_edges_unitTet {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1)
    {i j k : Fin 4} (hij : j ≠ i) (hik : k ≠ i) (hjk : j ≠ k) :
    @inner ℝ E3 _ (v i - v j) (v i - v k) = 1 / 2 := by
  have h1 : ‖v i - v j‖ = 1 := by rw [← dist_eq_norm, hv i j hij.symm]
  have h2 : ‖v i - v k‖ = 1 := by rw [← dist_eq_norm, hv i k hik.symm]
  have h3 : ‖(v i - v j) - (v i - v k)‖ = 1 := by
    have heq : (v i - v j) - (v i - v k) = v k - v j := by abel
    rw [heq, ← dist_eq_norm, hv k j hjk.symm]
  have hns := norm_sub_sq_real (v i - v j) (v i - v k)
  rw [h1, h2, h3] at hns
  linarith

set_option linter.unusedSimpArgs false in
lemma inner_sub_tetCentroid_self {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) (i : Fin 4) :
    @inner ℝ E3 _ (v i - tetCentroid v) (v i - tetCentroid v) = 3 / 8 := by
  have hdecomp : v i - tetCentroid v = (1 / 4 : ℝ) • ∑ k : Fin 4, (v i - v k) := by
    ext m; simp [tetCentroid, Fin.sum_univ_four]; ring
  rw [hdecomp, real_inner_smul_left, real_inner_smul_right]
  have hnorm_self : ∀ j : Fin 4, j ≠ i → @inner ℝ E3 _ (v i - v j) (v i - v j) = 1 := by
    intro j hj
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hv i j hj.symm]
    norm_num
  fin_cases i
  · simp only [fin4_mk0, Fin.sum_univ_four, sub_self, zero_add, inner_add_left, inner_add_right,
      real_inner_self_eq_norm_sq, ← dist_eq_norm,
      hv 0 1 (by decide), hv 0 2 (by decide), hv 0 3 (by decide),
      inner_edges_unitTet hv (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide),
      inner_edges_unitTet hv (i := 0) (j := 1) (k := 3) (by decide) (by decide) (by decide),
      inner_edges_unitTet hv (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide),
      inner_edges_unitTet hv (i := 0) (j := 2) (k := 3) (by decide) (by decide) (by decide),
      inner_edges_unitTet hv (i := 0) (j := 3) (k := 1) (by decide) (by decide) (by decide),
      inner_edges_unitTet hv (i := 0) (j := 3) (k := 2) (by decide) (by decide) (by decide)]
    norm_num
  · simp only [fin4_mk1, Fin.sum_univ_four, sub_self, zero_add, add_zero, inner_add_left, inner_add_right,
      real_inner_self_eq_norm_sq, ← dist_eq_norm,
      hv 1 0 (by decide), hv 1 2 (by decide), hv 1 3 (by decide),
      inner_edges_unitTet hv (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide),
      inner_edges_unitTet hv (i := 1) (j := 0) (k := 3) (by decide) (by decide) (by decide),
      inner_edges_unitTet hv (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide),
      inner_edges_unitTet hv (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide),
      inner_edges_unitTet hv (i := 1) (j := 3) (k := 0) (by decide) (by decide) (by decide),
      inner_edges_unitTet hv (i := 1) (j := 3) (k := 2) (by decide) (by decide) (by decide)]
    norm_num
  · simp only [fin4_mk2, Fin.sum_univ_four, sub_self, add_zero, inner_add_left, inner_add_right,
      real_inner_self_eq_norm_sq, ← dist_eq_norm,
      hv 2 0 (by decide), hv 2 1 (by decide), hv 2 3 (by decide),
      inner_edges_unitTet hv (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide),
      inner_edges_unitTet hv (i := 2) (j := 0) (k := 3) (by decide) (by decide) (by decide),
      inner_edges_unitTet hv (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide),
      inner_edges_unitTet hv (i := 2) (j := 1) (k := 3) (by decide) (by decide) (by decide),
      inner_edges_unitTet hv (i := 2) (j := 3) (k := 0) (by decide) (by decide) (by decide),
      inner_edges_unitTet hv (i := 2) (j := 3) (k := 1) (by decide) (by decide) (by decide)]
    norm_num
  · simp only [fin4_mk3, Fin.sum_univ_four, sub_self, add_zero, inner_add_left, inner_add_right,
      real_inner_self_eq_norm_sq, ← dist_eq_norm,
      hv 3 0 (by decide), hv 3 1 (by decide), hv 3 2 (by decide),
      inner_edges_unitTet hv (i := 3) (j := 0) (k := 1) (by decide) (by decide) (by decide),
      inner_edges_unitTet hv (i := 3) (j := 0) (k := 2) (by decide) (by decide) (by decide),
      inner_edges_unitTet hv (i := 3) (j := 1) (k := 0) (by decide) (by decide) (by decide),
      inner_edges_unitTet hv (i := 3) (j := 1) (k := 2) (by decide) (by decide) (by decide),
      inner_edges_unitTet hv (i := 3) (j := 2) (k := 0) (by decide) (by decide) (by decide),
      inner_edges_unitTet hv (i := 3) (j := 2) (k := 1) (by decide) (by decide) (by decide)]
    norm_num

lemma norm_sq_sub_tetCentroid {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) (i : Fin 4) :
    ‖v i - tetCentroid v‖ ^ 2 = 3 / 8 := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_tetCentroid_self hv]

lemma inner_sub_tetCentroid_ne {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) {i j : Fin 4} (hij : i ≠ j) :
    @inner ℝ E3 _ (v i - tetCentroid v) (v j - tetCentroid v) = -1 / 8 := by
  have hns := norm_sub_sq_real (v i - tetCentroid v) (v j - tetCentroid v)
  have hdiff : (v i - tetCentroid v) - (v j - tetCentroid v) = v i - v j := by abel
  rw [hdiff, ← dist_eq_norm, hv i j hij, norm_sq_sub_tetCentroid hv i,
    norm_sq_sub_tetCentroid hv j] at hns
  linarith

lemma norm_tetNormal {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) (i : Fin 4) :
    ‖tetNormal v i‖ = 1 := by
  have hsq : ‖tetNormal v i‖ ^ 2 = 1 := by
    rw [ ← real_inner_self_eq_norm_sq]
    unfold tetNormal
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_tetCentroid_self hv i]
    have hs : √(2 / 3 : ℝ) * √(2 / 3 : ℝ) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  nlinarith [norm_nonneg (tetNormal v i)]

lemma inner_tetNormal_ne {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) {i j : Fin 4} (hij : i ≠ j) :
    @inner ℝ E3 _ (tetNormal v i) (tetNormal v j) = -1 / 3 := by
  unfold tetNormal
  rw [real_inner_smul_left, real_inner_smul_right, inner_sub_tetCentroid_ne hv hij]
  have hs : √(2 / 3 : ℝ) * √(2 / 3 : ℝ) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith

lemma isTetrahedralPair_tetNormal {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) {i j : Fin 4} (hij : i ≠ j) :
    IsTetrahedralPair (tetNormal v i) (tetNormal v j) :=
  ⟨norm_tetNormal hv i, norm_tetNormal hv j, inner_tetNormal_ne hv hij⟩

lemma isTetrahedralTriple_tetNormal {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1)
    {i₁ i₂ i₃ : Fin 4} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    IsTetrahedralTriple (tetNormal v i₁) (tetNormal v i₂) (tetNormal v i₃) :=
  ⟨norm_tetNormal hv i₁, norm_tetNormal hv i₂, norm_tetNormal hv i₃,
    inner_tetNormal_ne hv h12, inner_tetNormal_ne hv h13, inner_tetNormal_ne hv h23⟩

lemma inner_vertex_tetNormal_ne {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) {k i : Fin 4} (hki : k ≠ i) :
    @inner ℝ E3 _ (v k) (tetNormal v i) = tetFaceOffset v i := by
  have hsplit : @inner ℝ E3 _ (v k) (tetNormal v i) =
      @inner ℝ E3 _ (tetCentroid v) (tetNormal v i) +
        @inner ℝ E3 _ (v k - tetCentroid v) (tetNormal v i) := by
    rw [← inner_add_left]; congr 1; abel
  rw [hsplit]
  unfold tetFaceOffset
  rw [show tetNormal v i = -(2 * √(2 / 3) : ℝ) • (v i - tetCentroid v) from rfl]
  rw [real_inner_smul_right, real_inner_smul_right, inner_sub_tetCentroid_ne hv hki]
  ring

lemma inner_vertex_tetNormal_self {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) (i : Fin 4) :
    @inner ℝ E3 _ (v i) (tetNormal v i) = tetFaceOffset v i - √(2 / 3) := by
  have hsplit : @inner ℝ E3 _ (v i) (tetNormal v i) =
      @inner ℝ E3 _ (tetCentroid v) (tetNormal v i) +
        @inner ℝ E3 _ (v i - tetCentroid v) (tetNormal v i) := by
    rw [← inner_add_left]; congr 1; abel
  rw [hsplit]
  unfold tetFaceOffset
  rw [show tetNormal v i = -(2 * √(2 / 3) : ℝ) • (v i - tetCentroid v) from rfl]
  rw [real_inner_smul_right, real_inner_smul_right, inner_sub_tetCentroid_self hv i]
  ring

/-! ## Parseval Identity and Exact Frame Reconstruction in `E3` -/

private lemma tetFrame_idem_inner {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) (y : E3) :
    let P := ∑ i : Fin 4, (2 * @inner ℝ E3 _ y (v i - tetCentroid v)) • (v i - tetCentroid v)
    @inner ℝ E3 _ P P = @inner ℝ E3 _ P y ∧
      @inner ℝ E3 _ P y = 2 * ∑ i : Fin 4, (@inner ℝ E3 _ y (v i - tetCentroid v)) ^ 2 := by
  intro P
  have hPy : @inner ℝ E3 _ P y = 2 * ∑ i : Fin 4, (@inner ℝ E3 _ y (v i - tetCentroid v)) ^ 2 := by
    dsimp [P]
    rw [sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_comm (v i - tetCentroid v) y]
    ring
  refine ⟨?_, hPy⟩
  have hsum0 : (∑ i : Fin 4, @inner ℝ E3 _ y (v i - tetCentroid v)) = 0 := by
    rw [← inner_sum, sum_sub_tetCentroid, inner_zero_right]
  rw [hPy]
  dsimp [P]
  rw [Fin.sum_univ_four]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_sub_tetCentroid_self hv,
    inner_sub_tetCentroid_ne hv (i := 0) (j := 1) (by decide),
    inner_sub_tetCentroid_ne hv (i := 0) (j := 2) (by decide),
    inner_sub_tetCentroid_ne hv (i := 0) (j := 3) (by decide),
    inner_sub_tetCentroid_ne hv (i := 1) (j := 0) (by decide),
    inner_sub_tetCentroid_ne hv (i := 1) (j := 2) (by decide),
    inner_sub_tetCentroid_ne hv (i := 1) (j := 3) (by decide),
    inner_sub_tetCentroid_ne hv (i := 2) (j := 0) (by decide),
    inner_sub_tetCentroid_ne hv (i := 2) (j := 1) (by decide),
    inner_sub_tetCentroid_ne hv (i := 2) (j := 3) (by decide),
    inner_sub_tetCentroid_ne hv (i := 3) (j := 0) (by decide),
    inner_sub_tetCentroid_ne hv (i := 3) (j := 1) (by decide),
    inner_sub_tetCentroid_ne hv (i := 3) (j := 2) (by decide)]
  have hsq0 : (∑ i : Fin 4, @inner ℝ E3 _ y (v i - tetCentroid v)) ^ 2 = 0 := by
    rw [hsum0]; norm_num
  rw [Fin.sum_univ_four] at hsq0 ⊢
  linear_combination -(1 / 2 : ℝ) * hsq0

lemma tetFrame_reconstruction {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) (y : E3) :
    (∑ i : Fin 4, (2 * @inner ℝ E3 _ y (v i - tetCentroid v)) • (v i - tetCentroid v)) = y := by
  let P : E3 → E3 := fun z =>
    ∑ i : Fin 4, (2 * @inner ℝ E3 _ z (v i - tetCentroid v)) • (v i - tetCentroid v)
  let e0 : E3 := vec3 1 0 0
  let e1 : E3 := vec3 0 1 0
  let e2 : E3 := vec3 0 0 1
  have he0_norm : ‖e0‖ ^ 2 = 1 := by rw [norm_sq_eq]; simp [e0]
  have he1_norm : ‖e1‖ ^ 2 = 1 := by rw [norm_sq_eq]; simp [e1]
  have he2_norm : ‖e2‖ ^ 2 = 1 := by rw [norm_sq_eq]; simp [e2]
  have htrace : @inner ℝ E3 _ (P e0) e0 + @inner ℝ E3 _ (P e1) e1 +
      @inner ℝ E3 _ (P e2) e2 = 3 := by
    rw [(tetFrame_idem_inner hv e0).2, (tetFrame_idem_inner hv e1).2,
      (tetFrame_idem_inner hv e2).2]
    have hper : ∀ i : Fin 4,
        (@inner ℝ E3 _ e0 (v i - tetCentroid v)) ^ 2 +
          (@inner ℝ E3 _ e1 (v i - tetCentroid v)) ^ 2 +
          (@inner ℝ E3 _ e2 (v i - tetCentroid v)) ^ 2 = 3 / 8 := by
      intro i
      rw [← norm_sq_sub_tetCentroid hv i, norm_sq_eq]
      simp [inner_eq, e0, e1, e2]
    have h0 := hper 0; have h1 := hper 1; have h2 := hper 2; have h3 := hper 3
    simp only [Fin.sum_univ_four]
    linarith
  have hdiff_sq : ∀ z : E3, ‖z‖ ^ 2 = 1 → ‖P z - z‖ ^ 2 = 1 - @inner ℝ E3 _ (P z) z := by
    intro z hz
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (P z), (tetFrame_idem_inner hv z).1, hz]
    ring
  have hd0 := hdiff_sq e0 he0_norm
  have hd1 := hdiff_sq e1 he1_norm
  have hd2 := hdiff_sq e2 he2_norm
  have h0_nn : 0 ≤ ‖P e0 - e0‖ ^ 2 := sq_nonneg _
  have h1_nn : 0 ≤ ‖P e1 - e1‖ ^ 2 := sq_nonneg _
  have h2_nn : 0 ≤ ‖P e2 - e2‖ ^ 2 := sq_nonneg _
  have hPe0 : P e0 = e0 := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  have hPe1 : P e1 = e1 := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  have hPe2 : P e2 = e2 := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  have hy_decomp : y = y 0 • e0 + y 1 • e1 + y 2 • e2 := by
    ext m; fin_cases m <;> simp [e0, e1, e2]
  have hP_lin : P (y 0 • e0 + y 1 • e1 + y 2 • e2) =
      y 0 • P e0 + y 1 • P e1 + y 2 • P e2 := by
    dsimp [P]
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    ext m
    simp [Fin.sum_univ_four]
    ring
  calc P y = P (y 0 • e0 + y 1 • e1 + y 2 • e2) := by rw [← hy_decomp]
    _ = y 0 • P e0 + y 1 • P e1 + y 2 • P e2 := hP_lin
    _ = y 0 • e0 + y 1 • e1 + y 2 • e2 := by rw [hPe0, hPe1, hPe2]
    _ = y := hy_decomp.symm

lemma norm_sq_eq_sum_inner_tetNormal {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) (y : E3) :
    ‖y‖ ^ 2 = (3 / 4 : ℝ) * ∑ i : Fin 4, (@inner ℝ E3 _ y (tetNormal v i)) ^ 2 := by
  have hid := tetFrame_reconstruction hv y
  have hinner := (tetFrame_idem_inner hv y).2
  rw [hid, real_inner_self_eq_norm_sq] at hinner
  rw [hinner]
  have hs : √(2 / 3 : ℝ) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hper : ∀ i : Fin 4,
      (@inner ℝ E3 _ y (tetNormal v i)) ^ 2 =
        (8 / 3 : ℝ) * (@inner ℝ E3 _ y (v i - tetCentroid v)) ^ 2 := by
    intro i
    unfold tetNormal
    rw [real_inner_smul_right]
    nlinarith [hs]
  simp_rw [hper, ← Finset.mul_sum]
  ring

/-! ## Half-Space Characterization of `convexHull ℝ (Set.range v)` and its Interior -/

theorem unitTet_eq_halfSpaces {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) :
    convexHull ℝ (Set.range v) =
      {x : E3 | ∀ i : Fin 4, @inner ℝ E3 _ x (tetNormal v i) ≤ tetFaceOffset v i} := by
  apply Subset.antisymm
  · have hconv : Convex ℝ
        {x : E3 | ∀ i : Fin 4, @inner ℝ E3 _ x (tetNormal v i) ≤ tetFaceOffset v i} := by
      intro x hx y hy a b ha hb hab i
      have hxi : @inner ℝ E3 _ x (tetNormal v i) ≤ tetFaceOffset v i := hx i
      have hyi : @inner ℝ E3 _ y (tetNormal v i) ≤ tetFaceOffset v i := hy i
      show @inner ℝ E3 _ (a • x + b • y) (tetNormal v i) ≤ tetFaceOffset v i
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      calc a * @inner ℝ E3 _ x (tetNormal v i) + b * @inner ℝ E3 _ y (tetNormal v i)
          ≤ a * tetFaceOffset v i + b * tetFaceOffset v i :=
            add_le_add (mul_le_mul_of_nonneg_left hxi ha) (mul_le_mul_of_nonneg_left hyi hb)
        _ = (a + b) * tetFaceOffset v i := by ring
        _ = tetFaceOffset v i := by rw [hab, one_mul]
    refine convexHull_min ?_ hconv
    rintro _ ⟨k, rfl⟩ i
    by_cases hki : k = i
    · subst hki
      rw [inner_vertex_tetNormal_self hv k]
      have : (0 : ℝ) < √(2 / 3) := by positivity
      linarith
    · rw [inner_vertex_tetNormal_ne hv hki]
  · intro x hx
    rw [mem_ofPred_eq] at hx
    let w : Fin 4 → ℝ := fun i =>
      (tetFaceOffset v i - @inner ℝ E3 _ x (tetNormal v i)) / √(2 / 3)
    have hsqrt_pos : (0 : ℝ) < √(2 / 3) := by positivity
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := by
      intro i _
      exact div_nonneg (sub_nonneg.mpr (hx i)) hsqrt_pos.le
    have hw_eq : ∀ i : Fin 4,
        w i = 1 / 4 + 2 * @inner ℝ E3 _ (x - tetCentroid v) (v i - tetCentroid v) := by
      intro i
      dsimp [w]
      unfold tetFaceOffset
      have hnum : @inner ℝ E3 _ (tetCentroid v) (tetNormal v i) + (1 / 4 : ℝ) * √(2 / 3) -
          @inner ℝ E3 _ x (tetNormal v i) =
          (1 / 4 + 2 * @inner ℝ E3 _ (x - tetCentroid v) (v i - tetCentroid v)) * √(2 / 3) := by
        have h1 : @inner ℝ E3 _ (tetCentroid v) (tetNormal v i) - @inner ℝ E3 _ x (tetNormal v i) =
            -@inner ℝ E3 _ (x - tetCentroid v) (tetNormal v i) := by
          rw [inner_sub_left]; ring
        have h2 : @inner ℝ E3 _ (x - tetCentroid v) (tetNormal v i) =
            -(2 * √(2 / 3)) * @inner ℝ E3 _ (x - tetCentroid v) (v i - tetCentroid v) := by
          unfold tetNormal; rw [real_inner_smul_right]
        linarith
      rw [hnum, mul_div_cancel_right₀ _ hsqrt_pos.ne']
    have hw_sum : (∑ i : Fin 4, w i) = 1 := by
      simp_rw [hw_eq]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum, sum_sub_tetCentroid,
        inner_zero_right]
      simp [Finset.sum_const]
    have hcm_mem : Finset.univ.centerMass w v ∈ convexHull ℝ (Set.range v) :=
      Finset.centerMass_mem_convexHull Finset.univ hw_nn (by linarith)
        (fun i _ => Set.mem_range_self i)
    have hcm_eq : Finset.univ.centerMass w v = x := by
      rw [Finset.centerMass_eq_of_sum_1 Finset.univ _ hw_sum]
      have hsum_v : (∑ i : Fin 4, w i • v i) =
          tetCentroid v + ∑ i : Fin 4, w i • (v i - tetCentroid v) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
        abel
      rw [hsum_v]
      simp_rw [hw_eq, add_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
        sum_sub_tetCentroid, smul_zero, zero_add, tetFrame_reconstruction hv (x - tetCentroid v)]
      abel
    rwa [hcm_eq] at hcm_mem

theorem interior_unitTet_eq_openHalfSpaces {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) :
    interior (convexHull ℝ (Set.range v)) =
      {x : E3 | ∀ i : Fin 4, @inner ℝ E3 _ x (tetNormal v i) < tetFaceOffset v i} := by
  let U : Set E3 :=
    {x : E3 | ∀ i : Fin 4, @inner ℝ E3 _ x (tetNormal v i) < tetFaceOffset v i}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ i : Fin 4, openHalfSpace (tetNormal v i) (tetFaceOffset v i) := by
      ext x; simp [U, openHalfSpace]
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_openHalfSpace _ _
  apply Subset.antisymm
  · intro x hx i
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hball⟩ := hx
    let y : E3 := x + (ε / 2) • tetNormal v i
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : y - x = (ε / 2) • tetNormal v i := by dsimp [y]; abel
      rw [this, norm_smul, norm_tetNormal hv i, Real.norm_of_nonneg (by positivity)]
      linarith
    have hy_T := hball hy_ball
    rw [unitTet_eq_halfSpaces hv, mem_ofPred_eq] at hy_T
    have hi := hy_T i
    dsimp [y] at hi
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_tetNormal hv i] at hi
    linarith
  · refine interior_maximal ?_ hU_open
    rw [unitTet_eq_halfSpaces hv]
    exact fun x hx i => (hx i).le

/-! ## Orthogonal Isometry with `stdRegularTetrahedron 1` and Exact Volume `1 / (6 * √2)` -/

private lemma tetCentroid_stdUnit : tetCentroid (stdTetrahedronVertices 1) = 0 := by
  ext m
  fin_cases m <;> simp [tetCentroid, Fin.sum_univ_four, stdTetrahedronVertices]

set_option linter.unusedSimpArgs false in
private noncomputable def unitTetLinearEquiv {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) : E3 ≃ₗᵢ[ℝ] E3 := by
  let v₀ := stdTetrahedronVertices 1
  have hv₀ : ∀ i j : Fin 4, i ≠ j → dist (v₀ i) (v₀ j) = 1 :=
    fun _ _ hij => dist_stdTetrahedronVertices zero_le_one hij
  let toFun : E3 →ₗ[ℝ] E3 :=
    ∑ i : Fin 4,
      LinearMap.toSpanSingleton ℝ E3 (v i - tetCentroid v) ∘ₗ
        ((2 : ℝ) • innerSL ℝ (v₀ i - tetCentroid v₀))
  let invFun : E3 →ₗ[ℝ] E3 :=
    ∑ i : Fin 4,
      LinearMap.toSpanSingleton ℝ E3 (v₀ i - tetCentroid v₀) ∘ₗ
        ((2 : ℝ) • innerSL ℝ (v i - tetCentroid v))
  have hto_apply : ∀ y : E3,
      toFun y = ∑ i : Fin 4,
        (2 * @inner ℝ E3 _ y (v₀ i - tetCentroid v₀)) • (v i - tetCentroid v) := by
    intro y
    simp [toFun, LinearMap.toSpanSingleton_apply, real_inner_comm, ← inner_sub_right]
  have hinv_apply : ∀ z : E3,
      invFun z = ∑ i : Fin 4,
        (2 * @inner ℝ E3 _ z (v i - tetCentroid v)) • (v₀ i - tetCentroid v₀) := by
    intro z
    simp [invFun, LinearMap.toSpanSingleton_apply, real_inner_comm, ← inner_sub_right]
  have hto_vert : ∀ k : Fin 4, toFun (v₀ k - tetCentroid v₀) = v k - tetCentroid v := by
    intro k
    rw [hto_apply]
    have hsum0 := sum_sub_tetCentroid v
    fin_cases k <;>
      (simp only [fin4_mk0, fin4_mk1, fin4_mk2, fin4_mk3, Fin.sum_univ_four,
         inner_sub_tetCentroid_self hv₀,
         inner_sub_tetCentroid_ne hv₀ (i := 0) (j := 1) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 0) (j := 2) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 0) (j := 3) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 1) (j := 0) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 1) (j := 2) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 1) (j := 3) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 2) (j := 0) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 2) (j := 1) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 2) (j := 3) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 3) (j := 0) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 3) (j := 1) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 3) (j := 2) (by decide)] at hsum0 ⊢;
       ext m;
       have hm := congrArg (fun u : E3 => u m) hsum0;
       simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
         smul_eq_mul] at hm ⊢;
       linarith)
  have hinv_vert : ∀ k : Fin 4, invFun (v k - tetCentroid v) = v₀ k - tetCentroid v₀ := by
    intro k
    rw [hinv_apply]
    have hsum0 := sum_sub_tetCentroid v₀
    fin_cases k <;>
      (simp only [fin4_mk0, fin4_mk1, fin4_mk2, fin4_mk3, Fin.sum_univ_four,
         inner_sub_tetCentroid_self hv,
         inner_sub_tetCentroid_ne hv (i := 0) (j := 1) (by decide),
         inner_sub_tetCentroid_ne hv (i := 0) (j := 2) (by decide),
         inner_sub_tetCentroid_ne hv (i := 0) (j := 3) (by decide),
         inner_sub_tetCentroid_ne hv (i := 1) (j := 0) (by decide),
         inner_sub_tetCentroid_ne hv (i := 1) (j := 2) (by decide),
         inner_sub_tetCentroid_ne hv (i := 1) (j := 3) (by decide),
         inner_sub_tetCentroid_ne hv (i := 2) (j := 0) (by decide),
         inner_sub_tetCentroid_ne hv (i := 2) (j := 1) (by decide),
         inner_sub_tetCentroid_ne hv (i := 2) (j := 3) (by decide),
         inner_sub_tetCentroid_ne hv (i := 3) (j := 0) (by decide),
         inner_sub_tetCentroid_ne hv (i := 3) (j := 1) (by decide),
         inner_sub_tetCentroid_ne hv (i := 3) (j := 2) (by decide)] at hsum0 ⊢;
       ext m;
       have hm := congrArg (fun u : E3 => u m) hsum0;
       simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
         smul_eq_mul] at hm ⊢;
       linarith)
  have hleft : ∀ y : E3, invFun (toFun y) = y := by
    intro y
    rw [hto_apply, map_sum]
    simp_rw [LinearMap.map_smul, hinv_vert]
    exact tetFrame_reconstruction hv₀ y
  have hright : ∀ z : E3, toFun (invFun z) = z := by
    intro z
    rw [hinv_apply, map_sum]
    simp_rw [LinearMap.map_smul, hto_vert]
    exact tetFrame_reconstruction hv z
  have hnorm : ∀ y : E3, ‖toFun y‖ = ‖y‖ := by
    intro y
    have hsq : ‖toFun y‖ ^ 2 = ‖y‖ ^ 2 := by
      have hid := tetFrame_reconstruction hv₀ y
      have hPy := (tetFrame_idem_inner hv₀ y).2
      rw [← real_inner_self_eq_norm_sq (toFun y), hto_apply]
      rw [hid, real_inner_self_eq_norm_sq] at hPy
      rw [hPy]
      have hsum0 : (∑ i : Fin 4, @inner ℝ E3 _ y (v₀ i - tetCentroid v₀)) = 0 := by
        rw [← inner_sum, sum_sub_tetCentroid, inner_zero_right]
      have hsq0 : (∑ i : Fin 4, @inner ℝ E3 _ y (v₀ i - tetCentroid v₀)) ^ 2 = 0 := by
        rw [hsum0]; norm_num
      simp only [Fin.sum_univ_four] at hsq0 ⊢
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        inner_sub_tetCentroid_self hv,
        inner_sub_tetCentroid_ne hv (i := 0) (j := 1) (by decide),
        inner_sub_tetCentroid_ne hv (i := 0) (j := 2) (by decide),
        inner_sub_tetCentroid_ne hv (i := 0) (j := 3) (by decide),
        inner_sub_tetCentroid_ne hv (i := 1) (j := 0) (by decide),
        inner_sub_tetCentroid_ne hv (i := 1) (j := 2) (by decide),
        inner_sub_tetCentroid_ne hv (i := 1) (j := 3) (by decide),
        inner_sub_tetCentroid_ne hv (i := 2) (j := 0) (by decide),
        inner_sub_tetCentroid_ne hv (i := 2) (j := 1) (by decide),
        inner_sub_tetCentroid_ne hv (i := 2) (j := 3) (by decide),
        inner_sub_tetCentroid_ne hv (i := 3) (j := 0) (by decide),
        inner_sub_tetCentroid_ne hv (i := 3) (j := 1) (by decide),
        inner_sub_tetCentroid_ne hv (i := 3) (j := 2) (by decide)]
      linear_combination -(1 / 2 : ℝ) * hsq0
    nlinarith [norm_nonneg (toFun y), norm_nonneg y]
  exact
    { toLinearEquiv := LinearEquiv.ofLinearMap toFun invFun
        (LinearMap.ext hright) (LinearMap.ext hleft)
      norm_map' := hnorm }

set_option linter.unusedSimpArgs false in
private lemma unitTet_eq_image_stdUnit {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) :
    convexHull ℝ (Set.range v) =
      (fun x : E3 => tetCentroid v + unitTetLinearEquiv hv x) '' stdRegularTetrahedron 1 := by
  let A := unitTetLinearEquiv hv
  let v₀ := stdTetrahedronVertices 1
  have hv₀ : ∀ i j : Fin 4, i ≠ j → dist (v₀ i) (v₀ j) = 1 :=
    fun _ _ hij => dist_stdTetrahedronVertices zero_le_one hij
  have hA_vert : ∀ k : Fin 4, tetCentroid v + A (v₀ k) = v k := by
    intro k
    have hc₀ : tetCentroid v₀ = 0 := tetCentroid_stdUnit
    have hA_apply : A (v₀ k) =
        ∑ i : Fin 4, (2 * @inner ℝ E3 _ (v₀ k - tetCentroid v₀) (v₀ i - tetCentroid v₀)) •
          (v i - tetCentroid v) := by
      rw [hc₀, sub_zero]
      simp [A, unitTetLinearEquiv, v₀, tetCentroid_stdUnit,
        LinearMap.toSpanSingleton_apply, real_inner_comm]
    rw [hA_apply]
    have hsum0 := sum_sub_tetCentroid v
    fin_cases k <;>
      (simp only [fin4_mk0, fin4_mk1, fin4_mk2, fin4_mk3, Fin.sum_univ_four,
         inner_sub_tetCentroid_self hv₀,
         inner_sub_tetCentroid_ne hv₀ (i := 0) (j := 1) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 0) (j := 2) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 0) (j := 3) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 1) (j := 0) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 1) (j := 2) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 1) (j := 3) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 2) (j := 0) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 2) (j := 1) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 2) (j := 3) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 3) (j := 0) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 3) (j := 1) (by decide),
         inner_sub_tetCentroid_ne hv₀ (i := 3) (j := 2) (by decide)] at hsum0 ⊢;
       ext m;
       have hm := congrArg (fun u : E3 => u m) hsum0;
       simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
         smul_eq_mul] at hm ⊢;
       linarith)
  let f : E3 →ᵃ[ℝ] E3 :=
    (AffineMap.const ℝ E3 (tetCentroid v)) + A.toLinearMap.toAffineMap
  have hf_eq : (fun x : E3 => tetCentroid v + A x) = f := by
    ext x m; rfl
  rw [hf_eq, stdRegularTetrahedron, f.image_convexHull, ← Set.range_comp]
  refine congrArg (convexHull ℝ) (congrArg Set.range ?_)
  funext k; rw [Function.comp_apply, ← hf_eq]; exact (hA_vert k).symm

lemma volume_interior_eq_volume_unitTet {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) :
    volume (interior (convexHull ℝ (Set.range v))) =
      volume (convexHull ℝ (Set.range v)) := by
  have hdiff_sub : convexHull ℝ (Set.range v) \ interior (convexHull ℝ (Set.range v)) ⊆
      ⋃ i : Fin 4, {x : E3 | @inner ℝ E3 _ x (tetNormal v i) = tetFaceOffset v i} := by
    intro x ⟨hxT, hxInt⟩
    rw [unitTet_eq_halfSpaces hv, mem_ofPred_eq] at hxT
    rw [interior_unitTet_eq_openHalfSpaces hv, mem_ofPred_eq] at hxInt
    push Not at hxInt
    obtain ⟨i, hi⟩ := hxInt
    exact mem_iUnion.mpr ⟨i, le_antisymm (hxT i) hi⟩
  have hdiff_zero :
      volume (convexHull ℝ (Set.range v) \ interior (convexHull ℝ (Set.range v))) = 0 := by
    refine measure_mono_null hdiff_sub ?_
    exact measure_iUnion_null fun i =>
      volume_hyperplane_eq_zero (tetNormal v i) (norm_tetNormal hv i) (tetFaceOffset v i)
  apply le_antisymm (measure_mono interior_subset)
  calc volume (convexHull ℝ (Set.range v))
      = volume (interior (convexHull ℝ (Set.range v)) ∪
          (convexHull ℝ (Set.range v) \ interior (convexHull ℝ (Set.range v)))) :=
        by rw [Set.union_sdiff_cancel interior_subset]
    _ ≤ volume (interior (convexHull ℝ (Set.range v))) +
          volume (convexHull ℝ (Set.range v) \ interior (convexHull ℝ (Set.range v))) :=
        measure_union_le _ _
    _ = volume (interior (convexHull ℝ (Set.range v))) := by rw [hdiff_zero, add_zero]

private lemma volume_interior_stdUnitTet :
    volume (interior (stdRegularTetrahedron 1)) = ENNReal.ofReal (1 / (6 * √2)) := by
  let v₀ := stdTetrahedronVertices 1
  have hv₀ : ∀ i j : Fin 4, i ≠ j → dist (v₀ i) (v₀ j) = 1 :=
    fun _ _ hij => dist_stdTetrahedronVertices zero_le_one hij
  let s : ℝ := 1 / (2 * √2)
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  let u : E3 := vec3 (1 / √2) (-(1 / √2)) 0
  let w : E3 := vec3 (1 / √2) (1 / √2) 0
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [norm_sq_eq]; dsimp [u]; field_simp [hsqrt2_pos.ne']; rw [hs2]; ring
    nlinarith [norm_nonneg u]
  have hw : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by
      rw [norm_sq_eq]; dsimp [w]; field_simp [hsqrt2_pos.ne']; rw [hs2]; ring
    nlinarith [norm_nonneg w]
  have huw : @inner ℝ E3 _ u w = 0 := by
    rw [inner_eq]; dsimp [u, w]; ring
  have hcross : crossVec3 u w = vec3 0 0 1 := by
    ext k
    fin_cases k
    · simp [crossVec3, u, w]
    · simp [crossVec3, u, w]
    · simp [crossVec3, u, w]; rw [← mul_two, ← sq, inv_pow, hs2]; norm_num
  let e := orthoCoordEquiv u w hu hw huw
  let R : Set (ℝ × (ℝ × ℝ)) :=
    {q | -s < q.1 ∧ q.1 < s ∧
      -(s - q.1) / √2 < q.2.1 ∧ q.2.1 < (s - q.1) / √2 ∧
      -(s + q.1) / √2 < q.2.2 ∧ q.2.2 < (s + q.1) / √2}
  have hR_open : IsOpen R := by
    have c1 : Continuous fun q : ℝ × (ℝ × ℝ) => q.1 := continuous_fst
    have c2 : Continuous fun q : ℝ × (ℝ × ℝ) => q.2.1 := continuous_fst.comp continuous_snd
    have c3 : Continuous fun q : ℝ × (ℝ × ℝ) => q.2.2 := continuous_snd.comp continuous_snd
    exact (isOpen_lt continuous_const c1).inter <|
      (isOpen_lt c1 continuous_const).inter <|
      (isOpen_lt (((continuous_const.sub c1).neg).div_const _) c2).inter <|
      (isOpen_lt c2 ((continuous_const.sub c1).div_const _)).inter <|
      (isOpen_lt (((continuous_const.add c1).neg).div_const _) c3).inter <|
      (isOpen_lt c3 ((continuous_const.add c1).div_const _))
  have hnorm_char : ∀ x : E3,
      x ∈ interior (stdRegularTetrahedron 1) ↔
        -x 0 - x 1 - x 2 < s ∧ -x 0 + x 1 + x 2 < s ∧
          x 0 - x 1 + x 2 < s ∧ x 0 + x 1 - x 2 < s := by
    intro x
    rw [stdRegularTetrahedron, interior_unitTet_eq_openHalfSpaces hv₀, mem_ofPred_eq]
    have hc₀ := tetCentroid_stdUnit
    have h23 : √(2 / 3 : ℝ) = √2 / √3 := Real.sqrt_div (by norm_num) 3
    have hoff : ∀ i : Fin 4, tetFaceOffset v₀ i = s / √3 := by
      intro i
      unfold tetFaceOffset
      rw [hc₀, inner_zero_left, zero_add, h23]
      dsimp [s]
      field_simp [hsqrt2_pos.ne', hsqrt3_pos.ne']
      rw [hs2]; ring
    have hn_coeff : 2 * √(2 / 3 : ℝ) * s = 1 / √3 := by
      rw [h23]; dsimp [s]
      field_simp [hsqrt2_pos.ne', hsqrt3_pos.ne']
    have hi0 : @inner ℝ E3 _ x (tetNormal v₀ 0) < tetFaceOffset v₀ 0 ↔
        -x 0 - x 1 - x 2 < s := by
      rw [hoff 0, inner_eq]
      unfold tetNormal; rw [hc₀, sub_zero]
      simp only [v₀, stdTetrahedronVertices, PiLp.smul_apply, smul_eq_mul,
        vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      have hlhs : x 0 * (-(2 * √(2 / 3)) * s) + x 1 * (-(2 * √(2 / 3)) * s) +
          x 2 * (-(2 * √(2 / 3)) * s) = (-x 0 - x 1 - x 2) / √3 := by
        calc _ = (-x 0 - x 1 - x 2) * (2 * √(2 / 3) * s) := by ring
          _ = (-x 0 - x 1 - x 2) / √3 := by rw [hn_coeff]; ring
      change x 0 * (-(2 * √(2 / 3)) * s) + x 1 * (-(2 * √(2 / 3)) * s) +
        x 2 * (-(2 * √(2 / 3)) * s) < s / √3 ↔ _
      rw [hlhs, div_lt_div_iff_of_pos_right hsqrt3_pos]
    have hi1 : @inner ℝ E3 _ x (tetNormal v₀ 1) < tetFaceOffset v₀ 1 ↔
        -x 0 + x 1 + x 2 < s := by
      rw [hoff 1, inner_eq]
      unfold tetNormal; rw [hc₀, sub_zero]
      simp only [v₀, stdTetrahedronVertices, PiLp.smul_apply, smul_eq_mul,
        vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      have hlhs : x 0 * (-(2 * √(2 / 3)) * s) + x 1 * (-(2 * √(2 / 3)) * -s) +
          x 2 * (-(2 * √(2 / 3)) * -s) = (-x 0 + x 1 + x 2) / √3 := by
        calc _ = (-x 0 + x 1 + x 2) * (2 * √(2 / 3) * s) := by ring
          _ = (-x 0 + x 1 + x 2) / √3 := by rw [hn_coeff]; ring
      change x 0 * (-(2 * √(2 / 3)) * s) + x 1 * (-(2 * √(2 / 3)) * -s) +
        x 2 * (-(2 * √(2 / 3)) * -s) < s / √3 ↔ _
      rw [hlhs, div_lt_div_iff_of_pos_right hsqrt3_pos]
    have hi2 : @inner ℝ E3 _ x (tetNormal v₀ 2) < tetFaceOffset v₀ 2 ↔
        x 0 - x 1 + x 2 < s := by
      rw [hoff 2, inner_eq]
      unfold tetNormal; rw [hc₀, sub_zero]
      simp only [v₀, stdTetrahedronVertices, PiLp.smul_apply, smul_eq_mul,
        vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      have hlhs : x 0 * (-(2 * √(2 / 3)) * -s) + x 1 * (-(2 * √(2 / 3)) * s) +
          x 2 * (-(2 * √(2 / 3)) * -s) = (x 0 - x 1 + x 2) / √3 := by
        calc _ = (x 0 - x 1 + x 2) * (2 * √(2 / 3) * s) := by ring
          _ = (x 0 - x 1 + x 2) / √3 := by rw [hn_coeff]; ring
      change x 0 * (-(2 * √(2 / 3)) * -s) + x 1 * (-(2 * √(2 / 3)) * s) +
        x 2 * (-(2 * √(2 / 3)) * -s) < s / √3 ↔ _
      rw [hlhs, div_lt_div_iff_of_pos_right hsqrt3_pos]
    have hi3 : @inner ℝ E3 _ x (tetNormal v₀ 3) < tetFaceOffset v₀ 3 ↔
        x 0 + x 1 - x 2 < s := by
      rw [hoff 3, inner_eq]
      unfold tetNormal; rw [hc₀, sub_zero]
      simp only [v₀, stdTetrahedronVertices, PiLp.smul_apply, smul_eq_mul,
        vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      have hlhs : x 0 * (-(2 * √(2 / 3)) * -s) + x 1 * (-(2 * √(2 / 3)) * -s) +
          x 2 * (-(2 * √(2 / 3)) * s) = (x 0 + x 1 - x 2) / √3 := by
        calc _ = (x 0 + x 1 - x 2) * (2 * √(2 / 3) * s) := by ring
          _ = (x 0 + x 1 - x 2) / √3 := by rw [hn_coeff]; ring
      change x 0 * (-(2 * √(2 / 3)) * -s) + x 1 * (-(2 * √(2 / 3)) * -s) +
        x 2 * (-(2 * √(2 / 3)) * s) < s / √3 ↔ _
      rw [hlhs, div_lt_div_iff_of_pos_right hsqrt3_pos]
    constructor
    · intro h
      exact ⟨hi0.mp (h 0), hi1.mp (h 1), hi2.mp (h 2), hi3.mp (h 3)⟩
    · rintro ⟨h0, h1, h2, h3⟩ i
      fin_cases i
      · exact hi0.mpr h0
      · exact hi1.mpr h1
      · exact hi2.mpr h2
      · exact hi3.mpr h3
  have hpre : e ⁻¹' R = interior (stdRegularTetrahedron 1) := by
    ext x
    rw [mem_preimage, hnorm_char]
    have hex : e x = (x 2, ((x 0 - x 1) / √2, (x 0 + x 1) / √2)) := by
      rw [orthoCoordEquiv_apply, hcross]
      simp only [inner_eq, u, w, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      ext <;> simp <;> ring
    simp only [R, mem_ofPred_eq, hex]
    rw [div_lt_div_iff_of_pos_right hsqrt2_pos, div_lt_div_iff_of_pos_right hsqrt2_pos,
      div_lt_div_iff_of_pos_right hsqrt2_pos, div_lt_div_iff_of_pos_right hsqrt2_pos]
    constructor
    · rintro ⟨_, _, ha1, ha2, hb1, hb2⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2, h3⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  rw [← hpre,
    (measurePreserving_orthoCoordEquiv u w hu hw huw).measure_preimage
      hR_open.measurableSet.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hR_open.measurableSet]
  have hfiber : ∀ z : ℝ,
      volume (Prod.mk z ⁻¹' R) =
        (Ioo (-s) s).indicator (fun z => ENNReal.ofReal (2 * (s ^ 2 - z ^ 2))) z := by
    intro z
    by_cases hz : z ∈ Ioo (-s) s
    · rw [Set.indicator_of_mem hz]
      have hrect : Prod.mk z ⁻¹' R =
          Ioo (-(s - z) / √2) ((s - z) / √2) ×ˢ Ioo (-(s + z) / √2) ((s + z) / √2) := by
        ext p; simp [R, hz.1, hz.2, and_assoc]
      rw [hrect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      have h1 : (s - z) / √2 - -(s - z) / √2 = √2 * (s - z) := by
        field_simp [hsqrt2_pos.ne']; rw [hs2]; ring
      have h2 : (s + z) / √2 - -(s + z) / √2 = √2 * (s + z) := by
        field_simp [hsqrt2_pos.ne']; rw [hs2]; ring
      rw [h1, h2, ← ENNReal.ofReal_mul (by nlinarith [hz.2, hsqrt2_pos])]
      congr 1
      calc (√2 * (s - z)) * (√2 * (s + z))
          = (√2 ^ 2) * (s ^ 2 - z ^ 2) := by ring
        _ = 2 * (s ^ 2 - z ^ 2) := by rw [hs2]
    · rw [Set.indicator_of_notMem hz]
      have hemp : Prod.mk z ⁻¹' R = ∅ := by
        ext p
        simp only [mem_preimage, R, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => hz ⟨h.1, h.2.1⟩
      rw [hemp, measure_empty]
  simp_rw [hfiber]
  rw [lintegral_indicator measurableSet_Ioo,
    lintegral_Ioo_ofReal_eq_intervalIntegral (by linarith : -s ≤ s)
      (by fun_prop) (fun z hz => by nlinarith [hz.1, hz.2])]
  congr 1
  have hint : (∫ z in (-s)..s, (2 * (s ^ 2 - z ^ 2))) = (8 / 3 : ℝ) * s ^ 3 := by
    have hfun : (fun z : ℝ => 2 * (s ^ 2 - z ^ 2)) = fun z : ℝ => (2 * s ^ 2) - 2 * z ^ 2 := by
      ext z; ring
    rw [hfun, intervalIntegral.integral_sub intervalIntegrable_const
      ((intervalIntegral.intervalIntegrable_pow 2).const_mul 2),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    simp only [smul_eq_mul]
    ring
  have hs_cube : s ^ 3 = 1 / (16 * √2) := by
    dsimp [s]
    rw [div_pow, one_pow, mul_pow]
    have h23 : (√2 : ℝ) ^ 3 = 2 * √2 := by
      calc (√2 : ℝ) ^ 3 = √2 ^ 2 * √2 := by ring
        _ = 2 * √2 := by rw [hs2]
    rw [h23]; ring
  rw [hint, hs_cube]; ring

theorem volume_unitTet {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) :
    volume (convexHull ℝ (Set.range v)) = ENNReal.ofReal (1 / (6 * √2)) := by
  have hv₀ : ∀ i j : Fin 4, i ≠ j → dist (stdTetrahedronVertices 1 i)
      (stdTetrahedronVertices 1 j) = 1 :=
    fun _ _ hij => dist_stdTetrahedronVertices zero_le_one hij
  have hstd : volume (stdRegularTetrahedron 1) = ENNReal.ofReal (1 / (6 * √2)) := by
    rw [stdRegularTetrahedron, ← volume_interior_eq_volume_unitTet hv₀]
    exact volume_interior_stdUnitTet
  rw [unitTet_eq_image_stdUnit hv]
  let A := unitTetLinearEquiv hv
  have hmp : MeasurePreserving (fun x : E3 => tetCentroid v + A x) volume volume :=
    (measurePreserving_add_left volume (tetCentroid v)).comp A.measurePreserving
  have hpre : (fun x : E3 => tetCentroid v + A x) '' stdRegularTetrahedron 1 =
      (fun y : E3 => A.symm (y - tetCentroid v)) ⁻¹' stdRegularTetrahedron 1 := by
    ext y
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      refine ⟨A.symm (y - tetCentroid v), hy, ?_⟩
      simp
  have hmp_inv : MeasurePreserving (fun y : E3 => A.symm (y - tetCentroid v)) volume volume := by
    rw [show (fun y : E3 => A.symm (y - tetCentroid v)) =
      A.symm ∘ (fun y : E3 => -tetCentroid v + y) from by ext y; simp [sub_eq_add_neg, add_comm]]
    exact A.symm.measurePreserving.comp (measurePreserving_add_left volume (-tetCentroid v))
  rw [hpre, stdRegularTetrahedron,
    hmp_inv.measure_preimage (measurableSet_unitTet (stdTetrahedronVertices 1)).nullMeasurableSet,
    ← stdRegularTetrahedron, hstd]

theorem volume_interior_unitTet {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) :
    volume (interior (convexHull ℝ (Set.range v))) = ENNReal.ofReal (1 / (6 * √2)) := by
  rw [volume_interior_eq_volume_unitTet hv, volume_unitTet hv]

theorem IsRegularTetrahedron.volume_unit {T : Set E3} (hT : IsRegularTetrahedron 1 T) :
    volume T = ENNReal.ofReal (1 / (6 * √2)) := by
  rcases hT with ⟨_, v, hv, rfl⟩
  exact volume_unitTet hv

theorem IsRegularTetrahedron.volume_interior_unit {T : Set E3} (hT : IsRegularTetrahedron 1 T) :
    volume (interior T) = ENNReal.ofReal (1 / (6 * √2)) := by
  rcases hT with ⟨_, v, hv, rfl⟩
  exact volume_interior_unitTet hv

/-! ## Vertex Cone Identification and Vertex Disjointness -/

/-- The three indices of `Fin 4` distinct from a given vertex index `l : Fin 4`. -/
def tetVertexOthers : Fin 4 → Fin 3 → Fin 4
  | 0 => ![1, 2, 3]
  | 1 => ![0, 2, 3]
  | 2 => ![0, 1, 3]
  | 3 => ![0, 1, 2]

lemma isTetrahedralTriple_tetVertexOthers {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) (l : Fin 4) :
    IsTetrahedralTriple
      (tetNormal v (tetVertexOthers l 0))
      (tetNormal v (tetVertexOthers l 1))
      (tetNormal v (tetVertexOthers l 2)) := by
  fin_cases l <;>
    exact isTetrahedralTriple_tetNormal hv (by decide) (by decide) (by decide)

theorem preimage_vertex_interior_unitTet {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) (l : Fin 4)
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ √(2 / 3)) :
    ((fun y : E3 => v l + r • y) ⁻¹' interior (convexHull ℝ (Set.range v))) ∩
        Metric.ball (0 : E3) 1 =
      openVertexCone
        (tetNormal v (tetVertexOthers l 0))
        (tetNormal v (tetVertexOthers l 1))
        (tetNormal v (tetVertexOthers l 2)) ∩ Metric.ball (0 : E3) 1 := by
  ext y
  simp only [mem_inter_iff, mem_preimage, Metric.mem_ball, dist_zero_right,
    interior_unitTet_eq_openHalfSpaces hv, mem_ofPred_eq, openVertexCone]
  refine and_congr_left fun hy_norm => ?_
  have hne : ∀ k : Fin 3, tetVertexOthers l k ≠ l := by
    intro k; fin_cases l <;> fin_cases k <;> decide
  have hother : ∀ k : Fin 3,
      @inner ℝ E3 _ (v l + r • y) (tetNormal v (tetVertexOthers l k)) <
        tetFaceOffset v (tetVertexOthers l k) ↔
      @inner ℝ E3 _ y (tetNormal v (tetVertexOthers l k)) < 0 := by
    intro k
    rw [inner_add_left, inner_vertex_tetNormal_ne hv (hne k).symm, real_inner_smul_left]
    constructor
    · intro h; by_contra hge; push Not at hge; nlinarith
    · intro h; nlinarith
  have hself : @inner ℝ E3 _ (v l + r • y) (tetNormal v l) < tetFaceOffset v l := by
    rw [inner_add_left, inner_vertex_tetNormal_self hv l, real_inner_smul_left]
    have hcs : @inner ℝ E3 _ y (tetNormal v l) ≤ ‖y‖ * ‖tetNormal v l‖ :=
      real_inner_le_norm y (tetNormal v l)
    rw [norm_tetNormal hv l, mul_one] at hcs
    nlinarith
  constructor
  · intro hall
    exact ⟨(hother 0).mp (hall _), (hother 1).mp (hall _), (hother 2).mp (hall _)⟩
  · rintro ⟨h0, h1, h2⟩ i
    have h0' := (hother 0).mpr h0
    have h1' := (hother 1).mpr h1
    have h2' := (hother 2).mpr h2
    fin_cases l <;> fin_cases i <;>
      first | exact hself | exact h0' | exact h1' | exact h2'

lemma notMem_open_of_disjoint_interior_vertex {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) (l : Fin 4)
    {U : Set E3} (hUo : IsOpen U)
    (hdisj : Disjoint (interior (convexHull ℝ (Set.range v))) U) :
    v l ∉ U := by
  intro hmem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo (v l) hmem
  let t : ℝ := min (ε / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let z : E3 := (1 - t) • v l + t • tetCentroid v
  have hz_ball : z ∈ Metric.ball (v l) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : z - v l = t • (tetCentroid v - v l) := by dsimp [z]; module
    have hnorm_cv : ‖tetCentroid v - v l‖ < 1 := by
      have hsq : ‖tetCentroid v - v l‖ ^ 2 = 3 / 8 := by
        rw [norm_sub_rev]; exact norm_sq_sub_tetCentroid hv l
      nlinarith [norm_nonneg (tetCentroid v - v l)]
    rw [hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht_le : t ≤ ε / 2 := min_le_left _ _
    nlinarith
  have hz_int : z ∈ interior (convexHull ℝ (Set.range v)) := by
    rw [interior_unitTet_eq_openHalfSpaces hv, mem_ofPred_eq]
    intro i
    dsimp [z]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    by_cases hli : l = i
    · subst hli
      rw [inner_vertex_tetNormal_self hv l]
      have hc : @inner ℝ E3 _ (tetCentroid v) (tetNormal v l) =
          tetFaceOffset v l - (1 / 4 : ℝ) * √(2 / 3) := by
        unfold tetFaceOffset; ring
      rw [hc]
      have : (0 : ℝ) < √(2 / 3) := by positivity
      nlinarith
    · rw [inner_vertex_tetNormal_ne hv hli]
      have hc : @inner ℝ E3 _ (tetCentroid v) (tetNormal v i) =
          tetFaceOffset v i - (1 / 4 : ℝ) * √(2 / 3) := by
        unfold tetFaceOffset; ring
      rw [hc]
      have : (0 : ℝ) < √(2 / 3) := by positivity
      nlinarith
  exact Set.disjoint_left.mp hdisj hz_int (hball hz_ball)

/-! ## Six Edges of a Unit Tetrahedron, Trimmed-Edge Central Wedges, and Edge Separation -/

/-- Endpoint vertex indices `(i₁, i₂)` for each of the six edges of `Fin 4`. -/
def tetEdgeEndpoints : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

/-- Complementary pair `(j₁, j₂)` of face indices containing edge `e : Fin 6`. -/
def tetEdgeDual : Fin 6 → Fin 4 × Fin 4
  | 0 => (2, 3)
  | 1 => (1, 3)
  | 2 => (1, 2)
  | 3 => (0, 3)
  | 4 => (0, 2)
  | 5 => (0, 1)

/-- Unit-speed parameterization `(1 - t) • v i₁ + t • v i₂` of edge `e : Fin 6`. -/
noncomputable def tetEdgePoint (v : Fin 4 → E3) (e : Fin 6) (t : ℝ) : E3 :=
  (1 - t) • v (tetEdgeEndpoints e).1 + t • v (tetEdgeEndpoints e).2

lemma tetEdgeEndpoints_ne (e : Fin 6) : (tetEdgeEndpoints e).1 ≠ (tetEdgeEndpoints e).2 := by
  fin_cases e <;> decide

lemma tetEdgeDual_ne (e : Fin 6) : (tetEdgeDual e).1 ≠ (tetEdgeDual e).2 := by
  fin_cases e <;> decide

lemma isTetrahedralPair_tetEdgeDual {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) (e : Fin 6) :
    IsTetrahedralPair (tetNormal v (tetEdgeDual e).1) (tetNormal v (tetEdgeDual e).2) :=
  isTetrahedralPair_tetNormal hv (tetEdgeDual_ne e)

lemma dist_tetEdgePoint_same {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1) (e : Fin 6) (t₁ t₂ : ℝ) :
    dist (tetEdgePoint v e t₁) (tetEdgePoint v e t₂) = |t₁ - t₂| := by
  rw [dist_eq_norm]
  have hdiff : tetEdgePoint v e t₁ - tetEdgePoint v e t₂ =
      (t₁ - t₂) • (v (tetEdgeEndpoints e).2 - v (tetEdgeEndpoints e).1) := by
    unfold tetEdgePoint; module
  rw [hdiff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm,
    hv _ _ (tetEdgeEndpoints_ne e).symm, mul_one]

lemma tetEdgePoint_mem_unitTet (v : Fin 4 → E3) (e : Fin 6)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tetEdgePoint v e t ∈ convexHull ℝ (Set.range v) := by
  refine (convex_convexHull ℝ (Set.range v))
    (subset_convexHull ℝ _ (Set.mem_range_self _))
    (subset_convexHull ℝ _ (Set.mem_range_self _))
    (by linarith [ht.2]) ht.1 (by ring)

lemma dist_vertex_tetEdgePoint {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1)
    (l : Fin 4) (e : Fin 6) {t : ℝ} (ht : t ∈ Icc globalEdgeTrim (1 - globalEdgeTrim)) :
    globalEdgeTrim ≤ dist (v l) (tetEdgePoint v e t) := by
  let i₁ := (tetEdgeEndpoints e).1
  let i₂ := (tetEdgeEndpoints e).2
  have hi12 : i₁ ≠ i₂ := tetEdgeEndpoints_ne e
  by_cases h1 : l = i₁
  · subst h1
    have hv_eq : v i₁ = tetEdgePoint v e 0 := by dsimp [i₁]; unfold tetEdgePoint; simp
    rw [hv_eq, dist_tetEdgePoint_same hv e 0 t, zero_sub, abs_neg,
      abs_of_nonneg (le_trans (by unfold globalEdgeTrim; norm_num) ht.1)]
    exact ht.1
  · by_cases h2 : l = i₂
    · subst h2
      have hv_eq : v i₂ = tetEdgePoint v e 1 := by dsimp [i₂]; unfold tetEdgePoint; simp
      rw [hv_eq, dist_tetEdgePoint_same hv e 1 t,
        abs_of_nonneg (by linarith [ht.2, cert_global_separations.1])]
      linarith [ht.2]
    · have hsq : globalEdgeTrim ^ 2 ≤ dist (v l) (tetEdgePoint v e t) ^ 2 := by
        rw [dist_comm, dist_eq_norm, ← real_inner_self_eq_norm_sq]
        have hdiff : tetEdgePoint v e t - v l =
            (1 - t) • (v i₁ - v l) + t • (v i₂ - v l) := by
          unfold tetEdgePoint; dsimp [i₁, i₂]; module
        rw [hdiff]
        have hn1 : @inner ℝ E3 _ (v i₁ - v l) (v i₁ - v l) = 1 := by
          rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hv i₁ l (Ne.symm h1)]; norm_num
        have hn2 : @inner ℝ E3 _ (v i₂ - v l) (v i₂ - v l) = 1 := by
          rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hv i₂ l (Ne.symm h2)]; norm_num
        have h12 : @inner ℝ E3 _ (v i₁ - v l) (v i₂ - v l) = 1 / 2 := by
          have : @inner ℝ E3 _ (v l - v i₁) (v l - v i₂) = 1 / 2 :=
            inner_edges_unitTet hv (Ne.symm h1) (Ne.symm h2) hi12
          calc @inner ℝ E3 _ (v i₁ - v l) (v i₂ - v l)
              = @inner ℝ E3 _ (-(v l - v i₁)) (-(v l - v i₂)) := by congr 1 <;> abel
            _ = 1 / 2 := by rw [inner_neg_left, inner_neg_right, neg_neg, this]
        have h21 : @inner ℝ E3 _ (v i₂ - v l) (v i₁ - v l) = 1 / 2 := by
          rw [real_inner_comm]; exact h12
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          hn1, hn2, h12, h21]
        unfold globalEdgeTrim
        nlinarith [sq_nonneg (t - 1 / 2)]
      exact (abs_le_of_sq_le_sq' hsq dist_nonneg).2

private lemma adj_edge_norm_sq_ge {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1)
    {a b c : Fin 4} (hab : b ≠ a) (hac : c ≠ a) (hbc : b ≠ c)
    {s₁ s₂ : ℝ} (hs₁ : globalEdgeTrim ≤ s₁) (hs₂ : globalEdgeTrim ≤ s₂) :
    globalEdgeTrim ^ 2 ≤ ‖((1 - s₁) • v a + s₁ • v b) - ((1 - s₂) • v a + s₂ • v c)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have hdiff : ((1 - s₁) • v a + s₁ • v b) - ((1 - s₂) • v a + s₂ • v c) =
      (-s₁) • (v a - v b) + s₂ • (v a - v c) := by module
  rw [hdiff]
  have hn1 : @inner ℝ E3 _ (v a - v b) (v a - v b) = 1 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hv a b hab.symm]; norm_num
  have hn2 : @inner ℝ E3 _ (v a - v c) (v a - v c) = 1 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hv a c hac.symm]; norm_num
  have h12 := inner_edges_unitTet hv hab hac hbc
  have h21 : @inner ℝ E3 _ (v a - v c) (v a - v b) = 1 / 2 := by rw [real_inner_comm]; exact h12
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hn1, hn2, h12, h21]
  have hd0 : 0 ≤ globalEdgeTrim := by unfold globalEdgeTrim; norm_num
  nlinarith [sq_nonneg (s₁ - s₂), mul_le_mul hs₁ hs₂ hd0 (le_trans hd0 hs₁)]

private lemma opp_edge_norm_sq_ge {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1)
    {a b c d : Fin 4} (hab : b ≠ a) (hac : c ≠ a) (had : d ≠ a)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (s₁ s₂ : ℝ) :
    globalEdgeTrim ^ 2 ≤ ‖((1 - s₁) • v a + s₁ • v b) - ((1 - s₂) • v c + s₂ • v d)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have hdiff : ((1 - s₁) • v a + s₁ • v b) - ((1 - s₂) • v c + s₂ • v d) =
      (-s₁) • (v a - v b) + (1 - s₂) • (v a - v c) + s₂ • (v a - v d) := by module
  rw [hdiff]
  have hn1 : @inner ℝ E3 _ (v a - v b) (v a - v b) = 1 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hv a b hab.symm]; norm_num
  have hn2 : @inner ℝ E3 _ (v a - v c) (v a - v c) = 1 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hv a c hac.symm]; norm_num
  have hn3 : @inner ℝ E3 _ (v a - v d) (v a - v d) = 1 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hv a d had.symm]; norm_num
  have h12 := inner_edges_unitTet hv hab hac hbc
  have h21 : @inner ℝ E3 _ (v a - v c) (v a - v b) = 1 / 2 := by rw [real_inner_comm]; exact h12
  have h13 := inner_edges_unitTet hv hab had hbd
  have h31 : @inner ℝ E3 _ (v a - v d) (v a - v b) = 1 / 2 := by rw [real_inner_comm]; exact h13
  have h23 := inner_edges_unitTet hv hac had hcd
  have h32 : @inner ℝ E3 _ (v a - v d) (v a - v c) = 1 / 2 := by rw [real_inner_comm]; exact h23
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hn1, hn2, hn3, h12, h21, h13, h31, h23, h32]
  unfold globalEdgeTrim
  nlinarith [sq_nonneg (s₁ - 1 / 2), sq_nonneg (s₂ - 1 / 2)]

theorem dist_tetEdgePoint_distinct {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1)
    {e₁ e₂ : Fin 6} (he : e₁ ≠ e₂)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc globalEdgeTrim (1 - globalEdgeTrim))
    (ht₂ : t₂ ∈ Icc globalEdgeTrim (1 - globalEdgeTrim)) :
    globalEdgeTrim ≤ dist (tetEdgePoint v e₁ t₁) (tetEdgePoint v e₂ t₂) := by
  suffices hsq : globalEdgeTrim ^ 2 ≤ dist (tetEdgePoint v e₁ t₁) (tetEdgePoint v e₂ t₂) ^ 2 by
    exact (abs_le_of_sq_le_sq' hsq dist_nonneg).2
  have hflip : ∀ (a b : Fin 4) (s : ℝ),
      (1 - s) • v a + s • v b = (1 - (1 - s)) • v b + (1 - s) • v a := by
    intro a b s; module
  have ht1_flip : globalEdgeTrim ≤ 1 - t₁ := by linarith [ht₁.2]
  have ht2_flip : globalEdgeTrim ≤ 1 - t₂ := by linarith [ht₂.2]
  rw [dist_eq_norm]
  unfold tetEdgePoint
  let a₁ := (tetEdgeEndpoints e₁).1
  let b₁ := (tetEdgeEndpoints e₁).2
  let a₂ := (tetEdgeEndpoints e₂).1
  let b₂ := (tetEdgeEndpoints e₂).2
  have hlt1 : a₁ < b₁ := by dsimp [a₁, b₁]; fin_cases e₁ <;> decide
  have hlt2 : a₂ < b₂ := by dsimp [a₂, b₂]; fin_cases e₂ <;> decide
  have hinj : a₁ = a₂ → b₁ = b₂ → e₁ = e₂ := by
    dsimp [a₁, b₁, a₂, b₂]
    fin_cases e₁ <;> fin_cases e₂ <;> decide
  change globalEdgeTrim ^ 2 ≤ ‖((1 - t₁) • v a₁ + t₁ • v b₁) - ((1 - t₂) • v a₂ + t₂ • v b₂)‖ ^ 2
  by_cases h11 : a₁ = a₂
  · have hb_ne : b₁ ≠ b₂ := fun hb => he (hinj h11 hb)
    rw [← h11]
    exact adj_edge_norm_sq_ge hv (ne_of_gt hlt1) (h11.symm ▸ ne_of_gt hlt2) hb_ne ht₁.1 ht₂.1
  · by_cases h12 : a₁ = b₂
    · rw [hflip a₂ b₂ t₂, ← h12]
      have hba : b₁ ≠ a₂ := ne_of_gt (lt_trans (h12 ▸ hlt2) hlt1)
      exact adj_edge_norm_sq_ge hv (ne_of_gt hlt1) (ne_of_lt (h12 ▸ hlt2)) hba ht₁.1 ht2_flip
    · by_cases h21 : b₁ = a₂
      · rw [hflip a₁ b₁ t₁, h21]
        have hab : a₁ ≠ b₂ := ne_of_lt (lt_trans (h21 ▸ hlt1) hlt2)
        exact adj_edge_norm_sq_ge hv (ne_of_lt (h21 ▸ hlt1)) (ne_of_gt hlt2) hab ht1_flip ht₂.1
      · by_cases h22 : b₁ = b₂
        · rw [hflip a₁ b₁ t₁, hflip a₂ b₂ t₂, ← h22]
          exact adj_edge_norm_sq_ge hv (ne_of_lt hlt1) (h22.symm ▸ ne_of_lt hlt2) h11 ht1_flip ht2_flip
        · exact opp_edge_norm_sq_ge hv (ne_of_gt hlt1) (Ne.symm h11) (Ne.symm h12)
            h21 h22 (ne_of_lt hlt2) t₁ t₂

/-! ## Central Wedge Identification Along Trimmed Edges -/

theorem interior_inter_ball_trimmedEdge {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1)
    (e : Fin 6) {t : ℝ} (ht : t ∈ Icc globalEdgeTrim (1 - globalEdgeTrim))
    {r : ℝ} (_hr0 : 0 < r) (hr : r ≤ globalWedgeRadius) :
    let p := tetEdgePoint v e t
    let j₁ := (tetEdgeDual e).1
    let j₂ := (tetEdgeDual e).2
    interior (convexHull ℝ (Set.range v)) ∩ Metric.ball p r =
      {x : E3 | @inner ℝ E3 _ (x - p) (tetNormal v j₁) < 0 ∧
        @inner ℝ E3 _ (x - p) (tetNormal v j₂) < 0} ∩ Metric.ball p r := by
  intro p j₁ j₂
  let i₁ := (tetEdgeEndpoints e).1
  let i₂ := (tetEdgeEndpoints e).2
  have hdistinct : i₁ ≠ j₁ ∧ i₂ ≠ j₁ ∧ i₁ ≠ j₂ ∧ i₂ ≠ j₂ ∧ i₁ ≠ i₂ := by
    dsimp [i₁, i₂, j₁, j₂]
    fin_cases e <;> decide
  have hp_j1 : @inner ℝ E3 _ p (tetNormal v j₁) = tetFaceOffset v j₁ := by
    dsimp [p]; unfold tetEdgePoint
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_vertex_tetNormal_ne hv hdistinct.1, inner_vertex_tetNormal_ne hv hdistinct.2.1]
    ring
  have hp_j2 : @inner ℝ E3 _ p (tetNormal v j₂) = tetFaceOffset v j₂ := by
    dsimp [p]; unfold tetEdgePoint
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_vertex_tetNormal_ne hv hdistinct.2.2.1, inner_vertex_tetNormal_ne hv hdistinct.2.2.2.1]
    ring
  have hp_i1 : @inner ℝ E3 _ p (tetNormal v i₁) ≤ tetFaceOffset v i₁ - globalWedgeRadius := by
    dsimp [p]; unfold tetEdgePoint
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_vertex_tetNormal_self hv i₁, inner_vertex_tetNormal_ne hv hdistinct.2.2.2.2.symm]
    unfold globalWedgeRadius
    have : (0 : ℝ) < √(2 / 3) := by positivity
    nlinarith [ht.2]
  have hp_i2 : @inner ℝ E3 _ p (tetNormal v i₂) ≤ tetFaceOffset v i₂ - globalWedgeRadius := by
    dsimp [p]; unfold tetEdgePoint
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_vertex_tetNormal_ne hv hdistinct.2.2.2.2, inner_vertex_tetNormal_self hv i₂]
    unfold globalWedgeRadius
    have : (0 : ℝ) < √(2 / 3) := by positivity
    nlinarith [ht.1]
  ext x
  simp only [mem_inter_iff, interior_unitTet_eq_openHalfSpaces hv, mem_ofPred_eq, Metric.mem_ball]
  refine and_congr_left fun hx_ball => ?_
  rw [dist_eq_norm] at hx_ball
  have hauto_i1 : @inner ℝ E3 _ x (tetNormal v i₁) < tetFaceOffset v i₁ := by
    have hsplit : @inner ℝ E3 _ x (tetNormal v i₁) =
        @inner ℝ E3 _ p (tetNormal v i₁) + @inner ℝ E3 _ (x - p) (tetNormal v i₁) := by
      rw [← inner_add_left]; congr 1; abel
    have hcs := real_inner_le_norm (x - p) (tetNormal v i₁)
    rw [norm_tetNormal hv i₁, mul_one] at hcs
    linarith
  have hauto_i2 : @inner ℝ E3 _ x (tetNormal v i₂) < tetFaceOffset v i₂ := by
    have hsplit : @inner ℝ E3 _ x (tetNormal v i₂) =
        @inner ℝ E3 _ p (tetNormal v i₂) + @inner ℝ E3 _ (x - p) (tetNormal v i₂) := by
      rw [← inner_add_left]; congr 1; abel
    have hcs := real_inner_le_norm (x - p) (tetNormal v i₂)
    rw [norm_tetNormal hv i₂, mul_one] at hcs
    linarith
  have hj1_iff : @inner ℝ E3 _ x (tetNormal v j₁) < tetFaceOffset v j₁ ↔
      @inner ℝ E3 _ (x - p) (tetNormal v j₁) < 0 := by
    rw [inner_sub_left, hp_j1]; constructor <;> intro h <;> linarith
  have hj2_iff : @inner ℝ E3 _ x (tetNormal v j₂) < tetFaceOffset v j₂ ↔
      @inner ℝ E3 _ (x - p) (tetNormal v j₂) < 0 := by
    rw [inner_sub_left, hp_j2]; constructor <;> intro h <;> linarith
  constructor
  · intro hall
    exact ⟨hj1_iff.mp (hall j₁), hj2_iff.mp (hall j₂)⟩
  · rintro ⟨h1, h2⟩ k
    have h1' := hj1_iff.mpr h1
    have h2' := hj2_iff.mpr h2
    dsimp [i₁, i₂, j₁, j₂] at hauto_i1 hauto_i2 h1' h2'
    fin_cases e <;> fin_cases k <;>
      first | exact hauto_i1 | exact hauto_i2 | exact h1' | exact h2'

theorem preimage_trimmedEdge_interior_unitTet {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1)
    (e : Fin 6) {t : ℝ} (ht : t ∈ Icc globalEdgeTrim (1 - globalEdgeTrim))
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ globalWedgeRadius) :
    ((fun y : E3 => tetEdgePoint v e t + r • y) ⁻¹' interior (convexHull ℝ (Set.range v))) ∩
        Metric.ball (0 : E3) 1 =
      openWedge (tetNormal v (tetEdgeDual e).1) (tetNormal v (tetEdgeDual e).2) 0 0 ∩
        Metric.ball (0 : E3) 1 := by
  have hball_eq := interior_inter_ball_trimmedEdge hv e ht hr0 hr
  ext y
  have hy_ball_iff : y ∈ Metric.ball (0 : E3) 1 ↔
      tetEdgePoint v e t + r • y ∈ Metric.ball (tetEdgePoint v e t) r := by
    simp only [Metric.mem_ball, dist_zero_right, dist_self_add_left, norm_smul,
      Real.norm_of_nonneg hr0.le]
    exact ⟨fun h => by nlinarith, fun h => by by_contra hge; push Not at hge; nlinarith⟩
  have hmem : y ∈ ((fun y : E3 => tetEdgePoint v e t + r • y) ⁻¹'
        interior (convexHull ℝ (Set.range v))) ∩ Metric.ball (0 : E3) 1 ↔
      tetEdgePoint v e t + r • y ∈
        interior (convexHull ℝ (Set.range v)) ∩ Metric.ball (tetEdgePoint v e t) r := by
    simp only [mem_inter_iff, mem_preimage]
    exact and_congr_right' hy_ball_iff
  rw [hmem, hball_eq]
  simp only [mem_inter_iff, mem_ofPred_eq, ← hy_ball_iff, openWedge, add_sub_cancel_left,
    real_inner_smul_left]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by by_contra hge; push Not at hge; nlinarith,
      by by_contra hge; push Not at hge; nlinarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩

lemma notMem_open_of_disjoint_interior_trimmedEdge {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1)
    (e : Fin 6) {t : ℝ} (ht : t ∈ Icc globalEdgeTrim (1 - globalEdgeTrim))
    {U : Set E3} (hUo : IsOpen U)
    (hdisj : Disjoint (interior (convexHull ℝ (Set.range v))) U) :
    tetEdgePoint v e t ∉ U := by
  let p := tetEdgePoint v e t
  intro hmem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo p hmem
  have hR_pos : 0 < globalWedgeRadius := by
    have := globalWedgeRadius_ge_rat; linarith
  let r := min (ε / 2) globalWedgeRadius
  have hr_pos : 0 < r := lt_min (by linarith) hR_pos
  have hr_le : r ≤ globalWedgeRadius := min_le_right _ _
  have hr_lt_eps : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let j₁ := (tetEdgeDual e).1
  let j₂ := (tetEdgeDual e).2
  have hpair : IsTetrahedralPair (tetNormal v j₁) (tetNormal v j₂) :=
    isTetrahedralPair_tetEdgeDual hv e
  let u₀ := wedgeBisectorU0 (tetNormal v j₁) (tetNormal v j₂)
  let z : E3 := p + (r / 2) • u₀
  have hz_r : z ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, norm_wedgeBisectorU0 hpair,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hz_w : z ∈ {x : E3 | @inner ℝ E3 _ (x - p) (tetNormal v j₁) < 0 ∧
      @inner ℝ E3 _ (x - p) (tetNormal v j₂) < 0} := by
    have hdiff : z - p = (r / 2) • u₀ := by dsimp [z]; abel
    simp only [mem_ofPred_eq, hdiff, real_inner_smul_left]
    have hu00 : @inner ℝ E3 _ u₀ u₀ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_wedgeBisectorU0 hpair]; norm_num
    have hu01 : @inner ℝ E3 _ (wedgeBisectorU1 (tetNormal v j₁) (tetNormal v j₂)) u₀ = 0 := by
      rw [real_inner_comm]; exact inner_wedgeBisector hpair
    have hn1 : @inner ℝ E3 _ u₀ (tetNormal v j₁) = -(1 / √3) := by
      rw [inner_wedge_n1 (tetNormal v j₁) (tetNormal v j₂) u₀, hu00, hu01]; ring
    have hn2 : @inner ℝ E3 _ u₀ (tetNormal v j₂) = -(1 / √3) := by
      rw [inner_wedge_n2 (tetNormal v j₁) (tetNormal v j₂) u₀, hu00, hu01]; ring
    rw [hn1, hn2]
    have hs3 : (0 : ℝ) < 1 / √3 := by positivity
    exact ⟨by nlinarith, by nlinarith⟩
  have hz_int : z ∈ interior (convexHull ℝ (Set.range v)) := by
    have : z ∈ interior (convexHull ℝ (Set.range v)) ∩ Metric.ball p r := by
      rw [interior_inter_ball_trimmedEdge hv e ht hr_pos hr_le]
      exact ⟨hz_w, hz_r⟩
    exact this.1
  have hz_eps : z ∈ Metric.ball p ε := Metric.ball_subset_ball hr_lt_eps.le hz_r
  exact Set.disjoint_left.mp hdisj hz_int (hball hz_eps)

/-! ## Shifted Trimmed-Edge Wedge Lower Bound for Vertex and Overlap Counting -/

theorem exists_shifted_trimmedEdge_wedge {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1)
    (e : Fin 6) {t : ℝ} (ht : t ∈ Icc globalEdgeTrim (1 - globalEdgeTrim))
    (q : E3) {r₀ : ℝ} (hr₀ : 0 < r₀) (h2r₀ : 2 * r₀ < globalWedgeRadius)
    (hdist : dist q (tetEdgePoint v e t) < r₀) :
    ∃ W : Set E3,
      IsOpen W ∧
      W ∩ Metric.ball (0 : E3) 1 =
        ((fun y : E3 => q + (globalWedgeRadius - r₀) • y) ⁻¹'
          interior (convexHull ℝ (Set.range v))) ∩ Metric.ball (0 : E3) 1 ∧
      wedgeSurfaceLower (r₀ / (globalWedgeRadius - r₀)) ≤ coneFraction W := by
  let p := tetEdgePoint v e t
  let R := globalWedgeRadius - r₀
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hR_le : R ≤ globalWedgeRadius := by dsimp [R]; linarith
  let j₁ := (tetEdgeDual e).1
  let j₂ := (tetEdgeDual e).2
  have hpair : IsTetrahedralPair (tetNormal v j₁) (tetNormal v j₂) :=
    isTetrahedralPair_tetEdgeDual hv e
  let a₁ := @inner ℝ E3 _ (p - q) (tetNormal v j₁) / R
  let a₂ := @inner ℝ E3 _ (p - q) (tetNormal v j₂) / R
  let W := openWedge (tetNormal v j₁) (tetNormal v j₂) a₁ a₂
  refine ⟨W, isOpen_openWedge _ _ _ _, ?_, ?_⟩
  · have hball_sub : Metric.ball q R ⊆ Metric.ball p globalWedgeRadius := by
      intro x hx
      rw [Metric.mem_ball] at hx ⊢
      have := dist_triangle x q p
      have hdqp : dist q p < r₀ := hdist
      dsimp [R] at hx
      linarith
    have htrim := interior_inter_ball_trimmedEdge hv e ht
      (by linarith : 0 < globalWedgeRadius) le_rfl
    ext y
    simp only [mem_inter_iff, mem_preimage, Metric.mem_ball, dist_zero_right]
    refine and_congr_left fun hy => ?_
    have hxy_q : q + R • y ∈ Metric.ball q R := by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hR_pos.le]
      nlinarith
    have hxy_p : q + R • y ∈ Metric.ball p globalWedgeRadius := hball_sub hxy_q
    have hiff : q + R • y ∈ interior (convexHull ℝ (Set.range v)) ↔
        q + R • y ∈ interior (convexHull ℝ (Set.range v)) ∩ Metric.ball p globalWedgeRadius :=
      ⟨fun h => ⟨h, hxy_p⟩, fun h => h.1⟩
    rw [hiff, htrim]
    dsimp [W]
    simp only [openWedge, mem_inter_iff, mem_ofPred_eq]
    have hlin : ∀ n : E3,
        @inner ℝ E3 _ (q + R • y - p) n < 0 ↔
          @inner ℝ E3 _ y n < @inner ℝ E3 _ (p - q) n / R := by
      intro n
      have hsub : q + R • y - p = R • y - (p - q) := by abel
      rw [hsub, inner_sub_left, real_inner_smul_left, lt_div_iff₀ hR_pos, mul_comm]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨(hlin _).mpr h1, (hlin _).mpr h2⟩, hxy_p⟩,
      fun ⟨⟨h1, h2⟩, _⟩ => ⟨(hlin _).mp h1, (hlin _).mp h2⟩⟩
  · apply wedgeSurfaceLower_le_coneFraction_openWedge hpair a₁ a₂ (div_pos hr₀ hR_pos).le
    let u₀ := wedgeBisectorU0 (tetNormal v j₁) (tetNormal v j₂)
    let δ : ℝ := (r₀ - dist q p) / (2 * R)
    have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
    let y : E3 := R⁻¹ • (p - q) + δ • u₀
    refine ⟨y, ?_, ?_⟩
    · simp only [openWedge, mem_ofPred_eq]
      have hy_lin : ∀ n : E3,
          @inner ℝ E3 _ y n = @inner ℝ E3 _ (p - q) n / R + δ * @inner ℝ E3 _ u₀ n := by
        intro n
        dsimp [y]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, div_eq_inv_mul]
      rw [hy_lin, hy_lin]
      have hu00 : @inner ℝ E3 _ u₀ u₀ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_wedgeBisectorU0 hpair]; norm_num
      have hu01 : @inner ℝ E3 _ (wedgeBisectorU1 (tetNormal v j₁) (tetNormal v j₂)) u₀ = 0 := by
        rw [real_inner_comm]; exact inner_wedgeBisector hpair
      have hn1 : @inner ℝ E3 _ u₀ (tetNormal v j₁) = -(1 / √3) := by
        rw [inner_wedge_n1 (tetNormal v j₁) (tetNormal v j₂) u₀, hu00, hu01]; ring
      have hn2 : @inner ℝ E3 _ u₀ (tetNormal v j₂) = -(1 / √3) := by
        rw [inner_wedge_n2 (tetNormal v j₁) (tetNormal v j₂) u₀, hu00, hu01]; ring
      rw [hn1, hn2]
      have hs3 : (0 : ℝ) < 1 / √3 := by positivity
      exact ⟨by dsimp [a₁]; nlinarith, by dsimp [a₂]; nlinarith⟩
    · rw [Metric.mem_ball, dist_zero_right]
      have htri := norm_add_le (R⁻¹ • (p - q)) (δ • u₀)
      rw [norm_smul, norm_smul, norm_wedgeBisectorU0 hpair, mul_one,
        Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
        Real.norm_of_nonneg hδ_pos.le, ← dist_eq_norm, dist_comm p q] at htri
      have hsum : R⁻¹ * dist q p + δ < r₀ / R := by
        dsimp [δ]
        field_simp [hR_pos.ne']
        linarith
      linarith

/-! ## Three-Plane Vertex Exclusion and `LocalSlot` Classification at Good Edge Points -/

private lemma quadratic_three_plane_bound {a b c u : ℝ}
    (ha0 : 0 ≤ a) (ha : a < u) (hb1 : -u < b) (hb2 : b < u)
    (hc1 : -u < c) (hc2 : c < u) (hsum : a + b + c < u) :
    a ^ 2 + b ^ 2 + c ^ 2 + (a + b + c) ^ 2 < 6 * u ^ 2 := by
  have hu : 0 < u := by linarith
  by_cases hs : 0 ≤ a + b + c
  · have h1 : a ^ 2 < u ^ 2 := by nlinarith
    have h2 : b ^ 2 < u ^ 2 := by nlinarith
    have h3 : c ^ 2 < u ^ 2 := by nlinarith
    have h4 : (a + b + c) ^ 2 < u ^ 2 := by nlinarith
    nlinarith
  · push Not at hs
    have hid : a ^ 2 + b ^ 2 + c ^ 2 + (a + b + c) ^ 2 =
        b ^ 2 + c ^ 2 + (b + c) ^ 2 + 2 * a * (a + b + c) := by ring
    have h1 : b ^ 2 < u ^ 2 := by nlinarith
    have h2 : c ^ 2 < u ^ 2 := by nlinarith
    have hbc_lo : -2 * u < b + c := by linarith
    have hbc_hi : b + c < 0 := by linarith
    have h3 : (b + c) ^ 2 < 4 * u ^ 2 := by nlinarith
    have h4 : 2 * a * (a + b + c) ≤ 0 := by nlinarith
    linarith

/-- **Three-Plane Vertex Exclusion Lemma**: If `p ∉ interior T`, `3 * u ≤ √(2 / 3)`,
`Metric.ball p u` meets `interior T`, and for some vertex index `l : Fin 4` the ball
`Metric.ball p u` fails to be contained in each of the three open half-spaces incident to `v l`,
then `dist p (v l) < 3 * u / √2`. -/
theorem dist_vertex_lt_of_three_active_planes {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1)
    {p : E3} {u : ℝ} (hu : 0 < u) (hu3 : 3 * u ≤ √(2 / 3))
    (hp_out : p ∉ interior (convexHull ℝ (Set.range v)))
    (hne : (interior (convexHull ℝ (Set.range v)) ∩ Metric.ball p u).Nonempty)
    (l : Fin 4)
    (hact : ∀ i : Fin 4, i ≠ l →
      ¬ (Metric.ball p u ⊆ {x : E3 | @inner ℝ E3 _ x (tetNormal v i) < tetFaceOffset v i})) :
    dist p (v l) < 3 * u / √2 := by
  obtain ⟨y, hy_int, hy_ball⟩ := hne
  rw [interior_unitTet_eq_openHalfSpaces hv, mem_ofPred_eq] at hy_int hp_out
  rw [Metric.mem_ball, dist_eq_norm] at hy_ball
  let i₀ := tetVertexOthers l 0
  let i₁ := tetVertexOthers l 1
  let i₂ := tetVertexOthers l 2
  have hne_l : i₀ ≠ l ∧ i₁ ≠ l ∧ i₂ ≠ l := by
    dsimp [i₀, i₁, i₂]; fin_cases l <;> decide
  let h : Fin 4 → ℝ := fun i => @inner ℝ E3 _ (p - v l) (tetNormal v i)
  have hh_lo : ∀ i : Fin 4, i ≠ l → -u < h i := by
    intro i hil
    have hnot := hact i hil
    rw [Set.not_subset] at hnot
    obtain ⟨z, hz_ball, hz_not⟩ := hnot
    rw [mem_ofPred_eq, not_lt] at hz_not
    rw [Metric.mem_ball, dist_eq_norm] at hz_ball
    have hzl : 0 ≤ @inner ℝ E3 _ (z - v l) (tetNormal v i) := by
      rw [inner_sub_left, inner_vertex_tetNormal_ne hv hil.symm]
      linarith
    have hsplit : @inner ℝ E3 _ (z - v l) (tetNormal v i) =
        h i + @inner ℝ E3 _ (z - p) (tetNormal v i) := by
      dsimp [h]; rw [← inner_add_left]; congr 1; abel
    have hcs := real_inner_le_norm (z - p) (tetNormal v i)
    rw [norm_tetNormal hv i, mul_one] at hcs
    linarith
  have hh_hi : ∀ i : Fin 4, i ≠ l → h i < u := by
    intro i hil
    have hyl : @inner ℝ E3 _ (y - v l) (tetNormal v i) < 0 := by
      rw [inner_sub_left, inner_vertex_tetNormal_ne hv hil.symm]
      linarith [hy_int i]
    have hsplit : h i = @inner ℝ E3 _ (y - v l) (tetNormal v i) +
        @inner ℝ E3 _ (p - y) (tetNormal v i) := by
      dsimp [h]; rw [← inner_add_left]; congr 1; abel
    have hcs := real_inner_le_norm (p - y) (tetNormal v i)
    rw [norm_tetNormal hv i, mul_one, norm_sub_rev] at hcs
    linarith
  have hsum_zero : h i₀ + h i₁ + h i₂ + h l = 0 := by
    have hsum4 : (∑ i : Fin 4, h i) = 0 := by
      dsimp [h]; rw [← inner_sum, sum_tetNormal, inner_zero_right]
    fin_cases l <;>
      (dsimp [i₀, i₁, i₂, tetVertexOthers]; rw [Fin.sum_univ_four] at hsum4; linarith)
  have hsum_lt_u : h i₀ + h i₁ + h i₂ < u := by
    have hy0 : @inner ℝ E3 _ (y - v l) (tetNormal v i₀) < 0 := by
      rw [inner_sub_left, inner_vertex_tetNormal_ne hv hne_l.1.symm]; linarith [hy_int i₀]
    have hy1 : @inner ℝ E3 _ (y - v l) (tetNormal v i₁) < 0 := by
      rw [inner_sub_left, inner_vertex_tetNormal_ne hv hne_l.2.1.symm]; linarith [hy_int i₁]
    have hy2 : @inner ℝ E3 _ (y - v l) (tetNormal v i₂) < 0 := by
      rw [inner_sub_left, inner_vertex_tetNormal_ne hv hne_l.2.2.symm]; linarith [hy_int i₂]
    have hsum_n : tetNormal v i₀ + tetNormal v i₁ + tetNormal v i₂ = -tetNormal v l := by
      have hs := sum_tetNormal v
      ext m
      have hsm := congrArg (fun z : E3 => z m) hs
      fin_cases l <;>
        (dsimp [i₀, i₁, i₂, tetVertexOthers];
         rw [Fin.sum_univ_four] at hsm;
         simp only [PiLp.add_apply, PiLp.zero_apply] at hsm;
         linarith)
    have hdecomp : h i₀ + h i₁ + h i₂ =
        (@inner ℝ E3 _ (y - v l) (tetNormal v i₀) +
          @inner ℝ E3 _ (y - v l) (tetNormal v i₁) +
          @inner ℝ E3 _ (y - v l) (tetNormal v i₂)) +
        @inner ℝ E3 _ (p - y) (-tetNormal v l) := by
      dsimp [h]
      rw [← hsum_n, inner_add_right, inner_add_right]
      have e0 : p - v l = (y - v l) + (p - y) := by abel
      rw [e0, inner_add_left, inner_add_left, inner_add_left]
      ring
    have hcs := real_inner_le_norm (p - y) (-tetNormal v l)
    rw [norm_neg, norm_tetNormal hv l, mul_one, norm_sub_rev] at hcs
    linarith
  have hnonneg_one : 0 ≤ h i₀ ∨ 0 ≤ h i₁ ∨ 0 ≤ h i₂ := by
    by_contra hneg
    push Not at hneg
    apply hp_out
    intro i
    by_cases hil : i = l
    · subst hil
      have hpl : @inner ℝ E3 _ p (tetNormal v i) = tetFaceOffset v i - √(2 / 3) + h i := by
        dsimp [h]; rw [inner_sub_left, inner_vertex_tetNormal_self hv i]; ring
      have hhi0 := hh_lo i₀ hne_l.1
      have hhi1 := hh_lo i₁ hne_l.2.1
      have hhi2 := hh_lo i₂ hne_l.2.2
      linarith
    · have hpi : @inner ℝ E3 _ p (tetNormal v i) = tetFaceOffset v i + h i := by
        dsimp [h]; rw [inner_sub_left, inner_vertex_tetNormal_ne hv (Ne.symm hil)]; ring
      fin_cases l <;> fin_cases i <;>
        simp only [fin4_mk0, fin4_mk1, fin4_mk2, fin4_mk3] at hil hpi hneg ⊢ <;>
        first
        | exact absurd trivial hil
        | (dsimp [i₀, i₁, i₂, tetVertexOthers] at hneg; linarith [hneg.1, hneg.2.1, hneg.2.2])
  have hquad : h i₀ ^ 2 + h i₁ ^ 2 + h i₂ ^ 2 + (h i₀ + h i₁ + h i₂) ^ 2 < 6 * u ^ 2 := by
    rcases hnonneg_one with h0 | h1 | h2
    · exact quadratic_three_plane_bound h0 (hh_hi i₀ hne_l.1)
        (hh_lo i₁ hne_l.2.1) (hh_hi i₁ hne_l.2.1)
        (hh_lo i₂ hne_l.2.2) (hh_hi i₂ hne_l.2.2) hsum_lt_u
    · have := quadratic_three_plane_bound h1 (hh_hi i₁ hne_l.2.1)
        (hh_lo i₀ hne_l.1) (hh_hi i₀ hne_l.1)
        (hh_lo i₂ hne_l.2.2) (hh_hi i₂ hne_l.2.2) (by linarith)
      linarith [show h i₀ ^ 2 + h i₁ ^ 2 + h i₂ ^ 2 + (h i₀ + h i₁ + h i₂) ^ 2 =
        h i₁ ^ 2 + h i₀ ^ 2 + h i₂ ^ 2 + (h i₁ + h i₀ + h i₂) ^ 2 by ring]
    · have := quadratic_three_plane_bound h2 (hh_hi i₂ hne_l.2.2)
        (hh_lo i₀ hne_l.1) (hh_hi i₀ hne_l.1)
        (hh_lo i₁ hne_l.2.1) (hh_hi i₁ hne_l.2.1) (by linarith)
      linarith [show h i₀ ^ 2 + h i₁ ^ 2 + h i₂ ^ 2 + (h i₀ + h i₁ + h i₂) ^ 2 =
        h i₂ ^ 2 + h i₀ ^ 2 + h i₁ ^ 2 + (h i₂ + h i₀ + h i₁) ^ 2 by ring]
  have hnorm_sq : dist p (v l) ^ 2 < (3 * u / √2) ^ 2 := by
    rw [dist_eq_norm, norm_sq_eq_sum_inner_tetNormal hv (p - v l)]
    have hsum_sq : (∑ i : Fin 4, (@inner ℝ E3 _ (p - v l) (tetNormal v i)) ^ 2) =
        h i₀ ^ 2 + h i₁ ^ 2 + h i₂ ^ 2 + (h i₀ + h i₁ + h i₂) ^ 2 := by
      have hhl : h l = -(h i₀ + h i₁ + h i₂) := by linarith
      change (∑ i : Fin 4, h i ^ 2) = _
      fin_cases l <;>
        (dsimp [i₀, i₁, i₂, tetVertexOthers] at hhl ⊢;
         rw [Fin.sum_univ_four, hhl]; ring)
    rw [hsum_sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hrhs_pos : 0 < 3 * u / √2 := by positivity
  exact (abs_lt_of_sq_lt_sq' hnorm_sq hrhs_pos.le).2

/-- **`LocalSlot` Classification at a Good Point**: If `p ∉ interior T`, `0 < u`,
`3 * u ≤ √(2 / 3)`, and `p` is at distance `≥ 3 * u / √2` from all four vertices of `T`, then
the rescaled trace `((fun y => p + u • y) ⁻¹' interior T) ∩ Metric.ball 0 1` coincides with
`S.toSet ∩ Metric.ball 0 1` for some `S : LocalSlot`. -/
theorem exists_localSlot_of_not_near_vertices {v : Fin 4 → E3}
    (hv : ∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = 1)
    {p : E3} {u : ℝ} (hu : 0 < u) (hu3 : 3 * u ≤ √(2 / 3))
    (hp_out : p ∉ interior (convexHull ℝ (Set.range v)))
    (hgood : ∀ l : Fin 4, 3 * u / √2 ≤ dist p (v l)) :
    ∃ S : LocalSlot,
      S.toSet ∩ Metric.ball (0 : E3) 1 =
        ((fun y : E3 => p + u • y) ⁻¹' interior (convexHull ℝ (Set.range v))) ∩
          Metric.ball (0 : E3) 1 := by
  classical
  let T := convexHull ℝ (Set.range v)
  by_cases hne : (interior T ∩ Metric.ball p u).Nonempty
  · let Active : Finset (Fin 4) := Finset.univ.filter fun i : Fin 4 =>
      ¬ (Metric.ball p u ⊆ {x : E3 | @inner ℝ E3 _ x (tetNormal v i) < tetFaceOffset v i})
    have hcard_le2 : Active.card ≤ 2 := by
      by_contra hgt
      push Not at hgt
      have hcomp_le1 : (Finset.univ \ Active).card ≤ 1 := by
        have hle4 : Active.card ≤ 4 := (Finset.card_le_univ Active).trans (by simp)
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      have hex_l : ∃ l : Fin 4, ∀ i : Fin 4, i ≠ l → i ∈ Active := by
        by_cases hne_c : (Finset.univ \ Active).Nonempty
        · obtain ⟨l, hl⟩ := hne_c
          refine ⟨l, fun i hil => ?_⟩
          by_contra hiA
          have hi_c : i ∈ Finset.univ \ Active := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiA⟩
          exact hil (Finset.card_le_one.mp hcomp_le1 i hi_c l hl)
        · rw [Finset.not_nonempty_iff_eq_empty] at hne_c
          refine ⟨0, fun i _ => ?_⟩
          by_contra hiA
          have : i ∈ Finset.univ \ Active := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiA⟩
          rw [hne_c] at this
          exact Finset.notMem_empty i this
      obtain ⟨l, hlA⟩ := hex_l
      have hlt := dist_vertex_lt_of_three_active_planes hv hu hu3 hp_out hne l
        (fun i hil => (Finset.mem_filter.mp (hlA i hil)).2)
      linarith [hgood l]
    have hActive_ne : Active.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hp_out
      rw [interior_unitTet_eq_openHalfSpaces hv, mem_ofPred_eq]
      intro i
      have hi_not : i ∉ Active := by simp [hemp]
      simp only [Active, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi_not
      exact hi_not (Metric.mem_ball_self hu)
    obtain ⟨i₁, hi₁⟩ := hActive_ne
    have hex_pair : ∃ i₂ : Fin 4, i₁ ≠ i₂ ∧ ∀ k : Fin 4, k ≠ i₁ → k ≠ i₂ → k ∉ Active := by
      by_cases h2 : (Active.erase i₁).Nonempty
      · obtain ⟨i₂, hi₂⟩ := h2
        have hi12 : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂).1.symm
        have herase_le1 : (Active.erase i₁).card ≤ 1 := by
          rw [Finset.card_erase_of_mem hi₁]; omega
        refine ⟨i₂, hi12, fun k hk1 hk2 hkA => ?_⟩
        have hk_er : k ∈ Active.erase i₁ := Finset.mem_erase.mpr ⟨hk1, hkA⟩
        exact hk2 (Finset.card_le_one.mp herase_le1 k hk_er i₂ hi₂)
      · rw [Finset.not_nonempty_iff_eq_empty] at h2
        let i₂ : Fin 4 := if i₁ = 0 then 1 else 0
        have hi12 : i₁ ≠ i₂ := by fin_cases i₁ <;> decide
        refine ⟨i₂, hi12, fun k hk1 _ hkA => ?_⟩
        have : k ∈ Active.erase i₁ := Finset.mem_erase.mpr ⟨hk1, hkA⟩
        rw [h2] at this
        exact Finset.notMem_empty k this
    obtain ⟨i₂, hi12, hrest⟩ := hex_pair
    let a₁ := (tetFaceOffset v i₁ - @inner ℝ E3 _ p (tetNormal v i₁)) / u
    let a₂ := (tetFaceOffset v i₂ - @inner ℝ E3 _ p (tetNormal v i₂)) / u
    refine ⟨LocalSlot.wedge (tetNormal v i₁) (tetNormal v i₂)
      (isTetrahedralPair_tetNormal hv hi12) a₁ a₂, ?_⟩
    ext y
    simp only [LocalSlot.toSet, openWedge, mem_inter_iff, mem_ofPred_eq, mem_preimage,
      Metric.mem_ball, dist_zero_right, interior_unitTet_eq_openHalfSpaces hv]
    refine and_congr_left fun hy_norm => ?_
    have hy_ball : p + u • y ∈ Metric.ball p u := by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hu.le]
      nlinarith
    have hlin : ∀ i : Fin 4,
        @inner ℝ E3 _ y (tetNormal v i) <
          (tetFaceOffset v i - @inner ℝ E3 _ p (tetNormal v i)) / u ↔
        @inner ℝ E3 _ (p + u • y) (tetNormal v i) < tetFaceOffset v i := by
      intro i
      rw [lt_div_iff₀ hu, inner_add_left, real_inner_smul_left, mul_comm]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    constructor
    · rintro ⟨h1, h2⟩ k
      by_cases hk1 : k = i₁
      · subst hk1; exact (hlin k).mp h1
      · by_cases hk2 : k = i₂
        · subst hk2; exact (hlin k).mp h2
        · have hk_notA := hrest k hk1 hk2
          simp only [Active, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk_notA
          exact hk_notA hy_ball
    · intro hall
      exact ⟨(hlin i₁).mpr (hall i₁), (hlin i₂).mpr (hall i₂)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨LocalSlot.empty, ?_⟩
    ext y
    simp only [LocalSlot.toSet, empty_inter, mem_empty_iff_false, false_iff, mem_inter_iff,
      mem_preimage, Metric.mem_ball, dist_zero_right, not_and]
    intro hyT hy_norm
    have hy_ball : p + u • y ∈ Metric.ball p u := by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hu.le]
      nlinarith
    have : p + u • y ∈ interior T ∩ Metric.ball p u := ⟨hyT, hy_ball⟩
    rw [hne] at this
    exact this

end TruthMines.Results.TetrahedronPackingDensity
