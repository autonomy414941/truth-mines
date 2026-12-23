module

public import TruthMines.Core.Geometry.Lorentzian.ChartIndex
public import TruthMines.Core.Geometry.Lorentzian.LeviCivitaChart
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.Algebra
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Coordinate-chart metric density, vector components, and divergence

For a smooth nondegenerate metric `g : PseudoRiemannianMetric I M` on a manifold modeled on
`EuclideanSpace ℝ (Fin n)` (with or without boundary), this module defines the coordinate Gram
matrix (bridged directly to `ChartMetricGram.gram`), the volume density `√|det g|`, coordinate
components of tangent fields, and the coordinate divergence
`div_g(X) = (√|det g|)⁻¹ ∑ i, ∂ᵢ (√|det g| Xⁱ)`. It proves smoothness/continuity, transformation
laws under arbitrary (possibly orientation-reversing) smooth chart transitions, and the Leibniz
product rule.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Bundle Filter Matrix
open scoped BigOperators ContDiff Manifold Topology

namespace TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

variable {n : ℕ} {H M : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "Euc" => EuclideanSpace ℝ (Fin n)

/-- Coordinate transition map `φ₂ ∘ φ₁⁻¹` between two extended charts. -/
def chartTransition (I : ModelWithCorners ℝ Euc H)
    (e₁ e₂ : OpenPartialHomeomorph M H) : Euc → Euc :=
  (e₂.extend I) ∘ (e₁.extend I).symm

/-- Overlap domain of `chartTransition I e₁ e₂` in the target of `e₁.extend I`. -/
def chartOverlap (I : ModelWithCorners ℝ Euc H)
    (e₁ e₂ : OpenPartialHomeomorph M H) : Set Euc :=
  (e₁.extend I).target ∩ (e₁.extend I).symm ⁻¹' (e₂.extend I).source

omit [ChartedSpace H M] [IsManifold I ∞ M] in
lemma mem_extend_target_iff (e : OpenPartialHomeomorph M H) {y : Euc} :
    y ∈ (e.extend I).target ↔ y ∈ range I ∧ I.symm y ∈ e.target := by
  rw [e.extend_target, mem_inter_iff, mem_preimage, and_comm]

omit [ChartedSpace H M] [IsManifold I ∞ M] in
lemma extend_target_eventuallyEq_range (e : OpenPartialHomeomorph M H)
    {y : Euc} (hy : y ∈ (e.extend I).target) :
    (e.extend I).target =ᶠ[𝓝 y] range I := by
  have hmem := (mem_extend_target_iff (I := I) e).mp hy
  have hopen : IsOpen (I.symm ⁻¹' e.target) := e.open_target.preimage I.continuous_invFun
  filter_upwards [hopen.mem_nhds hmem.2] with z hz
  exact propext ⟨fun h => e.extend_target_subset_range h,
    fun h => (mem_extend_target_iff (I := I) e).mpr ⟨h, hz⟩⟩

omit [ChartedSpace H M] [IsManifold I ∞ M] in
lemma chartOverlap_eq_image (e₁ e₂ : OpenPartialHomeomorph M H) :
    chartOverlap I e₁ e₂ = (e₁.extend I) '' (e₁.source ∩ e₂.source) := by
  ext y
  constructor
  · rintro ⟨hy₁, hy₂⟩
    refine ⟨(e₁.extend I).symm y, ⟨?_, ?_⟩, (e₁.extend I).right_inv hy₁⟩
    · exact (e₁.extend_source (I := I)) ▸ (e₁.extend I).map_target hy₁
    · exact (e₂.extend_source (I := I)) ▸ hy₂
  · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
    refine ⟨(e₁.extend I).map_source ((e₁.extend_source (I := I)).symm ▸ hx₁), ?_⟩
    show (e₁.extend I).symm (e₁.extend I x) ∈ (e₂.extend I).source
    rw [(e₁.extend I).left_inv ((e₁.extend_source (I := I)).symm ▸ hx₁)]
    exact (e₂.extend_source (I := I)).symm ▸ hx₂

omit [ChartedSpace H M] [IsManifold I ∞ M] in
lemma chartOverlap_subset_range (e₁ e₂ : OpenPartialHomeomorph M H) :
    chartOverlap I e₁ e₂ ⊆ range I :=
  fun _ hy => e₁.extend_target_subset_range hy.1

omit [ChartedSpace H M] [IsManifold I ∞ M] in
lemma chartOverlap_eventuallyEq_range (e₁ e₂ : OpenPartialHomeomorph M H)
    {y : Euc} (hy : y ∈ chartOverlap I e₁ e₂) :
    chartOverlap I e₁ e₂ =ᶠ[𝓝 y] range I := by
  have hm := (mem_extend_target_iff (I := I) e₁).mp hy.1
  have hcont : ContinuousAt (fun z : Euc => e₁.symm (I.symm z)) y :=
    (e₁.continuousOn_symm.continuousAt (e₁.open_target.mem_nhds hm.2)).comp
      I.continuous_invFun.continuousAt
  have hopen1 : I.symm ⁻¹' e₁.target ∈ 𝓝 y :=
    (e₁.open_target.preimage I.continuous_invFun).mem_nhds hm.2
  have hopen2 : (fun z : Euc => e₁.symm (I.symm z)) ⁻¹' e₂.source ∈ 𝓝 y :=
    hcont.preimage_mem_nhds (e₂.open_source.mem_nhds ((e₂.extend_source (I := I)) ▸ hy.2))
  filter_upwards [Filter.inter_mem hopen1 hopen2] with z ⟨hz1, hz2⟩
  refine propext ⟨fun h => chartOverlap_subset_range e₁ e₂ h, fun hz => ?_⟩
  exact ⟨(mem_extend_target_iff (I := I) e₁).mpr ⟨hz, hz1⟩,
    (e₂.extend_source (I := I)).symm ▸ hz2⟩

private lemma nhdsWithin_eq_of_eventuallyEq {α : Type*} [TopologicalSpace α]
    {s t : Set α} {x : α} (h : s =ᶠ[𝓝 x] t) : 𝓝[s] x = 𝓝[t] x :=
  nhdsWithin_eq_iff_eventuallyEqSet.mpr h

omit [ChartedSpace H M] [IsManifold I ∞ M] in
lemma chartOverlap_uniqueDiffOn (e₁ e₂ : OpenPartialHomeomorph M H) :
    UniqueDiffOn ℝ (chartOverlap I e₁ e₂) := by
  intro y hy
  have h := I.uniqueDiffOn y (chartOverlap_subset_range e₁ e₂ hy)
  exact h.mono_nhds (nhdsWithin_eq_of_eventuallyEq
    (chartOverlap_eventuallyEq_range (I := I) e₁ e₂ hy).symm).le

omit [ChartedSpace H M] [IsManifold I ∞ M] in
lemma extend_target_uniqueDiffOn (e : OpenPartialHomeomorph M H) :
    UniqueDiffOn ℝ (e.extend I).target := by
  intro y hy
  have h := I.uniqueDiffOn y (e.extend_target_subset_range hy)
  exact h.mono_nhds (nhdsWithin_eq_of_eventuallyEq
    (extend_target_eventuallyEq_range (I := I) e hy).symm).le

omit [ChartedSpace H M] [IsManifold I ∞ M] in
lemma chartTransition_mapsTo (e₁ e₂ : OpenPartialHomeomorph M H) :
    MapsTo (chartTransition I e₁ e₂) (chartOverlap I e₁ e₂) (chartOverlap I e₂ e₁) := by
  intro y hy
  refine ⟨(e₂.extend I).map_source hy.2, ?_⟩
  show (e₂.extend I).symm (e₂.extend I ((e₁.extend I).symm y)) ∈ (e₁.extend I).source
  rw [(e₂.extend I).left_inv hy.2]
  exact (e₁.extend I).map_target hy.1

omit [ChartedSpace H M] [IsManifold I ∞ M] in
lemma chartTransition_injOn (e₁ e₂ : OpenPartialHomeomorph M H) :
    InjOn (chartTransition I e₁ e₂) (chartOverlap I e₁ e₂) := by
  intro y₁ hy₁ y₂ hy₂ heq
  have h1 := congrArg (e₂.extend I).symm heq
  simp only [chartTransition, Function.comp_apply, (e₂.extend I).left_inv hy₁.2,
    (e₂.extend I).left_inv hy₂.2] at h1
  have h2 := congrArg (e₁.extend I) h1
  rw [(e₁.extend I).right_inv hy₁.1, (e₁.extend I).right_inv hy₂.1] at h2
  exact h2

omit [ChartedSpace H M] [IsManifold I ∞ M] in
lemma chartTransition_image (e₁ e₂ : OpenPartialHomeomorph M H) :
    chartTransition I e₁ e₂ '' chartOverlap I e₁ e₂ = chartOverlap I e₂ e₁ := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩; exact chartTransition_mapsTo e₁ e₂ hy
  · intro hz
    refine ⟨chartTransition I e₂ e₁ z, chartTransition_mapsTo e₂ e₁ hz, ?_⟩
    simp only [chartTransition, Function.comp_apply,
      (e₁.extend I).left_inv hz.2, (e₂.extend I).right_inv hz.1]

omit [IsManifold I ∞ M] in
/-- Any transition map between charts in the maximal `C^∞` atlas is `C^∞` on their overlap. -/
theorem chartTransition_contDiffOn {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I ∞ M) :
    ContDiffOn ℝ ∞ (chartTransition I e₁ e₂) (chartOverlap I e₁ e₂) := by
  have hmem : e₁.symm.trans e₂ ∈ contDiffGroupoid ∞ I :=
    StructureGroupoid.compatible_of_mem_maximalAtlas he₁ he₂
  refine hmem.1.congr (fun _ _ => rfl) |>.mono ?_
  intro y hy
  have hm := (mem_extend_target_iff (I := I) e₁).mp hy.1
  refine ⟨⟨hm.2, ?_⟩, hm.1⟩
  show e₁.symm (I.symm y) ∈ e₂.source
  exact (e₂.extend_source (I := I)) ▸ hy.2

/-- The differential of `e.extend I` as a continuous linear equivalence on `TangentSpace I p`. -/
def chartCoordEquiv {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {p : M} (hp : p ∈ e.source) :
    TangentSpace I p ≃L[ℝ] Euc :=
  have he1 : e ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ∞) he
  ContinuousLinearEquiv.equivOfInverse
    (mfderiv I 𝓘(ℝ, Euc) (e.extend I) p)
    (mfderiv[range I] (e.extend I).symm (e.extend I p))
    (fun v => congrArg (fun L => L v)
      (mfderivWithin_extend_symm_comp_mfderiv_extend' he1 hp))
    (fun w => congrArg (fun L => L w)
      (mfderiv_extend_comp_mfderivWithin_extend_symm' he1
        (show p ∈ (e.extend I).source from (e.extend_source (I := I)).symm ▸ hp)))

/-- The coordinate tangent basis at `p ∈ e.source` induced by a maximal-atlas chart `e`. -/
def chartBasis {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {p : M} (hp : p ∈ e.source) :
    Module.Basis (Fin n) ℝ (TangentSpace I p) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (chartCoordEquiv he hp).symm.toLinearEquiv

omit [IsManifold I ∞ M] in
lemma chartBasis_apply {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {p : M} (hp : p ∈ e.source) (i : Fin n) :
    chartBasis he hp i =
      mfderiv[range I] (e.extend I).symm (e.extend I p) (EuclideanSpace.single i 1) := by
  change (chartCoordEquiv he hp).symm ((EuclideanSpace.basisFun (Fin n) ℝ) i) = _
  rw [EuclideanSpace.basisFun_apply]
  rfl

/-- The metric Gram matrix in coordinates of chart `e` at coordinate point `y`. -/
def chartGram (g : PseudoRiemannianMetric I M) (e : OpenPartialHomeomorph M H)
    (y : Euc) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    g.form ((e.extend I).symm y)
      (mfderiv[range I] (e.extend I).symm y (EuclideanSpace.single i 1))
      (mfderiv[range I] (e.extend I).symm y (EuclideanSpace.single j 1))

/-- `chartGram` agrees identically with `ChartMetricGram.gram` in the chart coordinate basis. -/
theorem chartGram_eq_gram (g : PseudoRiemannianMetric I M) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {y : Euc} (hy : y ∈ (e.extend I).target) :
    chartGram g e y =
      ChartMetricGram.gram g ((e.extend I).symm y)
        (chartBasis he (show (e.extend I).symm y ∈ e.source from
          (e.extend_source (I := I)) ▸ (e.extend I).map_target hy)) := by
  ext i j
  have hps : (e.extend I).symm y ∈ e.source :=
    (e.extend_source (I := I)) ▸ (e.extend I).map_target hy
  have hrt : e.extend I ((e.extend I).symm y) = y := (e.extend I).right_inv hy
  simp only [chartGram, ChartMetricGram.gram, chartBasis_apply he hps]
  rw [hrt]

theorem chartGram_isSymm (g : PseudoRiemannianMetric I M) (e : OpenPartialHomeomorph M H)
    (y : Euc) : (chartGram g e y).IsSymm := by
  ext i j
  exact g.symmetric _ _ _

/-- Invertibility of the coordinate Gram matrix, inherited from `ChartMetricGram.gram_unit`. -/
theorem chartGram_isUnit (g : PseudoRiemannianMetric I M) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {y : Euc} (hy : y ∈ (e.extend I).target) :
    IsUnit (chartGram g e y).det := by
  rw [chartGram_eq_gram g he hy]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (ChartMetricGram.gram_unit g _ _)

/-- The coordinate volume density `√|det (gᵢⱼ)|` in chart `e`. -/
def chartVolumeDensity (g : PseudoRiemannianMetric I M) (e : OpenPartialHomeomorph M H)
    (y : Euc) : ℝ :=
  Real.sqrt |(chartGram g e y).det|

lemma chartVolumeDensity_nonneg (g : PseudoRiemannianMetric I M)
    (e : OpenPartialHomeomorph M H) (y : Euc) : 0 ≤ chartVolumeDensity g e y :=
  Real.sqrt_nonneg _

theorem chartVolumeDensity_pos (g : PseudoRiemannianMetric I M) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {y : Euc} (hy : y ∈ (e.extend I).target) :
    0 < chartVolumeDensity g e y :=
  Real.sqrt_pos.mpr (abs_pos.mpr (chartGram_isUnit g he hy).ne_zero)

/-- Coordinate representation of a tangent vector field `X` in chart `e`. -/
def chartVecCoord (e : OpenPartialHomeomorph M H)
    (X : PseudoRiemannianMetric.TangentField I M) (y : Euc) : Euc :=
  mfderiv I 𝓘(ℝ, Euc) (e.extend I) ((e.extend I).symm y) (X ((e.extend I).symm y))

/-- Coordinate divergence `(√|det g|)⁻¹ ∑ i, ∂ᵢ (√|det g| Xⁱ)` of `X` in chart `e`. -/
def chartDivergence (g : PseudoRiemannianMetric I M) (e : OpenPartialHomeomorph M H)
    (X : PseudoRiemannianMetric.TangentField I M) (p : M) : ℝ :=
  (chartVolumeDensity g e (e.extend I p))⁻¹ *
    ∑ i : Fin n, fderivWithin ℝ
      (fun y => chartVolumeDensity g e y * chartVecCoord e X y i)
      (range I) (e.extend I p) (EuclideanSpace.single i 1)

/-- The Jacobian matrix of `chartTransition I e₁ e₂` at `y`. -/
def transitionJac (I : ModelWithCorners ℝ Euc H) (e₁ e₂ : OpenPartialHomeomorph M H)
    (y : Euc) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (fderivWithin ℝ (chartTransition I e₁ e₂) (range I) y).toLinearMap

omit [ChartedSpace H M] [IsManifold I ∞ M] in
lemma transitionJac_apply (e₁ e₂ : OpenPartialHomeomorph M H) (y : Euc) (i j : Fin n) :
    transitionJac I e₁ e₂ y i j =
      (fderivWithin ℝ (chartTransition I e₁ e₂) (range I) y (EuclideanSpace.single j 1)) i := by
  simp [transitionJac, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]

omit [ChartedSpace H M] [IsManifold I ∞ M] in
lemma transitionJac_det (e₁ e₂ : OpenPartialHomeomorph M H) (y : Euc) :
    (transitionJac I e₁ e₂ y).det =
      (fderivWithin ℝ (chartTransition I e₁ e₂) (range I) y).det := by
  simp [transitionJac]

private lemma mfderivWithin_self_eq_fderivWithin (f : Euc → Euc) (s : Set Euc) (y : Euc) :
    mfderiv[s] f y = fderivWithin ℝ f s y := by
  rw [mfderivWithin_eq_fderivWithin]
  rfl

omit [IsManifold I ∞ M] in
lemma mfderivWithin_transition_eq_comp {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I ∞ M)
    {y : Euc} (hy : y ∈ chartOverlap I e₁ e₂) :
    fderivWithin ℝ (chartTransition I e₁ e₂) (range I) y =
      (mfderiv I 𝓘(ℝ, Euc) (e₂.extend I) ((e₁.extend I).symm y)).comp
        (mfderiv[range I] (e₁.extend I).symm y) := by
  have he₁1 : e₁ ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ∞) he₁
  have he₂1 : e₂ ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ∞) he₂
  have he2s : (e₁.extend I).symm y ∈ e₂.source := (e₂.extend_source (I := I)) ▸ hy.2
  rw [← mfderivWithin_self_eq_fderivWithin]
  exact mfderiv_comp_mfderivWithin y (e₂.mdifferentiableAt_extend he₂1 he2s)
    (mdifferentiableWithinAt_extend_symm he₁1 hy.1)
    (I.uniqueMDiffOn y (chartOverlap_subset_range e₁ e₂ hy))

omit [IsManifold I ∞ M] in
theorem transitionJac_isUnit {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I ∞ M)
    {y : Euc} (hy : y ∈ chartOverlap I e₁ e₂) :
    IsUnit (transitionJac I e₁ e₂ y).det := by
  have hz : chartTransition I e₁ e₂ y ∈ chartOverlap I e₂ e₁ := chartTransition_mapsTo e₁ e₂ hy
  have h1_diff : HasFDerivWithinAt (chartTransition I e₁ e₂)
      (fderivWithin ℝ (chartTransition I e₁ e₂) (range I) y) (range I) y :=
    (((chartTransition_contDiffOn he₁ he₂).of_le (by simp : (1 : ℕ∞ω) ≤ ∞) y hy).congr_set
      (chartOverlap_eventuallyEq_range (I := I) e₁ e₂ hy)).differentiableWithinAt one_ne_zero
      |>.hasFDerivWithinAt
  have h2_diff : HasFDerivWithinAt (chartTransition I e₂ e₁)
      (fderivWithin ℝ (chartTransition I e₂ e₁) (range I) (chartTransition I e₁ e₂ y))
      (range I) (chartTransition I e₁ e₂ y) :=
    (((chartTransition_contDiffOn he₂ he₁).of_le (by simp : (1 : ℕ∞ω) ≤ ∞) _ hz).congr_set
      (chartOverlap_eventuallyEq_range (I := I) e₂ e₁ hz)).differentiableWithinAt one_ne_zero
      |>.hasFDerivWithinAt
  have hcomp_deriv : HasFDerivWithinAt (chartTransition I e₂ e₁ ∘ chartTransition I e₁ e₂)
      ((fderivWithin ℝ (chartTransition I e₂ e₁) (range I) (chartTransition I e₁ e₂ y)).comp
        (fderivWithin ℝ (chartTransition I e₁ e₂) (range I) y)) (range I) y :=
    h2_diff.comp y h1_diff (fun _ _ => mem_range_self _)
  have hid_eq : chartTransition I e₂ e₁ ∘ chartTransition I e₁ e₂ =ᶠ[𝓝[range I] y] id := by
    have hev := chartOverlap_eventuallyEq_range (I := I) e₁ e₂ hy
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with w hw hwr
    have hm : w ∈ chartOverlap I e₁ e₂ := Eq.mp hw.symm hwr
    simp only [Function.comp_apply, id_eq, chartTransition,
      (e₂.extend I).left_inv hm.2, (e₁.extend I).right_inv hm.1]
  have hid_deriv : HasFDerivWithinAt (chartTransition I e₂ e₁ ∘ chartTransition I e₁ e₂)
      (ContinuousLinearMap.id ℝ Euc) (range I) y :=
    (hasFDerivWithinAt_id y (range I)).congr_of_eventuallyEq hid_eq (by
      simp only [Function.comp_apply, id_eq, chartTransition,
        (e₂.extend I).left_inv hy.2, (e₁.extend I).right_inv hy.1])
  have hclm_eq : (fderivWithin ℝ (chartTransition I e₂ e₁) (range I) (chartTransition I e₁ e₂ y)).comp
      (fderivWithin ℝ (chartTransition I e₁ e₂) (range I) y) = ContinuousLinearMap.id ℝ Euc :=
    (hcomp_deriv.fderivWithin (I.uniqueDiffOn y (chartOverlap_subset_range e₁ e₂ hy))).symm.trans
      (hid_deriv.fderivWithin (I.uniqueDiffOn y (chartOverlap_subset_range e₁ e₂ hy)))
  have hmul :
      (transitionJac I e₂ e₁ (chartTransition I e₁ e₂ y)) * (transitionJac I e₁ e₂ y) = 1 := by
    simp only [transitionJac, ← LinearMap.toMatrix_comp]
    have hlin : (fderivWithin ℝ (chartTransition I e₂ e₁) (range I) (chartTransition I e₁ e₂ y)).toLinearMap.comp
        (fderivWithin ℝ (chartTransition I e₁ e₂) (range I) y).toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => congrArg (fun L : Euc →L[ℝ] Euc => L v) hclm_eq
    rw [hlin, LinearMap.toMatrix_id]
  refine isUnit_iff_exists_inv'.mpr ⟨(transitionJac I e₂ e₁ (chartTransition I e₁ e₂ y)).det, ?_⟩
  rw [← Matrix.det_mul, hmul, Matrix.det_one]

omit [IsManifold I ∞ M] in
/-- Chain rule for `mfderivWithin (e₁.extend I).symm` under a chart transition. -/
lemma mfderivWithin_extend_symm_eq_comp_transition {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I ∞ M)
    {y : Euc} (hy : y ∈ chartOverlap I e₁ e₂) (v : Euc) :
    mfderiv[range I] (e₁.extend I).symm y v =
      mfderiv[range I] (e₂.extend I).symm (chartTransition I e₁ e₂ y)
        (fderivWithin ℝ (chartTransition I e₁ e₂) (range I) y v) := by
  have he₂1 : e₂ ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ∞) he₂
  have he2s : (e₁.extend I).symm y ∈ e₂.source := (e₂.extend_source (I := I)) ▸ hy.2
  rw [mfderivWithin_transition_eq_comp he₁ he₂ hy]
  have hid := mfderivWithin_extend_symm_comp_mfderiv_extend' he₂1 he2s
  exact (congrArg (fun L => L (mfderiv[range I] (e₁.extend I).symm y v)) hid).symm

/-- Transformation law for the metric Gram matrix under a chart transition. -/
theorem chartGram_transform (g : PseudoRiemannianMetric I M)
    {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I ∞ M)
    {y : Euc} (hy : y ∈ chartOverlap I e₁ e₂) :
    chartGram g e₁ y =
      (transitionJac I e₁ e₂ y)ᵀ *
        chartGram g e₂ (chartTransition I e₁ e₂ y) *
        transitionJac I e₁ e₂ y := by
  have hbase : (e₁.extend I).symm y = (e₂.extend I).symm (chartTransition I e₁ e₂ y) := by
    change (e₁.extend I).symm y = (e₂.extend I).symm (e₂.extend I ((e₁.extend I).symm y))
    exact ((e₂.extend I).left_inv hy.2).symm
  have hbasis_exp : ∀ a : Fin n,
      fderivWithin ℝ (chartTransition I e₁ e₂) (range I) y (EuclideanSpace.single a 1) =
      ∑ k : Fin n, transitionJac I e₁ e₂ y k a • EuclideanSpace.single k (1 : ℝ) := by
    intro a
    ext k
    simp [transitionJac_apply, EuclideanSpace.single, Pi.single_apply]
  ext a b
  simp only [chartGram, Matrix.mul_apply, Matrix.transpose_apply]
  have ha := mfderivWithin_extend_symm_eq_comp_transition he₁ he₂ hy (EuclideanSpace.single a 1)
  have hb := mfderivWithin_extend_symm_eq_comp_transition he₁ he₂ hy (EuclideanSpace.single b 1)
  rw [ha, hb, hbasis_exp a, hbasis_exp b]
  have hbil : ∀ (p : M) (z : Euc)
      (L : TangentSpace 𝓘(ℝ, Euc) z →L[ℝ] TangentSpace I p)
      (f₁ f₂ : Fin n → ℝ) (u₁ u₂ : Fin n → TangentSpace 𝓘(ℝ, Euc) z),
      g.form p (L (∑ k : Fin n, f₁ k • u₁ k)) (L (∑ l : Fin n, f₂ l • u₂ l)) =
        ∑ k : Fin n, ∑ l : Fin n, f₁ k * (f₂ l * g.form p (L (u₁ k)) (L (u₂ l))) := by
    intro p z L f₁ f₂ u₁ u₂
    have hL : ∀ (f : Fin n → ℝ) (u : Fin n → TangentSpace 𝓘(ℝ, Euc) z),
        L (∑ k : Fin n, f k • u k) = ∑ k : Fin n, f k • L (u k) := fun f u => by
      rw [map_sum]; exact Finset.sum_congr rfl fun k _ => map_smul L _ _
    have hsum_clm : ∀ (s : Finset (Fin n)) (F : Fin n → TangentSpace I p →L[ℝ] ℝ)
        (w : TangentSpace I p), (∑ k ∈ s, F k) w = ∑ k ∈ s, F k w := by
      intro s F w
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih => simp [Finset.sum_insert hx, ih]
    rw [hL, hL, map_sum (g.form p), hsum_clm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul (g.form p), _root_.smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul]
  have hstep :
      g.form ((e₁.extend I).symm y)
        (mfderiv[range I] (e₂.extend I).symm (chartTransition I e₁ e₂ y)
          (∑ k : Fin n, transitionJac I e₁ e₂ y k a • EuclideanSpace.single k 1))
        (mfderiv[range I] (e₂.extend I).symm (chartTransition I e₁ e₂ y)
          (∑ l : Fin n, transitionJac I e₁ e₂ y l b • EuclideanSpace.single l 1)) =
      g.form ((e₂.extend I).symm (chartTransition I e₁ e₂ y))
        (mfderiv[range I] (e₂.extend I).symm (chartTransition I e₁ e₂ y)
          (∑ k : Fin n, transitionJac I e₁ e₂ y k a • EuclideanSpace.single k 1))
        (mfderiv[range I] (e₂.extend I).symm (chartTransition I e₁ e₂ y)
          (∑ l : Fin n, transitionJac I e₁ e₂ y l b • EuclideanSpace.single l 1)) := by
    have : ∀ (p₁ p₂ : M) (h : p₁ = p₂) (u v : Euc),
        g.form p₁ u v = g.form p₂ u v := by
      rintro p _ rfl u v; rfl
    exact this _ _ hbase _ _
  refine hstep.trans ?_
  have hres := hbil ((e₂.extend I).symm (chartTransition I e₁ e₂ y))
    (chartTransition I e₁ e₂ y)
    (mfderiv[range I] (e₂.extend I).symm (chartTransition I e₁ e₂ y))
    (fun k => transitionJac I e₁ e₂ y k a) (fun l => transitionJac I e₁ e₂ y l b)
    (fun k => EuclideanSpace.single k 1) (fun l => EuclideanSpace.single l 1)
  refine (Eq.trans ?_ hres).trans ?_
  · rfl
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- Transformation law for the volume density `√|det g|` under any smooth chart transition
(orientation-preserving or orientation-reversing). -/
theorem chartVolumeDensity_transform (g : PseudoRiemannianMetric I M)
    {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I ∞ M)
    {y : Euc} (hy : y ∈ chartOverlap I e₁ e₂) :
    chartVolumeDensity g e₁ y =
      |(fderivWithin ℝ (chartTransition I e₁ e₂) (range I) y).det| *
        chartVolumeDensity g e₂ (chartTransition I e₁ e₂ y) := by
  unfold chartVolumeDensity
  rw [chartGram_transform g he₁ he₂ hy, sqrt_abs_det_congruence, transitionJac_det]

omit [IsManifold I ∞ M] in
/-- Transformation law for coordinate components of a tangent vector field. -/
theorem chartVecCoord_transform (X : PseudoRiemannianMetric.TangentField I M)
    {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I ∞ M)
    {y : Euc} (hy : y ∈ chartOverlap I e₁ e₂) :
    chartVecCoord e₂ X (chartTransition I e₁ e₂ y) =
      fderivWithin ℝ (chartTransition I e₁ e₂) (range I) y (chartVecCoord e₁ X y) := by
  have he₁1 : e₁ ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ∞) he₁
  have h1 := mfderivWithin_transition_eq_comp he₁ he₂ hy
  have hbase : (e₂.extend I).symm (chartTransition I e₁ e₂ y) = (e₁.extend I).symm y := by
    change (e₂.extend I).symm (e₂.extend I ((e₁.extend I).symm y)) = (e₁.extend I).symm y
    exact (e₂.extend I).left_inv hy.2
  have he1s : (e₁.extend I).symm y ∈ e₁.source :=
    (e₁.extend_source (I := I)) ▸ (e₁.extend I).map_target hy.1
  rw [h1]
  change mfderiv I 𝓘(ℝ, Euc) (e₂.extend I) ((e₂.extend I).symm (chartTransition I e₁ e₂ y))
      (X ((e₂.extend I).symm (chartTransition I e₁ e₂ y))) =
    mfderiv I 𝓘(ℝ, Euc) (e₂.extend I) ((e₁.extend I).symm y)
      (mfderiv[range I] (e₁.extend I).symm y (chartVecCoord e₁ X y))
  rw [hbase]
  congr 1
  have hid := mfderivWithin_extend_symm_comp_mfderiv_extend' he₁1 he1s
  rw [(e₁.extend I).right_inv hy.1] at hid
  exact (congrArg (fun L => L (X ((e₁.extend I).symm y))) hid).symm

/-- Smoothness of a finite product of `ContDiffOn` real functions. -/
private lemma contDiffOn_finset_prod {ι : Type*} (s : Finset ι)
    {f : ι → Euc → ℝ} {t : Set Euc} {k : ℕ∞ω}
    (hf : ∀ i ∈ s, ContDiffOn ℝ k (f i) t) :
    ContDiffOn ℝ k (fun y => ∏ i ∈ s, f i y) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffOn_const
  | @insert a s ha ih =>
    have heq : (fun y => ∏ i ∈ insert a s, f i y) =
        fun y => f a y * ∏ i ∈ s, f i y := by
      funext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [ChartedSpace H M] [IsManifold I ∞ M] in
private lemma eventually_mem_chartOverlap {e₁ e₂ : OpenPartialHomeomorph M H}
    {y₀ : Euc} (hy₀ : y₀ ∈ chartOverlap I e₁ e₂) :
    ∀ᶠ y in 𝓝[range I] y₀, y ∈ chartOverlap I e₁ e₂ := by
  have hev := chartOverlap_eventuallyEq_range (I := I) e₁ e₂ hy₀
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with y hy hyr
  exact (Eq.mp hy.symm hyr)

omit [IsManifold I ∞ M] in
private lemma contMDiffWithinAt_extend_symm_range {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {y₀ : Euc} (hy₀ : y₀ ∈ (e.extend I).target) :
    ContMDiffWithinAt 𝓘(ℝ, Euc) I ∞ (e.extend I).symm (range I) y₀ := by
  have h1 : ContMDiffWithinAt 𝓘(ℝ, Euc) I ∞ (e.extend I).symm (e.extend I).target y₀ :=
    (contMDiffOn_extend_symm he) y₀ (e.extend_target' (I := I) ▸ hy₀)
      |> fun h => h.congr_set (by
        rw [← e.extend_target' (I := I)])
  exact h1.congr_set (extend_target_eventuallyEq_range (I := I) e hy₀)

private lemma symmL_trivializationAt_eq_mfderivWithin (x₀ x : M)
    (hx : x ∈ (chartAt H x₀).source) (v : Euc) :
    (trivializationAt Euc (TangentSpace I) x₀).symmL ℝ x v =
      mfderiv[range I] ((chartAt H x₀).extend I).symm ((chartAt H x₀).extend I x) v := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hx, tangentBundleCore_coordChange]
  have hcmd := contMDiffWithinAt_extend_symm_range (I := I)
    (IsManifold.chart_mem_maximalAtlas x₀)
    (((chartAt H x₀).extend I).map_source ((chartAt H x₀).extend_source (I := I) ▸ hx))
  have hdiff : MDifferentiableWithinAt 𝓘(ℝ, Euc) I ((chartAt H x₀).extend I).symm (range I)
      ((chartAt H x₀).extend I x) := hcmd.mdifferentiableWithinAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  rw [mfderivWithin, ite_eq_left hdiff]
  have hL : ((chartAt H x₀).extend I).symm ((chartAt H x₀).extend I x) = x :=
    ((chartAt H x₀).extend I).left_inv ((chartAt H x₀).extend_source (I := I) ▸ hx)
  have hcast : ∀ (q : M) (w : Euc),
      (tangentSpaceCastModel I q).symm w = w := fun _ _ => rfl
  have hcast' : ∀ (z : Euc) (w : Euc),
      tangentSpaceCastModel 𝓘(ℝ, Euc) z w = w := fun _ _ => rfl
  have hself : ((OpenPartialHomeomorph.refl Euc).extend 𝓘(ℝ, Euc) : Euc → Euc) = id := rfl
  have hself_symm : (((OpenPartialHomeomorph.refl Euc).extend 𝓘(ℝ, Euc)).symm : Euc → Euc) = id := rfl
  simp only [writtenInExtChartAt, Function.comp_def, extChartAt, hL,
    chartAt_self_eq, hself, hself_symm, id_eq, modelWithCornersSelf_coe, range_id,
    inter_univ]
  rfl

private lemma trivializationAt_snd_eq_mfderiv (x₀ x : M)
    (hx : x ∈ (chartAt H x₀).source) (w : TangentSpace I x) :
    ((trivializationAt Euc (TangentSpace I) x₀) ⟨x, w⟩).2 =
      mfderiv I 𝓘(ℝ, Euc) ((chartAt H x₀).extend I) x w := by
  rw [TangentBundle.trivializationAt_apply]
  have hdiff : MDifferentiableAt I 𝓘(ℝ, Euc) ((chartAt H x₀).extend I) x := by
    have hcmd := ((chartAt H x₀).contMDiffOn_extend (I := I) (n := (∞ : ℕ∞ω))
      (IsManifold.chart_mem_maximalAtlas x₀)).contMDiffAt
      ((chartAt H x₀).open_source.mem_nhds hx)
    exact hcmd.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  rw [mfderiv, ite_eq_left hdiff]
  rfl

/-- Smoothness of the metric Gram matrix entries in any maximal-atlas chart. -/
theorem chartGram_contDiffOn (g : PseudoRiemannianMetric I M)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I ∞ M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun y => chartGram g e y i j) (e.extend I).target := by
  intro y₀ hy₀
  set x₀ : M := (e.extend I).symm y₀
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hy₀_ov : y₀ ∈ chartOverlap I e (chartAt H x₀) :=
    ⟨hy₀, (chartAt H x₀).extend_source (I := I) ▸ hx₀⟩
  have hov_eq : chartOverlap I e (chartAt H x₀) =ᶠ[𝓝 y₀] range I :=
    chartOverlap_eventuallyEq_range (I := I) e (chartAt H x₀) hy₀_ov
  have hφ_cd : ContDiffOn ℝ ∞ (chartTransition I e (chartAt H x₀))
      (chartOverlap I e (chartAt H x₀)) :=
    chartTransition_contDiffOn he (IsManifold.chart_mem_maximalAtlas x₀)
  have hJ_cd : ContDiffWithinAt ℝ ∞
      (fun y => fderivWithin ℝ (chartTransition I e (chartAt H x₀)) (range I) y)
      (range I) y₀ := by
    have h1 := hφ_cd.fderivWithin (chartOverlap_uniqueDiffOn e (chartAt H x₀)) (m := (∞ : ℕ∞ω)) (by simp)
    have h2 : ContDiffWithinAt ℝ ∞
        (fun y => fderivWithin ℝ (chartTransition I e (chartAt H x₀))
          (chartOverlap I e (chartAt H x₀)) y) (range I) y₀ :=
      (h1 y₀ hy₀_ov).congr_set hov_eq
    refine h2.congr_of_eventuallyEq ?_ (fderivWithin_congr_set hov_eq.symm)
    filter_upwards [eventually_mem_chartOverlap (I := I) hy₀_ov] with y hy
    exact fderivWithin_congr_set (chartOverlap_eventuallyEq_range (I := I) e (chartAt H x₀) hy).symm
  have hB_cmd : ContMDiffAt I 𝓘(ℝ, Euc →L[ℝ] Euc →L[ℝ] ℝ) ∞
      (fun x => ContinuousLinearMap.inCoordinates Euc (TangentSpace I) (Euc →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] ℝ) x₀ x x₀ x (g.form x)) x₀ :=
    ((contMDiffAt_hom_bundle _).mp (g.smooth_form x₀)).2
  have hB_cd : ContDiffWithinAt ℝ ∞
      (fun y => ContinuousLinearMap.inCoordinates Euc (TangentSpace I) (Euc →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] ℝ) x₀ ((e.extend I).symm y) x₀ ((e.extend I).symm y)
        (g.form ((e.extend I).symm y))) (range I) y₀ :=
    contMDiffWithinAt_iff_contDiffWithinAt.mp
      (hB_cmd.comp_contMDiffWithinAt y₀ (contMDiffWithinAt_extend_symm_range he hy₀))
  have hvec_cd : ∀ k : Fin n, ContDiffWithinAt ℝ ∞
      (fun y => fderivWithin ℝ (chartTransition I e (chartAt H x₀)) (range I) y
        (EuclideanSpace.single k 1)) (range I) y₀ := fun k =>
    (ContinuousLinearMap.apply ℝ Euc (EuclideanSpace.single k 1) :
      (Euc →L[ℝ] Euc) →L[ℝ] Euc).contDiff.comp_contDiffWithinAt hJ_cd
  have hprod : ContDiffWithinAt ℝ ∞
      (fun y =>
        (ContinuousLinearMap.inCoordinates Euc (TangentSpace I) (Euc →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] ℝ) x₀ ((e.extend I).symm y) x₀ ((e.extend I).symm y)
          (g.form ((e.extend I).symm y)))
          (fderivWithin ℝ (chartTransition I e (chartAt H x₀)) (range I) y
            (EuclideanSpace.single i 1))
          (fderivWithin ℝ (chartTransition I e (chartAt H x₀)) (range I) y
            (EuclideanSpace.single j 1)))
      (range I) y₀ :=
    (hB_cd.clm_apply (hvec_cd i)).clm_apply (hvec_cd j)
  have hmatch : ∀ y ∈ chartOverlap I e (chartAt H x₀),
      chartGram g e y i j =
      (ContinuousLinearMap.inCoordinates Euc (TangentSpace I) (Euc →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] ℝ) x₀ ((e.extend I).symm y) x₀ ((e.extend I).symm y)
        (g.form ((e.extend I).symm y)))
        (fderivWithin ℝ (chartTransition I e (chartAt H x₀)) (range I) y
          (EuclideanSpace.single i 1))
        (fderivWithin ℝ (chartTransition I e (chartAt H x₀)) (range I) y
          (EuclideanSpace.single j 1)) := by
    intro y hy
    have hi := mfderivWithin_extend_symm_eq_comp_transition
      he (IsManifold.chart_mem_maximalAtlas x₀) hy (EuclideanSpace.single i 1)
    have hj := mfderivWithin_extend_symm_eq_comp_transition
      he (IsManifold.chart_mem_maximalAtlas x₀) hy (EuclideanSpace.single j 1)
    have hpt : (e.extend I).symm y ∈ (chartAt H x₀).source :=
      (chartAt H x₀).extend_source (I := I) ▸ hy.2
    change g.form ((e.extend I).symm y)
        (mfderiv[range I] (e.extend I).symm y (EuclideanSpace.single i 1))
        (mfderiv[range I] (e.extend I).symm y (EuclideanSpace.single j 1)) = _
    rw [hi, hj]
    have hclm : ∀ (α : TangentSpace I ((e.extend I).symm y) →L[ℝ] ℝ) (w : Euc),
        ((trivializationAt (Euc →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] ℝ) x₀).continuousLinearMapAt ℝ
          ((e.extend I).symm y) α) w =
        α ((trivializationAt Euc (TangentSpace I) x₀).symmL ℝ ((e.extend I).symm y) w) := by
      intro α w
      have hbase : (e.extend I).symm y ∈
          (trivializationAt (Euc →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] ℝ) x₀).baseSet :=
        ⟨hpt, mem_univ _⟩
      have hr : (trivializationAt ℝ (fun _ : M => ℝ) x₀).continuousLinearMapAt ℝ
          ((e.extend I).symm y) = ContinuousLinearMap.id ℝ ℝ := by
        ext; simp
      change ((trivializationAt (Euc →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] ℝ) x₀).continuousLinearMapAt ℝ
          ((e.extend I).symm y) α) w = _
      simp only [Trivialization.continuousLinearMapAt_apply,
        Trivialization.linearMapAt_apply, hbase,
        hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, hr]
      simp
      rfl
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
    rw [hclm]
    simp only [symmL_trivializationAt_eq_mfderivWithin x₀ ((e.extend I).symm y) hpt]
    rfl
  refine (hprod.congr_of_eventuallyEq ?_ (hmatch y₀ hy₀_ov)).mono e.extend_target_subset_range
  filter_upwards [eventually_mem_chartOverlap (I := I) hy₀_ov] with y hy
  exact hmatch y hy

/-- Smoothness of `chartVolumeDensity` on the extended chart target. -/
theorem chartVolumeDensity_contDiffOn (g : PseudoRiemannianMetric I M)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I ∞ M) :
    ContDiffOn ℝ ∞ (chartVolumeDensity g e) (e.extend I).target := by
  have hdet : ContDiffOn ℝ ∞ (fun y => (chartGram g e y).det) (e.extend I).target := by
    have heq : (fun y => (chartGram g e y).det) =
        fun y => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, chartGram g e y (σ i) i := by
      funext y; rw [Matrix.det_apply']
    rw [heq]
    exact ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul (contDiffOn_finset_prod Finset.univ fun i _ =>
        chartGram_contDiffOn g he (σ i) i)
  intro y hy
  have hne : (chartGram g e y).det ≠ 0 := (chartGram_isUnit g he hy).ne_zero
  rcases hne.lt_or_gt with hneg | hpos
  · have hgt : ∀ᶠ z in 𝓝[(e.extend I).target] y, (chartGram g e z).det < 0 :=
      (hdet y hy).continuousWithinAt.eventually (isOpen_Iio.mem_nhds hneg)
    have hcomp := (Real.contDiffAt_sqrt (by linarith : -(chartGram g e y).det ≠ 0)).comp_contDiffWithinAt
      y (hdet y hy).neg
    exact hcomp.congr_of_eventuallyEq
      (hgt.mono fun z hz => by simp [chartVolumeDensity, abs_of_neg hz])
      (by simp [chartVolumeDensity, abs_of_neg hneg])
  · have hgt : ∀ᶠ z in 𝓝[(e.extend I).target] y, 0 < (chartGram g e z).det :=
      (hdet y hy).continuousWithinAt.eventually (isOpen_Ioi.mem_nhds hpos)
    have hcomp := (Real.contDiffAt_sqrt hpos.ne').comp_contDiffWithinAt y (hdet y hy)
    exact hcomp.congr_of_eventuallyEq
      (hgt.mono fun z hz => by simp [chartVolumeDensity, abs_of_pos hz])
      (by simp [chartVolumeDensity, abs_of_pos hpos])

/-- `C¹` regularity of coordinate components of a `C¹` vector field in any maximal-atlas chart. -/
theorem chartVecCoord_contDiffOn {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M)
    {X : PseudoRiemannianMetric.TangentField I M}
    (hX : ContMDiff I I.tangent 1 (T% X)) :
    ContDiffOn ℝ 1 (chartVecCoord e X) (e.extend I).target := by
  intro y₀ hy₀
  set x₀ : M := (e.extend I).symm y₀
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hy₀_ov : y₀ ∈ chartOverlap I e (chartAt H x₀) :=
    ⟨hy₀, (chartAt H x₀).extend_source (I := I) ▸ hx₀⟩
  have hov_eq : chartOverlap I e (chartAt H x₀) =ᶠ[𝓝 y₀] range I :=
    chartOverlap_eventuallyEq_range (I := I) e (chartAt H x₀) hy₀_ov
  have hφ_cd : ContDiffOn ℝ ∞ (chartTransition I e (chartAt H x₀))
      (chartOverlap I e (chartAt H x₀)) :=
    chartTransition_contDiffOn he (IsManifold.chart_mem_maximalAtlas x₀)
  have hψ_cd : ContDiffOn ℝ ∞ (chartTransition I (chartAt H x₀) e)
      (chartOverlap I (chartAt H x₀) e) :=
    chartTransition_contDiffOn (IsManifold.chart_mem_maximalAtlas x₀) he
  have hsymm_cmd := contMDiffWithinAt_extend_symm_range he hy₀
  have hX_triv : ContDiffWithinAt ℝ 1
      (fun y => chartVecCoord (chartAt H x₀) X (chartTransition I e (chartAt H x₀) y))
      (range I) y₀ := by
    have hX0 := ((contMDiffAt_section x₀).mp (hX x₀))
    have hcomp := contMDiffWithinAt_iff_contDiffWithinAt.mp
      (hX0.comp_contMDiffWithinAt y₀ (hsymm_cmd.of_le (by simp)))
    refine hcomp.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [eventually_mem_chartOverlap (I := I) hy₀_ov] with y hy
      have hpt : (e.extend I).symm y ∈ (chartAt H x₀).source :=
        (chartAt H x₀).extend_source (I := I) ▸ hy.2
      have hL := ((chartAt H x₀).extend I).left_inv hy.2
      simp only [chartVecCoord, chartTransition, Function.comp_apply]
      rw [hL]
      exact (trivializationAt_snd_eq_mfderiv x₀ ((e.extend I).symm y) hpt
        (X ((e.extend I).symm y))).symm
    · have hL := ((chartAt H x₀).extend I).left_inv hy₀_ov.2
      simp only [chartVecCoord, chartTransition, Function.comp_apply]
      rw [hL]
      exact (trivializationAt_snd_eq_mfderiv x₀ ((e.extend I).symm y₀) hx₀
        (X ((e.extend I).symm y₀))).symm
  have hz₀ := chartTransition_mapsTo e (chartAt H x₀) hy₀_ov
  have hov_z := chartOverlap_eventuallyEq_range (I := I) (chartAt H x₀) e hz₀
  have hJ_cd : ContDiffWithinAt ℝ ∞
      (fun y => fderivWithin ℝ (chartTransition I (chartAt H x₀) e) (range I)
        (chartTransition I e (chartAt H x₀) y))
      (range I) y₀ := by
    have hJ0 := hψ_cd.fderivWithin (chartOverlap_uniqueDiffOn (chartAt H x₀) e) (m := (∞ : ℕ∞ω)) (by simp)
    have hJ_at : ContDiffWithinAt ℝ ∞
        (fun z => fderivWithin ℝ (chartTransition I (chartAt H x₀) e) (range I) z)
        (range I) (chartTransition I e (chartAt H x₀) y₀) :=
      ((hJ0 _ hz₀).congr_set hov_z).congr_of_eventuallyEq
        (by filter_upwards [eventually_mem_chartOverlap (I := I) hz₀] with z hz
            exact fderivWithin_congr_set
              (chartOverlap_eventuallyEq_range (I := I) (chartAt H x₀) e hz).symm)
        (fderivWithin_congr_set hov_z.symm)
    exact hJ_at.comp y₀ ((hφ_cd y₀ hy₀_ov).congr_set hov_eq)
      (fun _ _ => mem_range_self _)
  have hprod : ContDiffWithinAt ℝ 1
      (fun y => fderivWithin ℝ (chartTransition I (chartAt H x₀) e) (range I)
        (chartTransition I e (chartAt H x₀) y)
        (chartVecCoord (chartAt H x₀) X (chartTransition I e (chartAt H x₀) y)))
      (range I) y₀ :=
    (hJ_cd.of_le (by simp)).clm_apply hX_triv
  have hback_eq : ∀ y ∈ chartOverlap I e (chartAt H x₀),
      chartTransition I (chartAt H x₀) e (chartTransition I e (chartAt H x₀) y) = y := by
    intro y hy
    have hpt : (e.extend I).symm y ∈ (chartAt H x₀).source :=
      (chartAt H x₀).extend_source (I := I) ▸ hy.2
    change e.extend I ((chartAt H x₀).extend I |>.symm
      (((chartAt H x₀).extend I) ((e.extend I).symm y))) = y
    rw [((chartAt H x₀).extend I).left_inv hy.2, (e.extend I).right_inv hy.1]
  refine (hprod.congr_of_eventuallyEq ?_ ?_).mono e.extend_target_subset_range
  · filter_upwards [eventually_mem_chartOverlap (I := I) hy₀_ov] with y hy
    have hz := chartTransition_mapsTo e (chartAt H x₀) hy
    have htr := chartVecCoord_transform X (IsManifold.chart_mem_maximalAtlas x₀) he hz
    rw [hback_eq y hy] at htr
    exact htr
  · have htr := chartVecCoord_transform X (IsManifold.chart_mem_maximalAtlas x₀) he hz₀
    rw [hback_eq y₀ hy₀_ov] at htr
    exact htr

/-- Continuity of `chartDivergence g e X` on `e.source` for a `C¹` vector field `X`. -/
theorem chartDivergence_continuousOn (g : PseudoRiemannianMetric I M)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I ∞ M)
    {X : PseudoRiemannianMetric.TangentField I M}
    (hX : ContMDiff I I.tangent 1 (T% X)) :
    ContinuousOn (chartDivergence g e X) e.source := by
  have hρ_cd : ContDiffOn ℝ 1 (chartVolumeDensity g e) (e.extend I).target :=
    (chartVolumeDensity_contDiffOn g he).of_le (by simp)
  have hX_cd : ContDiffOn ℝ 1 (chartVecCoord e X) (e.extend I).target :=
    chartVecCoord_contDiffOn he hX
  have hprod_cd : ∀ i : Fin n,
      ContDiffOn ℝ 1 (fun y => chartVolumeDensity g e y * chartVecCoord e X y i)
        (e.extend I).target := fun i =>
    hρ_cd.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hX_cd)
  have htarget_ud : UniqueDiffOn ℝ (e.extend I).target := extend_target_uniqueDiffOn (I := I) e
  have hf_cont : ∀ i : Fin n,
      ContinuousOn (fun y => fderivWithin ℝ
        (fun z => chartVolumeDensity g e z * chartVecCoord e X z i)
        (range I) y (EuclideanSpace.single i 1)) (e.extend I).target := fun i => by
    have h1 := (hprod_cd i).continuousOn_fderivWithin htarget_ud (by simp)
    have h2 : ContinuousOn (fun y => fderivWithin ℝ
        (fun z => chartVolumeDensity g e z * chartVecCoord e X z i)
        (e.extend I).target y (EuclideanSpace.single i 1)) (e.extend I).target :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1) :
        (Euc →L[ℝ] ℝ) →L[ℝ] ℝ).continuous.comp_continuousOn h1
    refine h2.congr fun y hy => ?_
    exact congrArg (fun L : Euc →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
      (fderivWithin_congr_set (extend_target_eventuallyEq_range (I := I) e hy).symm)
  have hcoord_cont : ContinuousOn (fun y =>
      (chartVolumeDensity g e y)⁻¹ *
        ∑ i : Fin n, fderivWithin ℝ
          (fun z => chartVolumeDensity g e z * chartVecCoord e X z i)
          (range I) y (EuclideanSpace.single i 1)) (e.extend I).target :=
    (hρ_cd.continuousOn.inv₀ fun y hy => (chartVolumeDensity_pos g he hy).ne').mul
      (continuousOn_finsetSum _ fun i _ => hf_cont i)
  have he_cont : ContinuousOn (e.extend I) e.source :=
    (e.contMDiffOn_extend he).continuousOn
  exact hcoord_cont.comp he_cont (fun p hp =>
    (e.extend I).map_source ((e.extend_source (I := I)).symm ▸ hp))

/-- Leibniz product rule for `chartDivergence` under multiplication by a `C¹` scalar field. -/
theorem chartDivergence_smul (g : PseudoRiemannianMetric I M)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I ∞ M)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) 1 φ)
    {X : PseudoRiemannianMetric.TangentField I M}
    (hX : ContMDiff I I.tangent 1 (T% X))
    {p : M} (hp : p ∈ e.source) :
    chartDivergence g e (fun q => φ q • X q) p =
      φ p * chartDivergence g e X p +
        fderivWithin ℝ (φ ∘ (e.extend I).symm) (range I) (e.extend I p)
          (chartVecCoord e X (e.extend I p)) := by
  set y : Euc := e.extend I p
  have hy : y ∈ (e.extend I).target :=
    (e.extend I).map_source ((e.extend_source (I := I)).symm ▸ hp)
  have hleft : (e.extend I).symm y = p :=
    (e.extend I).left_inv ((e.extend_source (I := I)).symm ▸ hp)
  have hρ_pos : 0 < chartVolumeDensity g e y := chartVolumeDensity_pos g he hy
  have ht_eq : (e.extend I).target =ᶠ[𝓝 y] range I :=
    extend_target_eventuallyEq_range (I := I) e hy
  have hφ_cd : ContDiffWithinAt ℝ 1 (φ ∘ (e.extend I).symm) (range I) y := by
    have hφp : ContMDiffAt I 𝓘(ℝ, ℝ) 1 φ ((e.extend I).symm y) := hleft.symm ▸ hφ p
    exact contMDiffWithinAt_iff_contDiffWithinAt.mp
      (hφp.comp_contMDiffWithinAt y ((contMDiffWithinAt_extend_symm_range he hy).of_le (by simp)))
  have hφ_diff : DifferentiableWithinAt ℝ (φ ∘ (e.extend I).symm) (range I) y :=
    hφ_cd.differentiableWithinAt one_ne_zero
  have hF_diff : ∀ i : Fin n,
      DifferentiableWithinAt ℝ (fun z => chartVolumeDensity g e z * chartVecCoord e X z i)
        (range I) y := fun i => by
    have hρ_d := ((chartVolumeDensity_contDiffOn g he).of_le (by simp : (1 : ℕ∞ω) ≤ ∞) y hy).congr_set ht_eq
    have hX_d := (chartVecCoord_contDiffOn he hX y hy).congr_set ht_eq
    exact (hρ_d.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffWithinAt hX_d)).differentiableWithinAt
      one_ne_zero
  have hterm : ∀ i : Fin n,
      fderivWithin ℝ
        (fun z => chartVolumeDensity g e z * chartVecCoord e (fun q => φ q • X q) z i)
        (range I) y (EuclideanSpace.single i 1) =
      φ p * fderivWithin ℝ
        (fun z => chartVolumeDensity g e z * chartVecCoord e X z i)
        (range I) y (EuclideanSpace.single i 1) +
      chartVolumeDensity g e y * chartVecCoord e X y i *
        fderivWithin ℝ (φ ∘ (e.extend I).symm) (range I) y (EuclideanSpace.single i 1) := by
    intro i
    have hfun : (fun z => chartVolumeDensity g e z * chartVecCoord e (fun q => φ q • X q) z i) =
        (φ ∘ (e.extend I).symm) * (fun z => chartVolumeDensity g e z * chartVecCoord e X z i) := by
      funext z
      have hsmul : chartVecCoord e (fun q => φ q • X q) z =
          φ ((e.extend I).symm z) • chartVecCoord e X z :=
        (mfderiv I 𝓘(ℝ, Euc) (e.extend I) ((e.extend I).symm z)).map_smul _ _
      simp only [Pi.mul_apply, Function.comp_apply, hsmul, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hfun, fderivWithin_mul (I.uniqueDiffOn y (e.extend_target_subset_range hy)) hφ_diff (hF_diff i)]
    have hval : (φ ∘ (e.extend I).symm) y = φ p := by change φ ((e.extend I).symm y) = φ p; rw [hleft]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hval]
  have hdφ : ∑ i : Fin n, chartVecCoord e X y i *
      fderivWithin ℝ (φ ∘ (e.extend I).symm) (range I) y (EuclideanSpace.single i 1) =
      fderivWithin ℝ (φ ∘ (e.extend I).symm) (range I) y (chartVecCoord e X y) := by
    have hvec : ∑ j : Fin n, chartVecCoord e X y j • EuclideanSpace.single j (1 : ℝ) =
        chartVecCoord e X y := by
      ext k
      simp [EuclideanSpace.single, Pi.single_apply]
    conv_rhs => rw [← hvec]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  unfold chartDivergence
  have hterm' : ∀ i : Fin n,
      (fderivWithin ℝ
        (fun z => chartVolumeDensity g e z * chartVecCoord e (fun q => φ q • X q) z i)
        (range I) (e.extend I p)) (EuclideanSpace.single i 1) =
      φ p * (fderivWithin ℝ
        (fun z => chartVolumeDensity g e z * chartVecCoord e X z i)
        (range I) (e.extend I p)) (EuclideanSpace.single i 1) +
      chartVolumeDensity g e (e.extend I p) * chartVecCoord e X (e.extend I p) i *
        (fderivWithin ℝ (φ ∘ (e.extend I).symm) (range I) (e.extend I p)) (EuclideanSpace.single i 1) :=
    hterm
  simp_rw [hterm']
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum2 : ∑ i : Fin n, chartVolumeDensity g e y * chartVecCoord e X y i *
      fderivWithin ℝ (φ ∘ (e.extend I).symm) (range I) y (EuclideanSpace.single i 1) =
      chartVolumeDensity g e y *
        ∑ i : Fin n, chartVecCoord e X y i *
          fderivWithin ℝ (φ ∘ (e.extend I).symm) (range I) y (EuclideanSpace.single i 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  change (chartVolumeDensity g e y)⁻¹ *
      (φ p * ∑ i, _ + ∑ i, chartVolumeDensity g e y * chartVecCoord e X y i * _) =
    φ p * ((chartVolumeDensity g e y)⁻¹ * ∑ i, _) +
      fderivWithin ℝ (φ ∘ (e.extend I).symm) (range I) y (chartVecCoord e X y)
  rw [hsum2, hdφ]
  field_simp [hρ_pos.ne']

end TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
