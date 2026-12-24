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

omit [ChartedSpace H M] [IsManifold I ∞ M] in
lemma mem_extend_target_iff (e : OpenPartialHomeomorph M H) {y : Euc} :
    y ∈ (e.extend I).target ↔ y ∈ range I ∧ I.symm y ∈ e.target := by
  rw [e.extend_target, mem_inter_iff, mem_preimage, and_comm]

omit [ChartedSpace H M] [IsManifold I ∞ M] in
lemma extend_target_eventuallyEq_range (e : OpenPartialHomeomorph M H)
    {y : Euc} (hy : y ∈ (e.extend I).target) :
    (e.extend I).target =ᶠ[𝓝 y] range I := by
  have hs : (e.extend I).symm y ∈ e.source :=
    (e.extend_source (I := I)) ▸ (e.extend I).map_target hy
  have h := e.extend_target_eventuallyEqSet (I := I) hs
  rwa [(e.extend I).right_inv hy] at h

omit [ChartedSpace H M] [IsManifold I ∞ M] in
lemma extendCoordChange_source_eventuallyEq_range (e₁ e₂ : OpenPartialHomeomorph M H)
    {y : Euc} (hy : y ∈ (I.extendCoordChange e₁ e₂).source) :
    (I.extendCoordChange e₁ e₂).source =ᶠ[𝓝 y] range I :=
  nhdsWithin_eq_iff_eventuallyEqSet.mp <|
    le_antisymm
      (nhdsWithin_mono y fun _ h => e₁.extend_target_subset_range h.1)
      (le_inf nhdsWithin_le_nhds
        (Filter.le_principal_iff.mpr (I.extendCoordChange_source_mem_nhdsWithin hy)))

omit [ChartedSpace H M] [IsManifold I ∞ M] in
lemma extend_target_uniqueDiffOn (e : OpenPartialHomeomorph M H) :
    UniqueDiffOn ℝ (e.extend I).target := by
  rw [e.extend_target]
  exact I.uniqueDiffOn_preimage e.open_target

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

/-- The Jacobian matrix of `I.extendCoordChange e₁ e₂` at `y`. -/
def transitionJac (I : ModelWithCorners ℝ Euc H) (e₁ e₂ : OpenPartialHomeomorph M H)
    (y : Euc) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (fderivWithin ℝ (I.extendCoordChange e₁ e₂) (range I) y).toLinearMap

omit [ChartedSpace H M] [IsManifold I ∞ M] in
lemma transitionJac_apply (e₁ e₂ : OpenPartialHomeomorph M H) (y : Euc) (i j : Fin n) :
    transitionJac I e₁ e₂ y i j =
      (fderivWithin ℝ (I.extendCoordChange e₁ e₂) (range I) y (EuclideanSpace.single j 1)) i := by
  simp [transitionJac, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]

omit [ChartedSpace H M] [IsManifold I ∞ M] in
lemma transitionJac_det (e₁ e₂ : OpenPartialHomeomorph M H) (y : Euc) :
    (transitionJac I e₁ e₂ y).det =
      (fderivWithin ℝ (I.extendCoordChange e₁ e₂) (range I) y).det := by
  simp [transitionJac]

private lemma mfderivWithin_self_eq_fderivWithin (f : Euc → Euc) (s : Set Euc) (y : Euc) :
    mfderiv[s] f y = fderivWithin ℝ f s y := by
  rw [mfderivWithin_eq_fderivWithin]
  rfl

omit [IsManifold I ∞ M] in
lemma mfderivWithin_transition_eq_comp {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I ∞ M)
    {y : Euc} (hy : y ∈ (I.extendCoordChange e₁ e₂).source) :
    fderivWithin ℝ (I.extendCoordChange e₁ e₂) (range I) y =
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
    (I.uniqueMDiffOn y (e₁.extend_target_subset_range hy.1))

omit [IsManifold I ∞ M] in
theorem transitionJac_isUnit {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I ∞ M)
    {y : Euc} (hy : y ∈ (I.extendCoordChange e₁ e₂).source) :
    IsUnit (transitionJac I e₁ e₂ y).det := by
  have hinv := I.isInvertible_fderivWithin_extendCoordChange (by simp : (∞ : ℕ∞ω) ≠ 0) he₁ he₂ hy
  rw [fderivWithin_congr_set (extendCoordChange_source_eventuallyEq_range e₁ e₂ hy)] at hinv
  obtain ⟨L, hL⟩ := hinv
  rw [transitionJac_det, ← hL]
  exact LinearEquiv.isUnit_det' L.toLinearEquiv

omit [IsManifold I ∞ M] in
/-- Chain rule for `mfderivWithin (e₁.extend I).symm` under a chart transition. -/
lemma mfderivWithin_extend_symm_eq_comp_transition {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I ∞ M)
    {y : Euc} (hy : y ∈ (I.extendCoordChange e₁ e₂).source) (v : Euc) :
    mfderiv[range I] (e₁.extend I).symm y v =
      mfderiv[range I] (e₂.extend I).symm (I.extendCoordChange e₁ e₂ y)
        (fderivWithin ℝ (I.extendCoordChange e₁ e₂) (range I) y v) := by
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
    {y : Euc} (hy : y ∈ (I.extendCoordChange e₁ e₂).source) :
    chartGram g e₁ y =
      (transitionJac I e₁ e₂ y)ᵀ *
        chartGram g e₂ (I.extendCoordChange e₁ e₂ y) *
        transitionJac I e₁ e₂ y := by
  have hbase : (e₁.extend I).symm y = (e₂.extend I).symm (I.extendCoordChange e₁ e₂ y) := by
    change (e₁.extend I).symm y = (e₂.extend I).symm (e₂.extend I ((e₁.extend I).symm y))
    exact ((e₂.extend I).left_inv hy.2).symm
  have hbasis_exp : ∀ a : Fin n,
      fderivWithin ℝ (I.extendCoordChange e₁ e₂) (range I) y (EuclideanSpace.single a 1) =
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
    rw [hL, hL, map_sum (g.form p), _root_.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul (g.form p), _root_.smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul]
  have hstep :
      g.form ((e₁.extend I).symm y)
        (mfderiv[range I] (e₂.extend I).symm (I.extendCoordChange e₁ e₂ y)
          (∑ k : Fin n, transitionJac I e₁ e₂ y k a • EuclideanSpace.single k 1))
        (mfderiv[range I] (e₂.extend I).symm (I.extendCoordChange e₁ e₂ y)
          (∑ l : Fin n, transitionJac I e₁ e₂ y l b • EuclideanSpace.single l 1)) =
      g.form ((e₂.extend I).symm (I.extendCoordChange e₁ e₂ y))
        (mfderiv[range I] (e₂.extend I).symm (I.extendCoordChange e₁ e₂ y)
          (∑ k : Fin n, transitionJac I e₁ e₂ y k a • EuclideanSpace.single k 1))
        (mfderiv[range I] (e₂.extend I).symm (I.extendCoordChange e₁ e₂ y)
          (∑ l : Fin n, transitionJac I e₁ e₂ y l b • EuclideanSpace.single l 1)) := by
    have : ∀ (p₁ p₂ : M) (h : p₁ = p₂) (u v : Euc),
        g.form p₁ u v = g.form p₂ u v := by
      rintro p _ rfl u v; rfl
    exact this _ _ hbase _ _
  refine hstep.trans ?_
  have hres := hbil ((e₂.extend I).symm (I.extendCoordChange e₁ e₂ y))
    (I.extendCoordChange e₁ e₂ y)
    (mfderiv[range I] (e₂.extend I).symm (I.extendCoordChange e₁ e₂ y))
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
    {y : Euc} (hy : y ∈ (I.extendCoordChange e₁ e₂).source) :
    chartVolumeDensity g e₁ y =
      |(fderivWithin ℝ (I.extendCoordChange e₁ e₂) (range I) y).det| *
        chartVolumeDensity g e₂ (I.extendCoordChange e₁ e₂ y) := by
  unfold chartVolumeDensity
  rw [chartGram_transform g he₁ he₂ hy, sqrt_abs_det_congruence, transitionJac_det]

omit [IsManifold I ∞ M] in
lemma contMDiffWithinAt_extend_symm_range {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {y₀ : Euc} (hy₀ : y₀ ∈ (e.extend I).target) :
    ContMDiffWithinAt 𝓘(ℝ, Euc) I ∞ (e.extend I).symm (range I) y₀ := by
  have h1 : ContMDiffWithinAt 𝓘(ℝ, Euc) I ∞ (e.extend I).symm (e.extend I).target y₀ :=
    (contMDiffOn_extend_symm he) y₀ (e.extend_target' (I := I) ▸ hy₀)
      |> fun h => h.congr_set (by
        rw [← e.extend_target' (I := I)])
  exact h1.congr_set (extend_target_eventuallyEq_range (I := I) e hy₀)

/-- Smoothness of the metric Gram matrix entries in any maximal-atlas chart. -/
theorem chartGram_contDiffOn (g : PseudoRiemannianMetric I M)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I ∞ M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun y => chartGram g e y i j) (e.extend I).target := by
  intro y₀ hy₀
  have hsymm := contMDiffWithinAt_extend_symm_range he hy₀
  have hv_cmd : ∀ v : Euc,
      ContMDiffWithinAt 𝓘(ℝ, Euc) I.tangent ∞
        (fun y : Euc => Bundle.TotalSpace.mk' Euc ((e.extend I).symm y)
          (mfderiv[range I] (e.extend I).symm y v)) (range I) y₀ := fun v =>
    (ContMDiffWithinAt.contMDiffWithinAt_tangentMapWithin
      (x₀ := (⟨y₀, v⟩ : TangentBundle 𝓘(ℝ, Euc) Euc))
      (s := range I)
      (show (⟨y₀, v⟩ : TangentBundle 𝓘(ℝ, Euc) Euc) ∈ Bundle.TotalSpace.proj ⁻¹' range I from
        e.extend_target_subset_range hy₀)
      hsymm (by simp) I.uniqueMDiffOn).comp y₀
      (contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt.mpr contDiffWithinAt_const)
      (fun _ hy => hy)
  have hg_cmd : ContMDiffWithinAt 𝓘(ℝ, Euc)
      (I.prod 𝓘(ℝ, Euc →L[ℝ] Euc →L[ℝ] ℝ)) ∞
      (fun y : Euc => Bundle.TotalSpace.mk' (Euc →L[ℝ] Euc →L[ℝ] ℝ)
        (E := fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        ((e.extend I).symm y) (g.form ((e.extend I).symm y))) (range I) y₀ :=
    (g.smooth_form ((e.extend I).symm y₀)).comp_contMDiffWithinAt y₀ hsymm
  have heval := ContMDiffWithinAt.clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := fun _ : M => ℝ) hg_cmd
    (hv_cmd (EuclideanSpace.single i 1)) (hv_cmd (EuclideanSpace.single j 1))
  exact (contMDiffWithinAt_iff_contDiffWithinAt.mp
    ((contMDiffWithinAt_totalSpace.mp heval).2)).mono e.extend_target_subset_range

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
      contDiffOn_const.mul (contDiffOn_prod fun i _ =>
        chartGram_contDiffOn g he (σ i) i)
  exact (hdet.abs fun y hy => (chartGram_isUnit g he hy).ne_zero).sqrt
    fun y hy => abs_ne_zero.mpr (chartGram_isUnit g he hy).ne_zero

/-- `C¹` regularity of coordinate components of a `C¹` vector field in any maximal-atlas chart. -/
theorem chartVecCoord_contDiffOn {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M)
    {X : PseudoRiemannianMetric.TangentField I M}
    (hX : ContMDiff I I.tangent 1 (T% X)) :
    ContDiffOn ℝ 1 (chartVecCoord e X) (e.extend I).target := by
  intro y₀ hy₀
  have hpt : (e.extend I).symm y₀ ∈ e.source := (e.extend_source (I := I)) ▸ (e.extend I).map_target hy₀
  have htm := ((e.contMDiffOn_extend (I := I) he).contMDiffAt
    (e.open_source.mem_nhds hpt)).contMDiffAt_tangentMap
    (X := ⟨(e.extend I).symm y₀, X ((e.extend I).symm y₀)⟩)
    (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)
  have hX_symm := (hX ((e.extend I).symm y₀)).comp_contMDiffWithinAt y₀
    ((contMDiffWithinAt_extend_symm_range he hy₀).of_le (by simp))
  have hsnd := (contMDiff_snd_tangentBundle_modelSpace Euc 𝓘(ℝ, Euc)).contMDiffAt.comp_contMDiffWithinAt
    y₀ (htm.comp_contMDiffWithinAt y₀ hX_symm)
  exact (contMDiffWithinAt_iff_contDiffWithinAt.mp hsnd).mono e.extend_target_subset_range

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
