module

public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.BoundaryGeometry
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Sum

/-!
# Intrinsic volume measure, boundary measure, and chart-independent divergence

On a compact Hausdorff smooth manifold `M` (with or without boundary), this module constructs:

1. The intrinsic pseudo-Riemannian/Riemannian volume measure `metricVolumeMeasure`, glued from
   local coordinate densities `√|det g| dV` via Mathlib's `SmoothPartitionOfUnity`, and proves
   independence of the choice of charts and partition of unity via the Jacobian change-of-variables
   theorem (handling both orientation-preserving and orientation-reversing transitions).
2. Chart independence of `chartDivergence g e X p` across overlapping charts (proved via interior
   smooth bump functions, `integral_divergence_eq_zero_of_hasCompactSupport`, and density of the
   interior), defining the canonical global `metricDivergence g X p`.
3. For half-space manifolds `𝓡∂ (m + 1)`, the intrinsic boundary measure `boundaryMeasure` glued
   from `boundaryVolumeDensity` on the open boundary chart domains in `ℝ^m`, together with chart
   independence, finiteness, and support on the manifold boundary `∂M`.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

section GeneralModel

variable {n : ℕ} {H M : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]

local notation "Euc" => EuclideanSpace ℝ (Fin n)

omit [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] in
private lemma continuousOn_extend_symm (e : OpenPartialHomeomorph M H) :
    ContinuousOn (e.extend I).symm (e.extend I).target :=
  e.continuousOn_symm.comp I.continuous_invFun.continuousOn
    (fun _ hy => ((mem_extend_target_iff (I := I) e).mp hy).2)

omit [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] in
private lemma mem_interior_extend_target_iff (e : OpenPartialHomeomorph M H) {y : Euc} :
    y ∈ interior (e.extend I).target ↔ y ∈ (e.extend I).target ∧ y ∈ interior (range I) := by
  rw [e.extend_target, interior_inter,
    show interior (I.symm ⁻¹' e.target) = I.symm ⁻¹' e.target from
      (e.open_target.preimage I.continuous_invFun).interior_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, interior_subset h2⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩

private lemma setLIntegral_eq_of_subset_of_ae_sdiff_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s₁ s₂ : Set α} {f : α → ℝ≥0∞}
    (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂) (hsub : s₁ ⊆ s₂)
    (hzero : ∀ᵐ x ∂μ, x ∈ s₂ \ s₁ → f x = 0) :
    ∫⁻ x in s₁, f x ∂μ = ∫⁻ x in s₂, f x ∂μ := by
  have hunion : s₁ ∪ (s₂ \ s₁) = s₂ := union_sdiff_cancel hsub
  have hdisj : Disjoint s₁ (s₂ \ s₁) := disjoint_sdiff_self_right
  rw [← hunion, lintegral_union (hs₂.diff hs₁) hdisj]
  have h0 : ∫⁻ x in s₂ \ s₁, f x ∂μ = 0 := by
    rw [lintegral_congr_ae ((ae_restrict_iff' (hs₂.diff hs₁)).mpr hzero), lintegral_zero]
  rw [h0, add_zero]

private lemma setIntegral_eq_of_subset_of_ae_sdiff_eq_zero' {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s₁ s₂ : Set α} {f : α → ℝ}
    (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂) (hsub : s₁ ⊆ s₂)
    (hzero : ∀ᵐ x ∂μ, x ∈ s₂ \ s₁ → f x = 0) :
    ∫ x in s₁, f x ∂μ = ∫ x in s₂, f x ∂μ := by
  rw [← integral_indicator hs₁, ← integral_indicator hs₂]
  refine integral_congr_ae (hzero.mono fun x hx => ?_)
  by_cases h1 : x ∈ s₁
  · simp [h1, hsub h1]
  · by_cases h2 : x ∈ s₂
    · simp [h1, h2, hx ⟨h2, h1⟩]
    · simp [h1, h2]

private lemma integrableOn_of_compact_subset {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] [T2Space α]
    {μ : Measure α} {s K : Set α} {f : α → ℝ}
    (hs : MeasurableSet s) (hKc : IsCompact K) (hKs : K ⊆ s)
    (hK : IntegrableOn f K μ) (hzero : ∀ x ∈ s, x ∉ K → f x = 0) :
    IntegrableOn f s μ := by
  have hunion : K ∪ (s \ K) = s := union_sdiff_cancel hKs
  rw [← hunion]
  refine hK.union ?_
  exact (integrableOn_zero (s := s \ K) (μ := μ)).congr_fun
    (fun x hx => (hzero x hx.1 hx.2).symm) (hs.diff hKc.isClosed.measurableSet)

private def directionalDeriv (φ : M → ℝ) {p : M} (v : TangentSpace I p) : ℝ :=
  mfderiv I 𝓘(ℝ, ℝ) φ p v

/-- Regularity assumptions satisfied by both the boundaryless model `𝓘(ℝ, Euc)` and the
half-space model `𝓡∂ (m + 1)`: the frontier of `range I` has zero Lebesgue measure, transition maps
preserve the interior of `range I`, and the manifold interior is dense. -/
structure AdmissibleModel (I : ModelWithCorners ℝ Euc H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] : Prop where
  volume_frontier_zero : volume (frontier (range I)) = 0
  transition_interior_iff : ∀ {e₁ e₂ : OpenPartialHomeomorph M H},
    e₁ ∈ IsManifold.maximalAtlas I ∞ M → e₂ ∈ IsManifold.maximalAtlas I ∞ M →
    ∀ (y : Euc), y ∈ chartOverlap I e₁ e₂ →
      (chartTransition I e₁ e₂ y ∈ interior (range I) ↔ y ∈ interior (range I))
  dense_interior : Dense (I.interior M)

theorem admissibleModel_boundaryless {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ N] :
    AdmissibleModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N := by
  refine ⟨?_, ?_, ?_⟩
  · simp [frontier_univ]
  · intro _ _ _ _ _ _; simp [interior_univ]
  · have h : (𝓘(ℝ, EuclideanSpace ℝ (Fin n))).interior N = univ := by
      ext x
      change (𝓘(ℝ, EuclideanSpace ℝ (Fin n))).IsInteriorPoint x ↔ True
      simp only [ModelWithCorners.isInteriorPoint_iff, iff_true,
        extChartAt_coe, extChartAt_target, modelWithCornersSelf_coe, id_eq,
        modelWithCornersSelf_coe_symm, preimage_id_eq, range_id, inter_univ]
      rw [(chartAt (EuclideanSpace ℝ (Fin n)) x).open_target.interior_eq]
      exact (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
    rw [h]; exact dense_univ

theorem admissibleModel_halfSpace {m : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [IsManifold (𝓡∂ (m + 1)) ∞ N] :
    AdmissibleModel (𝓡∂ (m + 1)) N := by
  refine ⟨volume_frontier_range_halfSpace m, ?_, ?_⟩
  · intro e₁ e₂ he₁ he₂ y hy
    rw [range_modelWithCornersEuclideanHalfSpace, interior_halfSpaceSet]
    have h1 : 0 ≤ y.ofLp 0 :=
      (range_modelWithCornersEuclideanHalfSpace m ▸ chartOverlap_subset_range e₁ e₂ hy :
        y ∈ halfSpaceSet m)
    have h2 : 0 ≤ (chartTransition (𝓡∂ (m + 1)) e₁ e₂ y).ofLp 0 :=
      (range_modelWithCornersEuclideanHalfSpace m ▸
        chartOverlap_subset_range e₂ e₁ (chartTransition_mapsTo e₁ e₂ hy) :
        chartTransition (𝓡∂ (m + 1)) e₁ e₂ y ∈ halfSpaceSet m)
    change 0 < (chartTransition (𝓡∂ (m + 1)) e₁ e₂ y).ofLp 0 ↔ 0 < y.ofLp 0
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
    simp only [h1, h2, true_and]
    exact not_congr (by simpa only [eq_comm] using transition_zero_iff he₁ he₂ hy)
  · intro p
    rw [mem_closure_iff_nhds]
    intro U hU
    let e := chartAt (EuclideanHalfSpace (m + 1)) p
    have hp : p ∈ e.source := mem_chart_source _ p
    set y : EuclideanSpace ℝ (Fin (m + 1)) := e.extend (𝓡∂ (m + 1)) p
    have hy : y ∈ (e.extend (𝓡∂ (m + 1))).target :=
      (e.extend (𝓡∂ (m + 1))).map_source ((e.extend_source (I := 𝓡∂ (m + 1))).symm ▸ hp)
    have hleft : (e.extend (𝓡∂ (m + 1))).symm y = p :=
      (e.extend (𝓡∂ (m + 1))).left_inv ((e.extend_source (I := 𝓡∂ (m + 1))).symm ▸ hp)
    have hcont : ContinuousWithinAt (e.extend (𝓡∂ (m + 1))).symm (e.extend (𝓡∂ (m + 1))).target y :=
      (continuousOn_extend_symm (I := 𝓡∂ (m + 1)) e) y hy
    have hpre : (e.extend (𝓡∂ (m + 1))).symm ⁻¹' U ∈ 𝓝[(e.extend (𝓡∂ (m + 1))).target] y :=
      hcont.preimage_mem_nhdsWithin (by rwa [hleft])
    rw [nhdsWithin_eq_iff_eventuallyEqSet.mpr (extend_target_eventuallyEq_range e hy)] at hpre
    let seq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun k => y + ((k + 1 : ℝ)⁻¹) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
    have hseq_pos : ∀ k : ℕ, 0 < (seq k).ofLp 0 := fun k => by
      have hy0 : 0 ≤ y.ofLp 0 :=
        (range_modelWithCornersEuclideanHalfSpace m ▸ e.extend_target_subset_range hy : y ∈ halfSpaceSet m)
      have hpos : (0 : ℝ) < (k + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      have hval : (seq k).ofLp 0 = y.ofLp 0 + (k + 1 : ℝ)⁻¹ := by
        simp [seq, EuclideanSpace.single]
      linarith
    have hseq_tend : Tendsto seq atTop (𝓝 y) := by
      have hinv : Tendsto (fun k : ℕ => ((k + 1 : ℝ)⁻¹)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa [seq] using (hinv.smul_const (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))).const_add y
    have hseq_nh : Tendsto seq atTop (𝓝[range (𝓡∂ (m + 1))] y) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
        (Filter.Eventually.of_forall fun k => by
          rw [range_modelWithCornersEuclideanHalfSpace]
          exact le_of_lt (hseq_pos k))
    have hev_tgt : ∀ᶠ k in atTop, seq k ∈ (e.extend (𝓡∂ (m + 1))).target := by
      filter_upwards [hseq_tend.eventually (extend_target_eventuallyEq_range e hy)] with k hk
      exact (show (seq k ∈ (e.extend (𝓡∂ (m + 1))).target) =
        (seq k ∈ range (𝓡∂ (m + 1))) from hk).symm ▸ (by
          rw [range_modelWithCornersEuclideanHalfSpace]; exact le_of_lt (hseq_pos k))
    obtain ⟨k, hkU, hkt⟩ := (hseq_nh.eventually hpre |>.and hev_tgt).exists
    have hpk_src : (e.extend (𝓡∂ (m + 1))).symm (seq k) ∈ e.source :=
      (e.extend_source (I := 𝓡∂ (m + 1))) ▸ (e.extend (𝓡∂ (m + 1))).map_target hkt
    have hnotbd : ¬ (𝓡∂ (m + 1)).IsBoundaryPoint ((e.extend (𝓡∂ (m + 1))).symm (seq k)) := by
      rw [isBoundaryPoint_iff_extend_zero (IsManifold.chart_mem_maximalAtlas p) hpk_src,
        (e.extend (𝓡∂ (m + 1))).right_inv hkt]
      exact (hseq_pos k).ne'
    exact ⟨(e.extend (𝓡∂ (m + 1))).symm (seq k), hkU,
      not_not.mp (((𝓡∂ (m + 1)).isBoundaryPoint_iff_not_isInteriorPoint _).not.mp hnotbd)⟩

/-- Non-negative coordinate Lebesgue integral of `f : M → ℝ≥0∞` weighted by `√|det g|`. -/
def chartLIntegral (g : PseudoRiemannianMetric I M) (e : OpenPartialHomeomorph M H)
    (f : M → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y in (e.extend I).target,
    ENNReal.ofReal (chartVolumeDensity g e y) * f ((e.extend I).symm y) ∂volume

omit [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] in
lemma measurableSet_extend_target (e : OpenPartialHomeomorph M H) :
    MeasurableSet (e.extend I).target := by
  rw [e.extend_target]
  exact (e.open_target.preimage I.continuous_invFun).measurableSet.inter
    I.isClosed_range.measurableSet

omit [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] in
lemma isOpen_chartOverlap_inter_interior (e₁ e₂ : OpenPartialHomeomorph M H) :
    IsOpen (chartOverlap I e₁ e₂ ∩ interior (range I)) := by
  have heq : chartOverlap I e₁ e₂ ∩ interior (range I) =
      ((I.symm ⁻¹' e₁.target) ∩ (fun z : Euc => e₁.symm (I.symm z)) ⁻¹' e₂.source) ∩
        interior (range I) := by
    ext y
    simp only [chartOverlap, mem_inter_iff, mem_extend_target_iff, mem_preimage]
    constructor
    · rintro ⟨⟨⟨_, h1⟩, h2⟩, hi⟩
      exact ⟨⟨h1, (e₂.extend_source (I := I)) ▸ h2⟩, hi⟩
    · rintro ⟨⟨h1, h2⟩, hi⟩
      exact ⟨⟨⟨interior_subset hi, h1⟩, (e₂.extend_source (I := I)).symm ▸ h2⟩, hi⟩
  rw [heq]
  have hcont : ContinuousOn (fun z : Euc => e₁.symm (I.symm z)) (I.symm ⁻¹' e₁.target) :=
    e₁.continuousOn_symm.comp I.continuous_invFun.continuousOn (fun _ hz => hz)
  exact (hcont.isOpen_inter_preimage (e₁.open_target.preimage I.continuous_invFun)
    e₂.open_source).inter isOpen_interior

omit [MeasurableSpace M] [BorelSpace M] in
/-- Coordinate change-of-variables invariance of `chartLIntegral` for functions supported inside
the overlap of two maximal-atlas charts. -/
theorem chartLIntegral_eq_of_support_subset (hadm : AdmissibleModel I M)
    (g : PseudoRiemannianMetric I M)
    {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I ∞ M)
    {f : M → ℝ≥0∞} (hsupp : ∀ p : M, f p ≠ 0 → p ∈ e₁.source ∩ e₂.source) :
    chartLIntegral g e₁ f = chartLIntegral g e₂ f := by
  set s₁ : Set Euc := chartOverlap I e₁ e₂ ∩ interior (range I)
  set s₂ : Set Euc := chartOverlap I e₂ e₁ ∩ interior (range I)
  have hs₁_open : IsOpen s₁ := isOpen_chartOverlap_inter_interior e₁ e₂
  have hrestrict : ∀ (ea eb : OpenPartialHomeomorph M H)
      (hsup : ∀ p, f p ≠ 0 → p ∈ ea.source ∩ eb.source),
      chartLIntegral g ea f =
        ∫⁻ y in chartOverlap I ea eb ∩ interior (range I),
          ENNReal.ofReal (chartVolumeDensity g ea y) * f ((ea.extend I).symm y) ∂volume := by
    intro ea eb hsup
    unfold chartLIntegral
    symm
    refine setLIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (isOpen_chartOverlap_inter_interior ea eb).measurableSet
      (measurableSet_extend_target ea) (fun _ hy => hy.1.1) ?_
    filter_upwards [compl_mem_ae_iff.mpr hadm.volume_frontier_zero] with y hy_nfr hy_diff
    have hy_r : y ∈ range I := ea.extend_target_subset_range hy_diff.1
    have hy_int : y ∈ interior (range I) := by
      by_contra hni; exact hy_nfr ⟨subset_closure hy_r, hni⟩
    have hnot_eb : (ea.extend I).symm y ∉ eb.source := fun hmem =>
      hy_diff.2 ⟨⟨hy_diff.1, (eb.extend_source (I := I)).symm ▸ hmem⟩, hy_int⟩
    have hf0 : f ((ea.extend I).symm y) = 0 := by
      by_contra hne; exact hnot_eb (hsup _ hne).2
    rw [hf0, mul_zero]
  rw [hrestrict e₁ e₂ hsupp, hrestrict e₂ e₁ (fun p hp => (hsupp p hp).symm)]
  have himg : chartTransition I e₁ e₂ '' s₁ = s₂ := by
    ext z
    constructor
    · rintro ⟨y, ⟨hy_ov, hy_int⟩, rfl⟩
      exact ⟨chartTransition_mapsTo e₁ e₂ hy_ov,
        (hadm.transition_interior_iff he₁ he₂ y hy_ov).mpr hy_int⟩
    · rintro ⟨hz_ov, hz_int⟩
      refine ⟨chartTransition I e₂ e₁ z, ⟨chartTransition_mapsTo e₂ e₁ hz_ov,
        (hadm.transition_interior_iff he₂ he₁ z hz_ov).mpr hz_int⟩, ?_⟩
      simp only [chartTransition, Function.comp_apply]
      rw [(e₁.extend I).left_inv hz_ov.2, (e₂.extend I).right_inv hz_ov.1]
  have hf' : ∀ y ∈ s₁,
      HasFDerivWithinAt (chartTransition I e₁ e₂)
        (fderivWithin ℝ (chartTransition I e₁ e₂) (range I) y) s₁ y := by
    intro y hy
    have hcd := ((chartTransition_contDiffOn he₁ he₂).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)) y hy.1).congr_set
      (chartOverlap_eventuallyEq_range (I := I) e₁ e₂ hy.1)
    exact (hcd.differentiableWithinAt one_ne_zero).hasFDerivWithinAt.mono
      (fun _ hw => chartOverlap_subset_range e₁ e₂ hw.1)
  have hinj : InjOn (chartTransition I e₁ e₂) s₁ :=
    (chartTransition_injOn e₁ e₂).mono inter_subset_left
  change ∫⁻ y in s₁, _ ∂volume = ∫⁻ y in s₂, _ ∂volume
  rw [← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs₁_open.measurableSet hf' hinj]
  refine setLIntegral_congr_fun hs₁_open.measurableSet fun y hy => ?_
  have hbase : (e₂.extend I).symm (chartTransition I e₁ e₂ y) = (e₁.extend I).symm y := by
    change (e₂.extend I).symm (e₂.extend I ((e₁.extend I).symm y)) = (e₁.extend I).symm y
    exact (e₂.extend I).left_inv hy.1.2
  rw [hbase, chartVolumeDensity_transform g he₁ he₂ hy.1, ENNReal.ofReal_mul (abs_nonneg _),
    mul_assoc]

omit [MeasurableSpace M] [BorelSpace M] in
/-- Real-valued coordinate change-of-variables invariance for Bochner integrals of functions
supported inside the overlap of two maximal-atlas charts. -/
theorem chartIntegral_eq_of_support_subset (hadm : AdmissibleModel I M)
    (g : PseudoRiemannianMetric I M)
    {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I ∞ M)
    {f : M → ℝ} (hsupp : ∀ p : M, f p ≠ 0 → p ∈ e₁.source ∩ e₂.source) :
    ∫ y in (e₁.extend I).target, chartVolumeDensity g e₁ y * f ((e₁.extend I).symm y) ∂volume =
    ∫ y in (e₂.extend I).target, chartVolumeDensity g e₂ y * f ((e₂.extend I).symm y) ∂volume := by
  set s₁ : Set Euc := chartOverlap I e₁ e₂ ∩ interior (range I)
  set s₂ : Set Euc := chartOverlap I e₂ e₁ ∩ interior (range I)
  have hs₁_open : IsOpen s₁ := isOpen_chartOverlap_inter_interior e₁ e₂
  have hrestrict : ∀ (ea eb : OpenPartialHomeomorph M H)
      (hsup : ∀ p, f p ≠ 0 → p ∈ ea.source ∩ eb.source),
      ∫ y in (ea.extend I).target, chartVolumeDensity g ea y * f ((ea.extend I).symm y) ∂volume =
      ∫ y in chartOverlap I ea eb ∩ interior (range I),
        chartVolumeDensity g ea y * f ((ea.extend I).symm y) ∂volume := by
    intro ea eb hsup
    symm
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero'
      (isOpen_chartOverlap_inter_interior ea eb).measurableSet
      (measurableSet_extend_target ea) (fun _ hy => hy.1.1) ?_
    filter_upwards [compl_mem_ae_iff.mpr hadm.volume_frontier_zero] with y hy_nfr hy_diff
    have hy_r : y ∈ range I := ea.extend_target_subset_range hy_diff.1
    have hy_int : y ∈ interior (range I) := by
      by_contra hni; exact hy_nfr ⟨subset_closure hy_r, hni⟩
    have hnot_eb : (ea.extend I).symm y ∉ eb.source := fun hmem =>
      hy_diff.2 ⟨⟨hy_diff.1, (eb.extend_source (I := I)).symm ▸ hmem⟩, hy_int⟩
    have hf0 : f ((ea.extend I).symm y) = 0 := by
      by_contra hne; exact hnot_eb (hsup _ hne).2
    rw [hf0, mul_zero]
  rw [hrestrict e₁ e₂ hsupp, hrestrict e₂ e₁ (fun p hp => (hsupp p hp).symm)]
  have himg : chartTransition I e₁ e₂ '' s₁ = s₂ := by
    ext z
    constructor
    · rintro ⟨y, ⟨hy_ov, hy_int⟩, rfl⟩
      exact ⟨chartTransition_mapsTo e₁ e₂ hy_ov,
        (hadm.transition_interior_iff he₁ he₂ y hy_ov).mpr hy_int⟩
    · rintro ⟨hz_ov, hz_int⟩
      refine ⟨chartTransition I e₂ e₁ z, ⟨chartTransition_mapsTo e₂ e₁ hz_ov,
        (hadm.transition_interior_iff he₂ he₁ z hz_ov).mpr hz_int⟩, ?_⟩
      simp only [chartTransition, Function.comp_apply]
      rw [(e₁.extend I).left_inv hz_ov.2, (e₂.extend I).right_inv hz_ov.1]
  have hf' : ∀ y ∈ s₁,
      HasFDerivWithinAt (chartTransition I e₁ e₂)
        (fderivWithin ℝ (chartTransition I e₁ e₂) (range I) y) s₁ y := by
    intro y hy
    have hcd := ((chartTransition_contDiffOn he₁ he₂).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)) y hy.1).congr_set
      (chartOverlap_eventuallyEq_range (I := I) e₁ e₂ hy.1)
    exact (hcd.differentiableWithinAt one_ne_zero).hasFDerivWithinAt.mono
      (fun _ hw => chartOverlap_subset_range e₁ e₂ hw.1)
  have hinj : InjOn (chartTransition I e₁ e₂) s₁ :=
    (chartTransition_injOn e₁ e₂).mono inter_subset_left
  change ∫ y in s₁, _ ∂volume = ∫ y in s₂, _ ∂volume
  rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume hs₁_open.measurableSet hf' hinj]
  refine setIntegral_congr_fun hs₁_open.measurableSet fun y hy => ?_
  have hbase : (e₂.extend I).symm (chartTransition I e₁ e₂ y) = (e₁.extend I).symm y := by
    change (e₂.extend I).symm (e₂.extend I ((e₁.extend I).symm y)) = (e₁.extend I).symm y
    exact (e₂.extend I).left_inv hy.1.2
  simp only [smul_eq_mul, hbase]
  rw [chartVolumeDensity_transform g he₁ he₂ hy.1, mul_assoc]

/-- The local measure obtained by pushing forward `√|det g| dV` along `(e.extend I).symm`. -/
def chartMeasure (g : PseudoRiemannianMetric I M) (e : OpenPartialHomeomorph M H) : Measure M :=
  Measure.map (e.extend I).symm
    ((volume.restrict (e.extend I).target).withDensity
      (fun y => ENNReal.ofReal (chartVolumeDensity g e y)))

lemma chartMeasure_lintegral (g : PseudoRiemannianMetric I M) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(chartMeasure g e) = chartLIntegral g e f := by
  have ht_meas : MeasurableSet (e.extend I).target := measurableSet_extend_target e
  have hsymm_aem : AEMeasurable (e.extend I).symm
      ((volume.restrict (e.extend I).target).withDensity
        (fun y => ENNReal.ofReal (chartVolumeDensity g e y))) :=
    ((continuousOn_extend_symm e).aemeasurable ht_meas).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hρ_aem : AEMeasurable (fun y => ENNReal.ofReal (chartVolumeDensity g e y))
      (volume.restrict (e.extend I).target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (chartVolumeDensity_contDiffOn g he).continuousOn).aemeasurable ht_meas
  rw [chartMeasure, lintegral_map' hf.aemeasurable hsymm_aem,
    show (fun a => f ((e.extend I).symm a)) = f ∘ (e.extend I).symm from rfl,
    lintegral_withDensity_eq_lintegral_mul₀ hρ_aem
      (hf.comp_aemeasurable ((continuousOn_extend_symm e).aemeasurable ht_meas))]
  rfl

lemma chartMeasure_integral_eq_chartIntegral (g : PseudoRiemannianMetric I M)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I ∞ M)
    {f : M → ℝ} (hf_cont : Continuous f) :
    ∫ x, f x ∂(chartMeasure g e) =
      ∫ y in (e.extend I).target,
        chartVolumeDensity g e y * f ((e.extend I).symm y) ∂volume := by
  have ht_meas : MeasurableSet (e.extend I).target := measurableSet_extend_target e
  have hsymm_aem : AEMeasurable (e.extend I).symm
      ((volume.restrict (e.extend I).target).withDensity
        (fun y => ENNReal.ofReal (chartVolumeDensity g e y))) :=
    ((continuousOn_extend_symm e).aemeasurable ht_meas).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hρ_aem : AEMeasurable (fun y => ENNReal.ofReal (chartVolumeDensity g e y))
      (volume.restrict (e.extend I).target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (chartVolumeDensity_contDiffOn g he).continuousOn).aemeasurable ht_meas
  rw [chartMeasure, integral_map hsymm_aem hf_cont.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hρ_aem
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun ht_meas fun y _ => ?_
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (chartVolumeDensity_nonneg g e y)]

lemma chartMeasure_integrable_of_hasCompactSupport [T2Space M]
    (g : PseudoRiemannianMetric I M) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M)
    {f : M → ℝ} (hf_cont : Continuous f) (hcomp : HasCompactSupport f)
    (hsupp : tsupport f ⊆ e.source) :
    Integrable f (chartMeasure g e) := by
  have ht_meas : MeasurableSet (e.extend I).target := measurableSet_extend_target e
  set K : Set Euc := (e.extend I) '' tsupport f
  have hK_comp : IsCompact K := hcomp.isCompact.image_of_continuousOn
    ((e.contMDiffOn_extend (I := I) he).continuousOn.mono hsupp)
  have hK_sub : K ⊆ (e.extend I).target := by
    rintro _ ⟨p, hp, rfl⟩
    exact (e.extend I).map_source ((e.extend_source (I := I)).symm ▸ hsupp hp)
  have hρf_cont : ContinuousOn (fun y => chartVolumeDensity g e y * f ((e.extend I).symm y))
      (e.extend I).target :=
    (chartVolumeDensity_contDiffOn g he).continuousOn.mul
      (hf_cont.comp_continuousOn (continuousOn_extend_symm e))
  have hρf_int : IntegrableOn (fun y => chartVolumeDensity g e y * f ((e.extend I).symm y))
      (e.extend I).target volume := by
    have hK_int : IntegrableOn (fun y => chartVolumeDensity g e y * f ((e.extend I).symm y))
        K volume := (hρf_cont.mono hK_sub).integrableOn_compact hK_comp
    refine integrableOn_of_compact_subset ht_meas hK_comp hK_sub hK_int fun y hyt hnot => ?_
    have hnot_ts : (e.extend I).symm y ∉ tsupport f := fun hts =>
      hnot ⟨(e.extend I).symm y, hts, (e.extend I).right_inv hyt⟩
    rw [image_eq_zero_of_notMem_tsupport hnot_ts, mul_zero]
  have hsymm_aem : AEMeasurable (e.extend I).symm
      ((volume.restrict (e.extend I).target).withDensity
        (fun y => ENNReal.ofReal (chartVolumeDensity g e y))) :=
    ((continuousOn_extend_symm e).aemeasurable ht_meas).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hρ_aem : AEMeasurable (fun y => ENNReal.ofReal (chartVolumeDensity g e y))
      (volume.restrict (e.extend I).target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (chartVolumeDensity_contDiffOn g he).continuousOn).aemeasurable ht_meas
  rw [chartMeasure, integrable_map_measure hf_cont.aestronglyMeasurable hsymm_aem]
  rw [integrable_withDensity_iff_integrable_smul₀' hρ_aem
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine hρf_int.congr_fun (fun y _ => ?_) ht_meas
  simp [smul_eq_mul, ENNReal.toReal_ofReal (chartVolumeDensity_nonneg g e y)]

/-- Partition-of-unity assembly of the global volume measure for any finite maximal-atlas cover. -/
def metricVolumeMeasureFrom (g : PseudoRiemannianMetric I M) {ι : Type*}
    (e : ι → OpenPartialHomeomorph M H) (ρ : SmoothPartitionOfUnity ι I M univ)
    (s : Finset ι) : Measure M :=
  Measure.sum fun i : s => (chartMeasure g (e i.1)).withDensity (fun x => ENNReal.ofReal (ρ i.1 x))

/-- Independence of `metricVolumeMeasureFrom` from the choice of atlas charts and partition of
unity. -/
private lemma metricVolumeMeasureFrom_apply (g : PseudoRiemannianMetric I M) {ι : Type*}
    (e : ι → OpenPartialHomeomorph M H) (ρ : SmoothPartitionOfUnity ι I M univ)
    (s : Finset ι) (he : ∀ i ∈ s, e i ∈ IsManifold.maximalAtlas I ∞ M)
    {A : Set M} (hA : MeasurableSet A) :
    metricVolumeMeasureFrom g e ρ s A =
      ∑ i ∈ s, chartLIntegral g (e i)
        (fun x => ENNReal.ofReal (ρ i x) * A.indicator 1 x) := by
  unfold metricVolumeMeasureFrom
  rw [Measure.sum_apply_of_countable _ A, tsum_fintype, ← Finset.sum_attach s]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [withDensity_apply _ hA, ← lintegral_indicator hA]
  have hmeas : Measurable (fun x => ENNReal.ofReal (ρ i.1 x) * A.indicator 1 x) :=
    (ENNReal.continuous_ofReal.comp (ρ i.1).contMDiff.continuous).measurable.mul
      (measurable_const.indicator hA)
  rw [← chartMeasure_lintegral g (he i.1 i.2) hmeas]
  congr 1; funext x
  by_cases hx : x ∈ A <;> simp [hx]

private lemma metricVolumeMeasureFrom_split (g : PseudoRiemannianMetric I M) {ιA ιB : Type*}
    (eA : ιA → OpenPartialHomeomorph M H) (ρA : SmoothPartitionOfUnity ιA I M univ)
    (sA : Finset ιA) (heA : ∀ i ∈ sA, eA i ∈ IsManifold.maximalAtlas I ∞ M)
    (ρB : SmoothPartitionOfUnity ιB I M univ) (sB : Finset ιB)
    (hfinB : ∀ x : M, ∑ j ∈ sB, ρB j x = 1) {A : Set M} (hA : MeasurableSet A) :
    ∑ i ∈ sA, chartLIntegral g (eA i) (fun x => ENNReal.ofReal (ρA i x) * A.indicator 1 x) =
    ∑ i ∈ sA, ∑ j ∈ sB, chartLIntegral g (eA i)
      (fun x => ENNReal.ofReal (ρA i x * ρB j x) * A.indicator 1 x) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hpt : ∀ x : M,
      ENNReal.ofReal (ρA i x) * A.indicator 1 x =
      ∑ j ∈ sB, ENNReal.ofReal (ρA i x * ρB j x) * A.indicator 1 x := fun x => by
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      mul_nonneg (ρA.nonneg i x) (ρB.nonneg j x)), ← Finset.mul_sum, hfinB x, mul_one]
  unfold chartLIntegral
  simp_rw [hpt, Finset.mul_sum]
  have hte_meas : MeasurableSet ((eA i).extend I).target := measurableSet_extend_target (eA i)
  have hρ_aem : AEMeasurable (fun y => ENNReal.ofReal (chartVolumeDensity g (eA i) y))
      (volume.restrict ((eA i).extend I).target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (chartVolumeDensity_contDiffOn g (heA i hi)).continuousOn).aemeasurable hte_meas
  exact lintegral_finsetSum' sB fun j _ =>
    hρ_aem.mul (((ENNReal.continuous_ofReal.comp ((ρA i).contMDiff.continuous.mul (ρB j).contMDiff.continuous)).measurable.mul
      (measurable_const.indicator hA)).comp_aemeasurable
      ((continuousOn_extend_symm (eA i)).aemeasurable hte_meas))

theorem metricVolumeMeasureFrom_eq (hadm : AdmissibleModel I M) (g : PseudoRiemannianMetric I M)
    {ι₁ ι₂ : Type*}
    {e₁ : ι₁ → OpenPartialHomeomorph M H} {ρ₁ : SmoothPartitionOfUnity ι₁ I M univ} {s₁ : Finset ι₁}
    (he₁ : ∀ i ∈ s₁, e₁ i ∈ IsManifold.maximalAtlas I ∞ M)
    (hsub₁ : ∀ i, tsupport (ρ₁ i) ⊆ (e₁ i).source)
    (hfin₁ : ∀ x : M, ∑ i ∈ s₁, ρ₁ i x = 1)
    {e₂ : ι₂ → OpenPartialHomeomorph M H} {ρ₂ : SmoothPartitionOfUnity ι₂ I M univ} {s₂ : Finset ι₂}
    (he₂ : ∀ j ∈ s₂, e₂ j ∈ IsManifold.maximalAtlas I ∞ M)
    (hsub₂ : ∀ j, tsupport (ρ₂ j) ⊆ (e₂ j).source)
    (hfin₂ : ∀ x : M, ∑ j ∈ s₂, ρ₂ j x = 1) :
    metricVolumeMeasureFrom g e₁ ρ₁ s₁ = metricVolumeMeasureFrom g e₂ ρ₂ s₂ := by
  ext A hA
  rw [metricVolumeMeasureFrom_apply g e₁ ρ₁ s₁ he₁ hA,
    metricVolumeMeasureFrom_apply g e₂ ρ₂ s₂ he₂ hA,
    metricVolumeMeasureFrom_split g e₁ ρ₁ s₁ he₁ ρ₂ s₂ hfin₂ hA,
    metricVolumeMeasureFrom_split g e₂ ρ₂ s₂ he₂ ρ₁ s₁ hfin₁ hA,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
  have heq := chartLIntegral_eq_of_support_subset hadm g (he₁ i hi) (he₂ j hj)
    (f := fun x => ENNReal.ofReal (ρ₁ i x * ρ₂ j x) * A.indicator 1 x) fun p hp => by
      have hne : ρ₁ i p * ρ₂ j p ≠ 0 := by
        intro h0; exact hp (by simp [h0])
      exact ⟨hsub₁ i (subset_tsupport _ (left_ne_zero_of_mul hne)),
        hsub₂ j (subset_tsupport _ (right_ne_zero_of_mul hne))⟩
  simpa only [mul_comm (ρ₁ i _)] using heq

omit [MeasurableSpace M] [BorelSpace M] in
/-- On a compact space, a locally finite family of sets has only finitely many nonempty members. -/
lemma finite_nonempty_of_locallyFinite [CompactSpace M] {ι : Type*}
    {f : ι → Set M} (hf : LocallyFinite f) :
    { i : ι | (f i).Nonempty }.Finite := by
  choose U hU hfin using hf
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => hU x)
  refine (t.finite_toSet.biUnion fun x _ => hfin x).subset fun i ⟨p, hp⟩ => ?_
  obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.mp (ht.2 (mem_univ p))
  exact mem_iUnion₂.mpr ⟨x, hx, p, hp, hpx⟩

omit [MeasurableSpace M] [BorelSpace M] in
lemma exists_finite_chart_partition [CompactSpace M] [T2Space M] :
    ∃ (ρ : SmoothPartitionOfUnity M I M univ) (s : Finset M),
      (∀ x, tsupport (ρ x) ⊆ (chartAt H x).source) ∧
      (∀ x, ∑ i ∈ s, ρ i x = 1) := by
  obtain ⟨ρ, hsub⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I M
  have hfin : { i : M | (Function.support (ρ i)).Nonempty }.Finite :=
    finite_nonempty_of_locallyFinite (fun x =>
      let ⟨U, hU, hf⟩ := ρ.locallyFinite x
      ⟨U, hU, hf⟩)
  refine ⟨ρ, hfin.toFinset, hsub, fun x => ?_⟩
  rw [← ρ.sum_eq_one (mem_univ x)]
  exact (finsum_eq_sum_of_support_subset _ fun i hi => hfin.mem_toFinset.mpr ⟨x, hi⟩).symm

/-- The canonical intrinsic volume measure `dV_g` on a compact Hausdorff manifold `M`. -/
def metricVolumeMeasure [CompactSpace M] [T2Space M] (g : PseudoRiemannianMetric I M) :
    Measure M :=
  let h := exists_finite_chart_partition (I := I) (M := M)
  metricVolumeMeasureFrom g (fun x => chartAt H x) h.choose h.choose_spec.choose

/-- `metricVolumeMeasure g` agrees with any finite maximal-atlas partition-of-unity assembly. -/
theorem metricVolumeMeasure_eq_of_partition [CompactSpace M] [T2Space M]
    (hadm : AdmissibleModel I M) (g : PseudoRiemannianMetric I M)
    {ι : Type*} {e : ι → OpenPartialHomeomorph M H}
    {ρ : SmoothPartitionOfUnity ι I M univ} {s : Finset ι}
    (he : ∀ i ∈ s, e i ∈ IsManifold.maximalAtlas I ∞ M)
    (hsub : ∀ i, tsupport (ρ i) ⊆ (e i).source)
    (hfin : ∀ x : M, ∑ i ∈ s, ρ i x = 1) :
    metricVolumeMeasure g = metricVolumeMeasureFrom g e ρ s := by
  let h := exists_finite_chart_partition (I := I) (M := M)
  exact metricVolumeMeasureFrom_eq hadm g
    (fun x _ => IsManifold.chart_mem_maximalAtlas x)
    h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2
    he hsub hfin

/-- Integration of a continuous function against `metricVolumeMeasure g` expands over any finite
maximal-atlas partition of unity. -/
theorem metricVolumeMeasure_integral_eq_sum_chartIntegral [CompactSpace M] [T2Space M]
    (hadm : AdmissibleModel I M) (g : PseudoRiemannianMetric I M)
    {ι : Type*} {e : ι → OpenPartialHomeomorph M H}
    {ρ : SmoothPartitionOfUnity ι I M univ} {s : Finset ι}
    (he : ∀ i ∈ s, e i ∈ IsManifold.maximalAtlas I ∞ M)
    (hsub : ∀ i, tsupport (ρ i) ⊆ (e i).source)
    (hfin : ∀ x : M, ∑ i ∈ s, ρ i x = 1)
    {f : M → ℝ} (hf_cont : Continuous f) :
    ∫ x, f x ∂(metricVolumeMeasure g) =
      ∑ i ∈ s, ∫ y in ((e i).extend I).target,
        chartVolumeDensity g (e i) y * (ρ i (((e i).extend I).symm y) *
          f (((e i).extend I).symm y)) ∂volume := by
  rw [metricVolumeMeasure_eq_of_partition hadm g he hsub hfin]
  unfold metricVolumeMeasureFrom
  have hint_term : ∀ i ∈ s,
      Integrable f ((chartMeasure g (e i)).withDensity (fun x => ENNReal.ofReal (ρ i x))) := by
    intro i hi
    have hρ_m : Measurable (fun x => ENNReal.ofReal (ρ i x)) :=
      (ENNReal.continuous_ofReal.comp (ρ i).contMDiff.continuous).measurable
    rw [integrable_withDensity_iff_integrable_smul₀' hρ_m.aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hcomp : HasCompactSupport (fun x => ρ i x * f x) :=
      (HasCompactSupport.of_compactSpace (ρ i)).mul_right
    have hsup : tsupport (fun x => ρ i x * f x) ⊆ (e i).source :=
      (tsupport_mul_subset_left (f := fun x => ρ i x) (g := f)).trans (hsub i)
    exact (chartMeasure_integrable_of_hasCompactSupport g (he i hi)
      ((ρ i).contMDiff.continuous.mul hf_cont) hcomp hsup).congr
      (Filter.Eventually.of_forall fun x => by
        simp [smul_eq_mul, ENNReal.toReal_ofReal (ρ.nonneg i x)])
  rw [Measure.sum_fintype, integral_finsetSum_measure (fun i _ => hint_term i.1 i.2),
    ← Finset.sum_attach s]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hρ_m : Measurable (fun x => ENNReal.ofReal (ρ i.1 x)) :=
    (ENNReal.continuous_ofReal.comp (ρ i.1).contMDiff.continuous).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hρ_m
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hfn : (fun x => (ENNReal.ofReal (ρ i.1 x)).toReal • f x) = fun x => ρ i.1 x * f x := by
    funext x; simp [smul_eq_mul, ENNReal.toReal_ofReal (ρ.nonneg i.1 x)]
  rw [hfn]
  exact chartMeasure_integral_eq_chartIntegral g (he i.1 i.2) ((ρ i.1).contMDiff.continuous.mul hf_cont)

/-- `metricVolumeMeasure g` is a finite measure on every compact Hausdorff manifold. -/
theorem isFiniteMeasure_metricVolumeMeasure [CompactSpace M] [T2Space M]
    (g : PseudoRiemannianMetric I M) :
    IsFiniteMeasure (metricVolumeMeasure g) := by
  refine ⟨?_⟩
  let h := exists_finite_chart_partition (I := I) (M := M)
  let ρ := h.choose
  let s := h.choose_spec.choose
  have hsub := h.choose_spec.choose_spec.1
  change metricVolumeMeasureFrom g (fun x => chartAt H x) ρ s univ < (⊤ : ℝ≥0∞)
  unfold metricVolumeMeasureFrom
  rw [Measure.sum_apply_of_countable _ univ, tsum_fintype]
  refine ENNReal.sum_lt_top.mpr fun i _ => ?_
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have he : chartAt H i.1 ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas i.1
  have hmeas : Measurable (fun x => ENNReal.ofReal (ρ i.1 x)) :=
    (ENNReal.continuous_ofReal.comp (ρ i.1).contMDiff.continuous).measurable
  rw [chartMeasure_lintegral g he hmeas]
  have hcomp : IsCompact (tsupport (ρ i.1)) := (isClosed_tsupport _).isCompact
  have hK_comp : IsCompact (((chartAt H i.1).extend I) '' tsupport (ρ i.1)) :=
    hcomp.image_of_continuousOn
      (((chartAt H i.1).contMDiffOn_extend (I := I) he).continuousOn.mono (hsub i.1))
  have hK_sub : ((chartAt H i.1).extend I) '' tsupport (ρ i.1) ⊆
      ((chartAt H i.1).extend I).target := by
    rintro _ ⟨p, hp, rfl⟩
    exact ((chartAt H i.1).extend I).map_source
      (((chartAt H i.1).extend_source (I := I)).symm ▸ hsub i.1 hp)
  have hρ_int := chartMeasure_integrable_of_hasCompactSupport g he
    (ρ i.1).contMDiff.continuous (HasCompactSupport.of_compactSpace _) (hsub i.1)
  have hlt := hρ_int.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (ρ.nonneg i.1)),
    chartMeasure_lintegral g he hmeas] at hlt
  exact hlt

/-- For a continuous function supported inside a single maximal-atlas chart `e`, its integral
against `metricVolumeMeasure g` equals the weighted coordinate integral. -/
theorem metricVolumeMeasure_integral_eq_chartIntegral [CompactSpace M] [T2Space M]
    (hadm : AdmissibleModel I M) (g : PseudoRiemannianMetric I M)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I ∞ M)
    {f : M → ℝ} (hf_cont : Continuous f) (hsupp : tsupport f ⊆ e.source) :
    ∫ x, f x ∂(metricVolumeMeasure g) =
      ∫ y in (e.extend I).target,
        chartVolumeDensity g e y * f ((e.extend I).symm y) ∂volume := by
  let h := exists_finite_chart_partition (I := I) (M := M)
  let ρ := h.choose
  let s := h.choose_spec.choose
  have hsub := h.choose_spec.choose_spec.1
  have hfin := h.choose_spec.choose_spec.2
  rw [metricVolumeMeasure_integral_eq_sum_chartIntegral hadm g
    (fun x _ => IsManifold.chart_mem_maximalAtlas x) hsub hfin hf_cont]
  have hshift : ∀ i ∈ s,
      ∫ y in ((chartAt H i).extend I).target,
        chartVolumeDensity g (chartAt H i) y *
          (ρ i (((chartAt H i).extend I).symm y) * f (((chartAt H i).extend I).symm y)) ∂volume =
      ∫ y in (e.extend I).target,
        chartVolumeDensity g e y *
          (ρ i ((e.extend I).symm y) * f ((e.extend I).symm y)) ∂volume := fun i _ =>
    chartIntegral_eq_of_support_subset hadm g (IsManifold.chart_mem_maximalAtlas i) he
      (f := fun p => ρ i p * f p) fun p hp =>
        ⟨hsub i (subset_tsupport _ (left_ne_zero_of_mul hp)),
          hsupp (subset_tsupport _ (right_ne_zero_of_mul hp))⟩
  have hsum_eq : ∑ i ∈ s, ∫ y in ((chartAt H i).extend I).target,
        chartVolumeDensity g (chartAt H i) y *
          (ρ i (((chartAt H i).extend I).symm y) * f (((chartAt H i).extend I).symm y)) ∂volume =
      ∑ i ∈ s, ∫ y in (e.extend I).target,
        chartVolumeDensity g e y *
          (ρ i ((e.extend I).symm y) * f ((e.extend I).symm y)) ∂volume :=
    Finset.sum_congr rfl hshift
  rw [hsum_eq]
  have hint_e : ∀ i ∈ s,
      IntegrableOn (fun y => chartVolumeDensity g e y *
        (ρ i ((e.extend I).symm y) * f ((e.extend I).symm y))) (e.extend I).target volume := by
    intro i _
    have hK_comp : IsCompact ((e.extend I) '' tsupport f) :=
      (isClosed_tsupport f).isCompact.image_of_continuousOn
        ((e.contMDiffOn_extend (I := I) he).continuousOn.mono hsupp)
    have hK_sub : (e.extend I) '' tsupport f ⊆ (e.extend I).target := by
      rintro _ ⟨p, hp, rfl⟩
      exact (e.extend I).map_source ((e.extend_source (I := I)).symm ▸ hsupp hp)
    have hcont : ContinuousOn (fun y => chartVolumeDensity g e y *
        (ρ i ((e.extend I).symm y) * f ((e.extend I).symm y))) (e.extend I).target :=
      (chartVolumeDensity_contDiffOn g he).continuousOn.mul
        (((ρ i).contMDiff.continuous.mul hf_cont).comp_continuousOn (continuousOn_extend_symm e))
    refine integrableOn_of_compact_subset (measurableSet_extend_target e) hK_comp hK_sub
      ((hcont.mono hK_sub).integrableOn_compact hK_comp) fun y hyt hnot => ?_
    have hnt : (e.extend I).symm y ∉ tsupport f := fun hts =>
      hnot ⟨(e.extend I).symm y, hts, (e.extend I).right_inv hyt⟩
    rw [image_eq_zero_of_notMem_tsupport hnt, mul_zero, mul_zero]
  rw [← integral_finsetSum s hint_e]
  refine setIntegral_congr_fun (measurableSet_extend_target e) fun y _ => ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hfin _, mul_one]

/-- On a compact Hausdorff nonempty manifold, `metricVolumeMeasure g` assigns strictly positive
total volume. -/
theorem metricVolumeMeasure_univ_pos [CompactSpace M] [T2Space M] [Nonempty M]
    (hadm : AdmissibleModel I M) (g : PseudoRiemannianMetric I M) :
    0 < (metricVolumeMeasure g univ).toReal := by
  classical
  have : IsFiniteMeasure (metricVolumeMeasure g) := isFiniteMeasure_metricVolumeMeasure g
  obtain ⟨p⟩ := ‹Nonempty M›
  obtain ⟨q, hq_int, _⟩ := hadm.dense_interior.exists_mem_open isOpen_univ ⟨p, mem_univ p⟩
  let e := chartAt H q
  have he : e ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas q
  have hq_src : q ∈ e.source := mem_chart_source H q
  have hq_tgt : e.extend I q ∈ (e.extend I).target ∩ interior (range I) :=
    (mem_interior_extend_target_iff e).mp (ModelWithCorners.isInteriorPoint_iff.mp hq_int)
  have hopen : IsOpen ((e.extend I).target ∩ interior (range I)) := by
    have : (e.extend I).target ∩ interior (range I) =
        (I.symm ⁻¹' e.target) ∩ interior (range I) := by
      ext y
      simp only [mem_inter_iff, mem_extend_target_iff, mem_preimage]
      exact ⟨fun ⟨⟨_, h1⟩, hi⟩ => ⟨h1, hi⟩, fun ⟨h1, hi⟩ => ⟨⟨interior_subset hi, h1⟩, hi⟩⟩
    rw [this]
    exact (e.open_target.preimage I.continuous_invFun).inter isOpen_interior
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen _ hq_tgt
  let K : Set Euc := Metric.closedBall (e.extend I q) (r / 2)
  have hK_sub : K ⊆ (e.extend I).target ∩ interior (range I) :=
    (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hr_sub
  let b' : ContDiffBump (e.extend I q) := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let φ' : M → ℝ := fun x => if x ∈ e.source then b' (e.extend I x) else 0
  have hφ'_sub : tsupport φ' ⊆ e.source := by
    have hKm_sub : (e.extend I).symm '' K ⊆ e.source := by
      rintro _ ⟨y, hy, rfl⟩
      exact (e.extend_source (I := I)) ▸ (e.extend I).map_target (hK_sub hy).1
    have hKm_closed : IsClosed ((e.extend I).symm '' K) :=
      ((isCompact_closedBall _ _).image_of_continuousOn
        ((continuousOn_extend_symm e).mono (hK_sub.trans inter_subset_left))).isClosed
    refine (closure_minimal (fun x hx => ?_) hKm_closed).trans hKm_sub
    by_cases hxs : x ∈ e.source
    · have hbne : b' (e.extend I x) ≠ 0 := by simpa [φ', hxs] using hx
      have hmem : e.extend I x ∈ Metric.ball (e.extend I q) (r / 2) :=
        b'.support_eq ▸ Function.mem_support.mpr hbne
      exact ⟨e.extend I x, Metric.ball_subset_closedBall hmem,
        (e.extend I).left_inv ((e.extend_source (I := I)).symm ▸ hxs)⟩
    · exfalso; exact hx (ite_eq_right hxs)
  have hφ'_cont : Continuous φ' := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxs : x ∈ e.source
    · refine ((b'.continuous.comp_continuousOn
        (e.contMDiffOn_extend (I := I) he).continuousOn).continuousAt
        (e.open_source.mem_nhds hxs)).congr ?_
      filter_upwards [e.open_source.mem_nhds hxs] with z hz
      exact (ite_eq_left hz).symm
    · have hnot_ts : x ∉ tsupport φ' := fun hts => hxs (hφ'_sub hts)
      exact continuousAt_const.congr (by
        filter_upwards [isClosed_tsupport φ' |>.isOpen_compl.mem_nhds hnot_ts] with z hz
        exact (image_eq_zero_of_notMem_tsupport hz).symm)
  have hφ'_nonneg : ∀ x, 0 ≤ φ' x := fun x => by
    by_cases hxs : x ∈ e.source
    · change 0 ≤ if x ∈ e.source then b' (e.extend I x) else 0; rw [ite_eq_left hxs]; exact b'.nonneg
    · change 0 ≤ if x ∈ e.source then b' (e.extend I x) else 0; rw [ite_eq_right hxs]
  have hφ'_le : ∀ x, φ' x ≤ 1 := fun x => by
    by_cases hxs : x ∈ e.source
    · change (if x ∈ e.source then b' (e.extend I x) else 0) ≤ 1; rw [ite_eq_left hxs]; exact b'.le_one
    · change (if x ∈ e.source then b' (e.extend I x) else 0) ≤ 1; rw [ite_eq_right hxs]; norm_num
  have hpos : 0 < ∫ x, φ' x ∂(metricVolumeMeasure g) := by
    rw [metricVolumeMeasure_integral_eq_chartIntegral hadm g he hφ'_cont hφ'_sub]
    have hint : IntegrableOn (fun y => chartVolumeDensity g e y * φ' ((e.extend I).symm y))
        (e.extend I).target volume := by
      have hK_int : IntegrableOn (fun y => chartVolumeDensity g e y * φ' ((e.extend I).symm y))
          K volume :=
        ((chartVolumeDensity_contDiffOn g he).continuousOn.mul
          (hφ'_cont.comp_continuousOn (continuousOn_extend_symm e)) |>.mono
            (hK_sub.trans inter_subset_left)).integrableOn_compact (isCompact_closedBall _ _)
      refine integrableOn_of_compact_subset (measurableSet_extend_target e)
        (isCompact_closedBall _ _) (hK_sub.trans inter_subset_left) hK_int fun y hyt hnot => ?_
      have hsymm_s : (e.extend I).symm y ∈ e.source :=
        (e.extend_source (I := I)) ▸ (e.extend I).map_target hyt
      have hrt := (e.extend I).right_inv hyt
      have hb0 : b' y = 0 := b'.zero_of_le_dist (le_of_lt (not_le.mp fun hd =>
        hnot (Metric.mem_closedBall.mpr hd)))
      change chartVolumeDensity g e y *
        (if (e.extend I).symm y ∈ e.source then b' (e.extend I ((e.extend I).symm y)) else 0) = 0
      rw [ite_eq_left hsymm_s, hrt, hb0, mul_zero]
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun y => mul_nonneg (chartVolumeDensity_nonneg g e y) (hφ'_nonneg _))
      hint]
    refine lt_of_lt_of_le (Metric.measure_ball_pos volume (e.extend I q) (by linarith : 0 < r / 4)) ?_
    refine measure_mono fun y hy => ⟨?_, ?_⟩
    · have hy_half : y ∈ Metric.ball (e.extend I q) (r / 2) :=
        Metric.ball_subset_ball (by linarith : r / 4 ≤ r / 2) hy
      have hyt : y ∈ (e.extend I).target := (hK_sub (Metric.ball_subset_closedBall hy_half)).1
      have hsymm_s : (e.extend I).symm y ∈ e.source :=
        (e.extend_source (I := I)) ▸ (e.extend I).map_target hyt
      have hrt := (e.extend I).right_inv hyt
      have hρp : 0 < chartVolumeDensity g e y := chartVolumeDensity_pos g he hyt
      have hbp : 0 < b' y := b'.pos_of_mem_ball hy_half
      simp only [Function.mem_support, φ', hsymm_s, ite_true, hrt]
      exact (mul_pos hρp hbp).ne'
    · exact (hK_sub (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith : r / 4 ≤ r / 2) hy))).1
  have hle : ∫ x, φ' x ∂(metricVolumeMeasure g) ≤ (metricVolumeMeasure g univ).toReal := by
    calc ∫ x, φ' x ∂(metricVolumeMeasure g)
        ≤ ∫ _, (1 : ℝ) ∂(metricVolumeMeasure g) :=
          integral_mono (hφ'_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const 1) hφ'_le
      _ = (metricVolumeMeasure g univ).toReal := by simp [Measure.real]
  exact lt_of_lt_of_le hpos hle

omit [MeasurableSpace M] [BorelSpace M] in
/-- Chart-independence of `chartDivergence g e X p` across overlapping maximal-atlas charts,
proved via interior smooth bump functions and the Euclidean divergence theorem. -/
theorem chartDivergence_eq_of_mem_inter (hadm : AdmissibleModel I M)
    [T2Space M] (g : PseudoRiemannianMetric I M)
    {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I ∞ M)
    {X : PseudoRiemannianMetric.TangentField I M}
    (hX : ContMDiff I I.tangent 1 (T% X))
    {p : M} (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source) :
    chartDivergence g e₁ X p = chartDivergence g e₂ X p := by
  by_cases hn : n = 0
  · subst hn; simp [chartDivergence]
  have hint_eq : ∀ q : M, q ∈ e₁.source → q ∈ e₂.source → I.IsInteriorPoint q →
      chartDivergence g e₁ X q = chartDivergence g e₂ X q := by
    intro q hq₁ hq₂ hq_int
    by_contra hne
    have hpos_case : ∀ (ea eb : OpenPartialHomeomorph M H),
        ea ∈ IsManifold.maximalAtlas I ∞ M → eb ∈ IsManifold.maximalAtlas I ∞ M →
        q ∈ ea.source → q ∈ eb.source →
        0 < chartDivergence g ea X q - chartDivergence g eb X q → False := by
      intro ea eb hea heb hqa hqb hδpos
      have hδ_cont : ContinuousOn (fun x => chartDivergence g ea X x - chartDivergence g eb X x)
          (ea.source ∩ eb.source) :=
        ((chartDivergence_continuousOn g hea hX).mono inter_subset_left).sub
          ((chartDivergence_continuousOn g heb hX).mono inter_subset_right)
      classical
      let W : Set M := (ea.source ∩ eb.source) ∩
        (fun x => chartDivergence g ea X x - chartDivergence g eb X x) ⁻¹' Ioi 0 ∩ I.interior M
      have hW_o : IsOpen W :=
        (hδ_cont.isOpen_inter_preimage (ea.open_source.inter eb.open_source) isOpen_Ioi).inter
          (I.isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0))
      -- Image of W under ea.extend I is open in Euc
      have hW_img_open : IsOpen ((ea.extend I) '' W) := by
        have heq : (ea.extend I) '' W =
            (I.symm ⁻¹' ea.target ∩ (fun z : Euc => ea.symm (I.symm z)) ⁻¹' W) ∩
              interior (range I) := by
          ext y; constructor
          · rintro ⟨x, hx, rfl⟩
            have hxs : x ∈ ea.source := hx.1.1.1
            have hyt := (ea.extend I).map_source ((ea.extend_source (I := I)).symm ▸ hxs)
            have hleft := (ea.extend I).left_inv ((ea.extend_source (I := I)).symm ▸ hxs)
            have hmem := (mem_extend_target_iff (I := I) ea).mp hyt
            refine ⟨⟨hmem.2, ?_⟩, ?_⟩
            · change (ea.extend I).symm (ea.extend I x) ∈ W
              rwa [hleft]
            · have hxi_r : (chartAt H x).extend I x ∈ interior (range I) :=
                ((mem_interior_extend_target_iff (chartAt H x)).mp
                  (ModelWithCorners.isInteriorPoint_iff.mp hx.2)).2
              have hcl := ((chartAt H x).extend I).left_inv
                (((chartAt H x).extend_source (I := I)).symm ▸ mem_chart_source H x)
              have hxs_ext : x ∈ (ea.extend I).source := (ea.extend_source (I := I)).symm ▸ hxs
              have hmem_ov : (chartAt H x).extend I x ∈ chartOverlap I (chartAt H x) ea := by
                refine ⟨((chartAt H x).extend I).map_source
                    (((chartAt H x).extend_source (I := I)).symm ▸ mem_chart_source H x), ?_⟩
                change ((chartAt H x).extend I).symm ((chartAt H x).extend I x) ∈ (ea.extend I).source
                rwa [hcl]
              have hi := (hadm.transition_interior_iff (IsManifold.chart_mem_maximalAtlas x) hea
                ((chartAt H x).extend I x) hmem_ov).mpr hxi_r
              simpa [chartTransition, Function.comp_apply, hcl] using hi
          · rintro ⟨⟨h1, h2⟩, hi⟩
            have hyt : y ∈ (ea.extend I).target := (mem_extend_target_iff (I := I) ea).mpr ⟨interior_subset hi, h1⟩
            exact ⟨(ea.extend I).symm y, h2, (ea.extend I).right_inv hyt⟩
        rw [heq]
        have hcont : ContinuousOn (fun z : Euc => ea.symm (I.symm z)) (I.symm ⁻¹' ea.target) :=
          ea.continuousOn_symm.comp I.continuous_invFun.continuousOn (fun _ hz => hz)
        exact (hcont.isOpen_inter_preimage (ea.open_target.preimage I.continuous_invFun) hW_o).inter
          isOpen_interior
      have hq_W : q ∈ W := ⟨⟨⟨hqa, hqb⟩, hδpos⟩, hq_int⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hW_img_open (ea.extend I q) ⟨q, hq_W, rfl⟩
      let b : ContDiffBump (ea.extend I q) := ⟨r / 4, r / 2, by linarith, by linarith⟩
      let K : Set Euc := Metric.closedBall (ea.extend I q) (r / 2)
      have hK_sub : K ⊆ (ea.extend I) '' W :=
        (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hr_sub
      let K_M : Set M := (ea.extend I).symm '' K
      have hK_W : K_M ⊆ W := by
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨x, hxW, hxy⟩ := hK_sub hy
        have hleft := (ea.extend I).left_inv ((ea.extend_source (I := I)).symm ▸ hxW.1.1.1)
        exact (hxy ▸ hleft) ▸ hxW
      have hK_comp : IsCompact K_M :=
        (isCompact_closedBall _ _).image_of_continuousOn
          ((continuousOn_extend_symm ea).mono (by
            intro y hy; obtain ⟨x, hxW, rfl⟩ := hK_sub hy
            exact (ea.extend I).map_source ((ea.extend_source (I := I)).symm ▸ hxW.1.1.1)))
      let φ : M → ℝ := fun x => if x ∈ ea.source then b (ea.extend I x) else 0
      have hφ_tsupp : tsupport φ ⊆ K_M := by
        refine closure_minimal (fun x hx => ?_) hK_comp.isClosed
        by_cases hxs : x ∈ ea.source
        · have hbne : b (ea.extend I x) ≠ 0 := by simpa [φ, hxs] using hx
          have hmem : ea.extend I x ∈ Metric.ball (ea.extend I q) (r / 2) :=
            b.support_eq ▸ Function.mem_support.mpr hbne
          exact ⟨ea.extend I x, Metric.ball_subset_closedBall hmem,
            (ea.extend I).left_inv ((ea.extend_source (I := I)).symm ▸ hxs)⟩
        · exfalso; exact hx (ite_eq_right hxs)
      have hφ_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ := fun x => by
        by_cases hxs : x ∈ ea.source
        · have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (b ∘ ea.extend I) x :=
            (b.contDiff.contMDiff.contMDiffAt).comp x
              ((ea.contMDiffOn_extend (I := I) hea).contMDiffAt (ea.open_source.mem_nhds hxs))
          exact h1.congr_of_eventuallyEq (by
            filter_upwards [ea.open_source.mem_nhds hxs] with z hz; exact ite_eq_left hz)
        · have hnt : x ∉ tsupport φ := fun hts => hxs (hK_W (hφ_tsupp hts)).1.1.1
          exact contMDiffAt_const.congr_of_eventuallyEq (by
            filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnt] with z hz
            exact image_eq_zero_of_notMem_tsupport hz)
      have hdiv_zero : ∀ (ec : OpenPartialHomeomorph M H)
          (hec : ec ∈ IsManifold.maximalAtlas I ∞ M) (hKM_ec : K_M ⊆ ec.source),
          ∫ y in (ec.extend I).target,
            chartVolumeDensity g ec y * chartDivergence g ec (fun x => φ x • X x)
              ((ec.extend I).symm y) ∂volume = 0 := by
        intro ec hec hKM_ec
        let F : Euc → Euc := fun y =>
          if y ∈ (ec.extend I).target then
            chartVolumeDensity g ec y • chartVecCoord ec (fun x => φ x • X x) y
          else 0
        have hF_tsupp : tsupport F ⊆ (ec.extend I) '' K_M := by
          have himg_c : IsCompact ((ec.extend I) '' K_M) :=
            hK_comp.image_of_continuousOn
              ((ec.contMDiffOn_extend (I := I) hec).continuousOn.mono hKM_ec)
          refine closure_minimal (fun y hy => ?_) himg_c.isClosed
          by_cases hyt : y ∈ (ec.extend I).target
          · have hφne : φ ((ec.extend I).symm y) ≠ 0 := by
              intro h0
              apply hy
              have hcv : chartVecCoord ec (fun x => φ x • X x) y = 0 := by
                unfold chartVecCoord
                exact (congrArg (mfderiv I 𝓘(ℝ, Euc) (ec.extend I) ((ec.extend I).symm y))
                  (by dsimp only; rw [h0, zero_smul])).trans (map_zero _)
              change (if y ∈ (ec.extend I).target then _ else 0) = 0
              rw [ite_eq_left hyt, hcv, smul_zero]
            exact ⟨(ec.extend I).symm y, hφ_tsupp (subset_tsupport _ hφne),
              (ec.extend I).right_inv hyt⟩
          · exfalso; exact hy (ite_eq_right hyt)
        have hF_open_sub : (ec.extend I) '' K_M ⊆ (ec.extend I).target ∩ interior (range I) := by
          rintro _ ⟨x, hx, rfl⟩
          have hxs := hKM_ec hx
          have hyt := (ec.extend I).map_source ((ec.extend_source (I := I)).symm ▸ hxs)
          refine ⟨hyt, ?_⟩
          have hxi_r : (chartAt H x).extend I x ∈ interior (range I) :=
            ((mem_interior_extend_target_iff (chartAt H x)).mp
              (ModelWithCorners.isInteriorPoint_iff.mp (hK_W hx).2)).2
          have hcl := ((chartAt H x).extend I).left_inv
            (((chartAt H x).extend_source (I := I)).symm ▸ mem_chart_source H x)
          have hxs_ext : x ∈ (ec.extend I).source := (ec.extend_source (I := I)).symm ▸ hxs
          have hmem_ov : (chartAt H x).extend I x ∈ chartOverlap I (chartAt H x) ec := by
            refine ⟨((chartAt H x).extend I).map_source
                (((chartAt H x).extend_source (I := I)).symm ▸ mem_chart_source H x), ?_⟩
            change ((chartAt H x).extend I).symm ((chartAt H x).extend I x) ∈ (ec.extend I).source
            rwa [hcl]
          have hi := (hadm.transition_interior_iff (IsManifold.chart_mem_maximalAtlas x) hec
            ((chartAt H x).extend I x) hmem_ov).mpr hxi_r
          simpa [chartTransition, Function.comp_apply, hcl] using hi
        have hO_open : IsOpen ((ec.extend I).target ∩ interior (range I)) := by
          have : (ec.extend I).target ∩ interior (range I) =
              (I.symm ⁻¹' ec.target) ∩ interior (range I) := by
            ext y
            simp only [mem_inter_iff, mem_extend_target_iff, mem_preimage]
            exact ⟨fun ⟨⟨_, h1⟩, hi⟩ => ⟨h1, hi⟩, fun ⟨h1, hi⟩ => ⟨⟨interior_subset hi, h1⟩, hi⟩⟩
          rw [this]
          exact (ec.open_target.preimage I.continuous_invFun).inter isOpen_interior
        have hφX_c1 : ContMDiff I I.tangent 1 (T% fun x => φ x • X x) := fun x =>
          ((hφ_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) x).smul_section (hX x)
        have hF_c1 : ContDiff ℝ 1 F := by
          rw [contDiff_iff_contDiffAt]
          intro y
          by_cases hyt : y ∈ (ec.extend I).target ∩ interior (range I)
          · have hcd : ContDiffWithinAt ℝ 1
                (fun z => chartVolumeDensity g ec z • chartVecCoord ec (fun x => φ x • X x) z)
                (ec.extend I).target y :=
              ((chartVolumeDensity_contDiffOn g hec).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)) y hyt.1).smul
                (chartVecCoord_contDiffOn hec hφX_c1 y hyt.1)
            have hca := hcd.contDiffAt (Filter.mem_of_superset (hO_open.mem_nhds hyt) inter_subset_left)
            exact hca.congr_of_eventuallyEq (by
              filter_upwards [hO_open.mem_nhds hyt] with z hz; exact ite_eq_left hz.1)
          · have hnt : y ∉ tsupport F := fun hts => hyt (hF_open_sub (hF_tsupp hts))
            exact contDiffAt_const.congr_of_eventuallyEq (by
              filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hnt] with z hz
              exact image_eq_zero_of_notMem_tsupport hz)
        have hF_comp : HasCompactSupport F :=
          HasCompactSupport.of_support_subset_isCompact
            (hK_comp.image_of_continuousOn
              ((ec.contMDiffOn_extend (I := I) hec).continuousOn.mono hKM_ec))
            (subset_closure.trans hF_tsupp)
        have hvan := integral_divergence_eq_zero_of_hasCompactSupport F hF_c1 hF_comp
        rw [← hvan]
        have hzero_out : ∀ y ∉ (ec.extend I).target,
            ∑ i : Fin n, fderiv ℝ (fun z => F z i) y (EuclideanSpace.single i 1) = 0 := by
          intro y hyt
          have hnt : y ∉ tsupport F := fun hts => hyt (hF_open_sub (hF_tsupp hts)).1
          have hfev : F =ᶠ[𝓝 y] 0 := by
            filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hnt] with z hz
            exact image_eq_zero_of_notMem_tsupport hz
          refine Finset.sum_eq_zero fun i _ => ?_
          have hfi : (fun z => F z i) =ᶠ[𝓝 y] 0 := hfev.mono fun z hz => by simp [hz]
          rw [(hasFDerivAt_const (0 : ℝ) y |>.congr_of_eventuallyEq hfi).fderiv]
          simp
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
        refine setIntegral_congr_fun (measurableSet_extend_target ec) fun y hy => ?_
        by_cases hy_int : y ∈ interior (range I)
        · have hxs : (ec.extend I).symm y ∈ ec.source :=
            (ec.extend_source (I := I)) ▸ (ec.extend I).map_target hy
          have hrt := (ec.extend I).right_inv hy
          have hρp := chartVolumeDensity_pos g hec hy
          have hnh : range I ∈ 𝓝 y := Filter.mem_of_superset (isOpen_interior.mem_nhds hy_int) interior_subset
          have heq_f : ∀ i : Fin n,
              fderivWithin ℝ (fun z => chartVolumeDensity g ec z *
                chartVecCoord ec (fun x => φ x • X x) z i) (range I) y =
              fderiv ℝ (fun z => F z i) y := fun i => by
            rw [fderivWithin_of_mem_nhds hnh]
            exact Filter.EventuallyEq.fderiv_eq (by
              filter_upwards [hO_open.mem_nhds ⟨hy, hy_int⟩] with z hz
              change chartVolumeDensity g ec z * chartVecCoord ec (fun x => φ x • X x) z i =
                (if z ∈ (ec.extend I).target then
                  chartVolumeDensity g ec z • chartVecCoord ec (fun x => φ x • X x) z else 0).ofLp i
              rw [ite_eq_left hz.1]; rfl)
          unfold chartDivergence
          rw [hrt]
          simp_rw [heq_f]
          field_simp [hρp.ne']
        · -- y ∉ interior (range I) implies y ∉ tsupport F
          have hnt : y ∉ tsupport F := fun hts => hy_int (hF_open_sub (hF_tsupp hts)).2
          have hnt_φ : φ ((ec.extend I).symm y) = 0 := by
            by_contra hφne
            exact hy_int (hF_open_sub ⟨(ec.extend I).symm y, hφ_tsupp (subset_tsupport _ hφne),
              (ec.extend I).right_inv hy⟩).2
          have hfev : F =ᶠ[𝓝 y] 0 := by
            filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hnt] with z hz
            exact image_eq_zero_of_notMem_tsupport hz
          have hrhs : ∑ i : Fin n, fderiv ℝ (fun z => F z i) y (EuclideanSpace.single i 1) = 0 :=
            Finset.sum_eq_zero fun i _ => by
              have hfi : (fun z => F z i) =ᶠ[𝓝 y] 0 := hfev.mono fun z hz => by simp [hz]
              rw [(hasFDerivAt_const (0 : ℝ) y |>.congr_of_eventuallyEq hfi).fderiv]; simp
          have hφ_ev : φ =ᶠ[𝓝 ((ec.extend I).symm y)] 0 := by
            have hntm : (ec.extend I).symm y ∉ tsupport φ := fun hts =>
              hy_int (hF_open_sub ⟨(ec.extend I).symm y, hφ_tsupp hts, (ec.extend I).right_inv hy⟩).2
            filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hntm] with z hz
            exact image_eq_zero_of_notMem_tsupport hz
          have hdiv0 : chartDivergence g ec (fun x => φ x • X x) ((ec.extend I).symm y) = 0 := by
            rw [chartDivergence_smul g hec (hφ_smooth.of_le (by simp)) hX
              ((ec.extend_source (I := I)) ▸ (ec.extend I).map_target hy), hnt_φ, zero_mul, zero_add]
            have hcomp_ev : φ ∘ (ec.extend I).symm =ᶠ[𝓝[range I] y] 0 := by
              have hcont := (continuousOn_extend_symm ec).continuousWithinAt hy
              have htend : Tendsto (ec.extend I).symm (𝓝[range I] y) (𝓝 ((ec.extend I).symm y)) :=
                hcont.tendsto.mono_left (nhdsWithin_eq_iff_eventuallyEqSet.mpr
                  (extend_target_eventuallyEq_range (I := I) ec hy)).symm.le
              filter_upwards [htend.eventually hφ_ev] with z hz; exact hz
            have hrt := (ec.extend I).right_inv hy
            rw [hrt, (hasFDerivWithinAt_const (0 : ℝ) y (range I) |>.congr_of_eventuallyEq
              hcomp_ev hnt_φ).fderivWithin (I.uniqueDiffOn y (ec.extend_target_subset_range hy))]
            simp only [zero_apply]
          rw [hrhs, hdiv0, mul_zero]
      have hmf_cont : Continuous (fun x => directionalDeriv φ (X x)) := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hxs : x ∈ ea.source
        · have hce : ∀ z ∈ ea.source, directionalDeriv φ (X z) =
              fderiv ℝ b (ea.extend I z) (chartVecCoord ea X (ea.extend I z)) := by
            intro z hzs
            unfold directionalDeriv
            have h1 : φ =ᶠ[𝓝 z] b ∘ ea.extend I := by
              filter_upwards [ea.open_source.mem_nhds hzs] with w hw; exact ite_eq_left hw
            rw [h1.mfderiv_eq]
            have hde : MDifferentiableAt I 𝓘(ℝ, Euc) (ea.extend I) z :=
              ((ea.contMDiffOn_extend (I := I) hea).contMDiffAt (ea.open_source.mem_nhds hzs)).mdifferentiableAt
                (by simp : (∞ : ℕ∞ω) ≠ 0)
            have hdb : DifferentiableAt ℝ b (ea.extend I z) :=
              b.contDiff.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0) _
            have hch := mfderiv_comp z hdb.mdifferentiableAt hde
            rw [hch, mfderiv_eq_fderiv]
            have hleft : (ea.extend I).symm (ea.extend I z) = z :=
              (ea.extend I).left_inv ((ea.extend_source (I := I)).symm ▸ hzs)
            change fderiv ℝ b (ea.extend I z) (mfderiv I 𝓘(ℝ, Euc) (ea.extend I) z (X z)) =
              fderiv ℝ b (ea.extend I z)
                (mfderiv I 𝓘(ℝ, Euc) (ea.extend I) ((ea.extend I).symm (ea.extend I z))
                  (X ((ea.extend I).symm (ea.extend I z))))
            rw [hleft]
          have hcont_rhs : ContinuousOn (fun z => fderiv ℝ b (ea.extend I z)
              (chartVecCoord ea X (ea.extend I z))) ea.source := by
            have hfb : Continuous (fderiv ℝ b) :=
              b.contDiff.continuous_fderiv (by simp : (∞ : ℕ∞ω) ≠ 0)
            have he_c : ContinuousOn (ea.extend I) ea.source :=
              (ea.contMDiffOn_extend (I := I) hea).continuousOn
            have hXc : ContinuousOn (fun z => chartVecCoord ea X (ea.extend I z)) ea.source :=
              (chartVecCoord_contDiffOn hea hX).continuousOn.comp he_c
                (fun z hz => (ea.extend I).map_source ((ea.extend_source (I := I)).symm ▸ hz))
            exact (hfb.comp_continuousOn he_c).clm_apply hXc
          exact (hcont_rhs.continuousAt (ea.open_source.mem_nhds hxs)).congr (by
            filter_upwards [ea.open_source.mem_nhds hxs] with z hz; exact (hce z hz).symm)
        · have hnt : x ∉ tsupport φ := fun hts => hxs (hK_W (hφ_tsupp hts)).1.1.1
          refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnt] with z hz
          have hfev : φ =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
            filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with w hw
            exact image_eq_zero_of_notMem_tsupport hw
          change (0 : ℝ) = directionalDeriv φ (X z)
          unfold directionalDeriv
          rw [hfev.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_apply, zero_apply, map_zero]; rfl
      have hterm_eq : ∀ (ec : OpenPartialHomeomorph M H)
          (hec : ec ∈ IsManifold.maximalAtlas I ∞ M) (hKM_ec : K_M ⊆ ec.source),
          ∫ y in (ec.extend I).target,
            chartVolumeDensity g ec y * (φ ((ec.extend I).symm y) *
              chartDivergence g ec X ((ec.extend I).symm y)) ∂volume +
          ∫ y in (ec.extend I).target,
            chartVolumeDensity g ec y * directionalDeriv φ (X ((ec.extend I).symm y)) ∂volume = 0 := by
        intro ec hec hKM_ec
        have hKc : IsCompact ((ec.extend I) '' K_M) :=
          hK_comp.image_of_continuousOn
            ((ec.contMDiffOn_extend (I := I) hec).continuousOn.mono hKM_ec)
        have hKs : (ec.extend I) '' K_M ⊆ (ec.extend I).target := by
          rintro _ ⟨x, hx, rfl⟩
          exact (ec.extend I).map_source ((ec.extend_source (I := I)).symm ▸ hKM_ec hx)
        have hint1 : IntegrableOn (fun y => chartVolumeDensity g ec y *
            (φ ((ec.extend I).symm y) * chartDivergence g ec X ((ec.extend I).symm y)))
            (ec.extend I).target volume := by
          have hc : ContinuousOn (fun y => chartVolumeDensity g ec y *
              (φ ((ec.extend I).symm y) * chartDivergence g ec X ((ec.extend I).symm y)))
              (ec.extend I).target :=
            (chartVolumeDensity_contDiffOn g hec).continuousOn.mul
              ((hφ_smooth.continuous.comp_continuousOn (continuousOn_extend_symm ec)).mul
                ((chartDivergence_continuousOn g hec hX).comp (continuousOn_extend_symm ec)
                  (fun y hy => (ec.extend_source (I := I)) ▸ (ec.extend I).map_target hy)))
          refine integrableOn_of_compact_subset (measurableSet_extend_target ec) hKc hKs
            ((hc.mono hKs).integrableOn_compact hKc) fun y hyt hnot => ?_
          have hφ0 : φ ((ec.extend I).symm y) = 0 := by
            by_contra hne; exact hnot ⟨(ec.extend I).symm y, hφ_tsupp (subset_tsupport _ hne),
              (ec.extend I).right_inv hyt⟩
          rw [hφ0, zero_mul, mul_zero]
        have hint2 : IntegrableOn (fun y => chartVolumeDensity g ec y *
            directionalDeriv φ (X ((ec.extend I).symm y)))
            (ec.extend I).target volume := by
          have hc : ContinuousOn (fun y => chartVolumeDensity g ec y *
              directionalDeriv φ (X ((ec.extend I).symm y)))
              (ec.extend I).target :=
            (chartVolumeDensity_contDiffOn g hec).continuousOn.mul
              (hmf_cont.comp_continuousOn (continuousOn_extend_symm ec))
          refine integrableOn_of_compact_subset (measurableSet_extend_target ec) hKc hKs
            ((hc.mono hKs).integrableOn_compact hKc) fun y hyt hnot => ?_
          have hnt : (ec.extend I).symm y ∉ tsupport φ := fun hts =>
            hnot ⟨(ec.extend I).symm y, hφ_tsupp hts, (ec.extend I).right_inv hyt⟩
          have hfev : φ =ᶠ[𝓝 ((ec.extend I).symm y)] (fun _ => (0 : ℝ)) := by
            filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnt] with z hz
            exact image_eq_zero_of_notMem_tsupport hz
          have h0 : directionalDeriv φ (X ((ec.extend I).symm y)) = 0 := by
            unfold directionalDeriv
            rw [hfev.mfderiv_eq, mfderiv_const]
            rfl
          rw [h0, mul_zero]
        rw [← integral_add hint1 hint2, ← hdiv_zero ec hec hKM_ec]
        refine setIntegral_congr_fun (measurableSet_extend_target ec) fun y hy => ?_
        have hxs : (ec.extend I).symm y ∈ ec.source :=
          (ec.extend_source (I := I)) ▸ (ec.extend I).map_target hy
        have hrt := (ec.extend I).right_inv hy
        rw [chartDivergence_smul g hec (hφ_smooth.of_le (by simp)) hX hxs, hrt, mul_add]
        congr 1
        · congr 1
          have hval : directionalDeriv φ (X ((ec.extend I).symm y)) =
              fderivWithin ℝ (φ ∘ (ec.extend I).symm) (range I) y (chartVecCoord ec X y) := by
            have h1 : φ =ᶠ[𝓝 ((ec.extend I).symm y)] (φ ∘ (ec.extend I).symm) ∘ ec.extend I := by
              filter_upwards [ec.open_source.mem_nhds hxs] with z hz
              simp only [Function.comp_apply, (ec.extend I).left_inv ((ec.extend_source (I := I)).symm ▸ hz)]
            have hd1 : MDifferentiableAt I 𝓘(ℝ, Euc) (ec.extend I) ((ec.extend I).symm y) :=
              ((ec.contMDiffOn_extend (I := I) hec).contMDiffAt (ec.open_source.mem_nhds hxs)).mdifferentiableAt
                (by simp : (∞ : ℕ∞ω) ≠ 0)
            have h_img_eq : I '' ec.target = (ec.extend I).target := by
              ext z
              simp only [mem_image, mem_extend_target_iff]
              constructor
              · rintro ⟨w, hw, rfl⟩
                exact ⟨mem_range_self w, by rwa [I.left_inv]⟩
              · rintro ⟨⟨w, rfl⟩, hw⟩
                exact ⟨w, by rwa [I.left_inv] at hw, rfl⟩
            have hd2 : MDifferentiableWithinAt 𝓘(ℝ, Euc) 𝓘(ℝ, ℝ) (φ ∘ (ec.extend I).symm) (range I) y := by
              have hcm : ContMDiffWithinAt 𝓘(ℝ, Euc) I ∞ (ec.extend I).symm (range I) y :=
                ((contMDiffOn_extend_symm hec) y (h_img_eq.symm ▸ hy)).mono_of_mem_nhdsWithin
                  (by
                    rw [h_img_eq]
                    exact Filter.mem_of_superset
                      (Filter.inter_mem
                        ((extend_target_eventuallyEq_range (I := I) ec hy).filter_mono
                          nhdsWithin_le_nhds)
                        self_mem_nhdsWithin)
                      fun z ⟨hz_eq, hz_r⟩ =>
                        (show (z ∈ (ec.extend I).target) = (z ∈ range I) from hz_eq).symm ▸ hz_r)
              have hcmd : ContMDiffWithinAt 𝓘(ℝ, Euc) 𝓘(ℝ, ℝ) ∞ (φ ∘ (ec.extend I).symm) (range I) y :=
                (hφ_smooth ((ec.extend I).symm y)).comp_contMDiffWithinAt y hcm
              exact hcmd.mdifferentiableWithinAt (by simp : (∞ : ℕ∞ω) ≠ 0)
            have hmf := mfderivWithin_comp_of_eq (I := I) (I' := 𝓘(ℝ, Euc)) (I'' := 𝓘(ℝ, ℝ))
              (s := univ) (u := range I) hd2 hd1.mdifferentiableWithinAt
              (fun _ _ => mem_range_self _) (uniqueMDiffWithinAt_univ I) hrt
            rw [mfderivWithin_univ, mfderivWithin_univ] at hmf
            unfold directionalDeriv
            rw [h1.mfderiv_eq]
            have happ := congrArg (fun L => L (X ((ec.extend I).symm y))) hmf
            rw [mfderivWithin_eq_fderivWithin] at happ
            exact happ
          exact hval
      have h1 := hterm_eq ea hea (fun x hx => (hK_W hx).1.1.1)
      have h2 := hterm_eq eb heb (fun x hx => (hK_W hx).1.1.2)
      have hswap_dφ :
          ∫ y in (ea.extend I).target,
            chartVolumeDensity g ea y * directionalDeriv φ (X ((ea.extend I).symm y)) ∂volume =
          ∫ y in (eb.extend I).target,
            chartVolumeDensity g eb y * directionalDeriv φ (X ((eb.extend I).symm y)) ∂volume :=
        chartIntegral_eq_of_support_subset hadm g hea heb
          (f := fun x => directionalDeriv φ (X x)) fun x hx => by
          have hts : x ∈ tsupport φ := by
            by_contra hnt
            have hfev : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
              filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnt] with z hz
              exact image_eq_zero_of_notMem_tsupport hz
            exact hx (by unfold directionalDeriv; rw [hfev.mfderiv_eq, mfderiv_const]; rfl)
          exact (hK_W (hφ_tsupp hts)).1.1
      have hswap_div :
          ∫ y in (eb.extend I).target,
            chartVolumeDensity g eb y * (φ ((eb.extend I).symm y) *
              chartDivergence g eb X ((eb.extend I).symm y)) ∂volume =
          ∫ y in (ea.extend I).target,
            chartVolumeDensity g ea y * (φ ((ea.extend I).symm y) *
              chartDivergence g eb X ((ea.extend I).symm y)) ∂volume :=
        chartIntegral_eq_of_support_subset hadm g heb hea
          (f := fun x => φ x * chartDivergence g eb X x) fun x hx => by
          have hφne : φ x ≠ 0 := left_ne_zero_of_mul hx
          exact (hK_W (hφ_tsupp (subset_tsupport _ hφne))).1.1.symm
      rw [hswap_div, ← hswap_dφ] at h2
      have hdiff_zero :
          ∫ y in (ea.extend I).target,
            chartVolumeDensity g ea y * (φ ((ea.extend I).symm y) *
              (chartDivergence g ea X ((ea.extend I).symm y) -
                chartDivergence g eb X ((ea.extend I).symm y))) ∂volume = 0 := by
        have hmk : ∀ (d : M → ℝ), ContinuousOn d ea.source →
            IntegrableOn (fun y => chartVolumeDensity g ea y * (φ ((ea.extend I).symm y) *
              d ((ea.extend I).symm y))) (ea.extend I).target volume := fun d hd => by
          have hKc : IsCompact ((ea.extend I) '' K_M) :=
            hK_comp.image_of_continuousOn
              ((ea.contMDiffOn_extend (I := I) hea).continuousOn.mono (fun x hx => (hK_W hx).1.1.1))
          have hKs : (ea.extend I) '' K_M ⊆ (ea.extend I).target := by
            rintro _ ⟨x, hx, rfl⟩
            exact (ea.extend I).map_source ((ea.extend_source (I := I)).symm ▸ (hK_W hx).1.1.1)
          have hc := (chartVolumeDensity_contDiffOn g hea).continuousOn.mul
            ((hφ_smooth.continuous.comp_continuousOn (continuousOn_extend_symm ea)).mul
              (hd.comp (continuousOn_extend_symm ea)
                (fun y hy => (ea.extend_source (I := I)) ▸ (ea.extend I).map_target hy)))
          refine integrableOn_of_compact_subset (measurableSet_extend_target ea) hKc hKs
            ((hc.mono hKs).integrableOn_compact hKc) fun y hyt hnot => ?_
          have hφ0 : φ ((ea.extend I).symm y) = 0 := by
            by_contra hne; exact hnot ⟨(ea.extend I).symm y, hφ_tsupp (subset_tsupport _ hne),
              (ea.extend I).right_inv hyt⟩
          rw [hφ0, zero_mul, mul_zero]
        -- subtract the two chart divergence integrals on ea.extend I target
        have hsub_val :
            ∫ y in (ea.extend I).target,
              chartVolumeDensity g ea y * (φ ((ea.extend I).symm y) *
                chartDivergence g ea X ((ea.extend I).symm y)) ∂volume -
            ∫ y in (ea.extend I).target,
              chartVolumeDensity g ea y * (φ ((ea.extend I).symm y) *
                chartDivergence g eb X ((ea.extend I).symm y)) ∂volume = 0 := by linarith
        rw [← hsub_val, ← integral_sub]
        · refine setIntegral_congr_fun (measurableSet_extend_target ea) fun y _ => by ring
        · exact hmk _ (chartDivergence_continuousOn g hea hX)
        · -- integrand is supported on K_M ⊆ ea.source ∩ eb.source
          have hKc : IsCompact ((ea.extend I) '' K_M) :=
            hK_comp.image_of_continuousOn
              ((ea.contMDiffOn_extend (I := I) hea).continuousOn.mono (fun x hx => (hK_W hx).1.1.1))
          have hKs : (ea.extend I) '' K_M ⊆ (ea.extend I).target := by
            rintro _ ⟨x, hx, rfl⟩
            exact (ea.extend I).map_source ((ea.extend_source (I := I)).symm ▸ (hK_W hx).1.1.1)
          have hcd : ContinuousOn (fun y => chartVolumeDensity g ea y * (φ ((ea.extend I).symm y) *
              chartDivergence g eb X ((ea.extend I).symm y))) ((ea.extend I) '' K_M) :=
            ((chartVolumeDensity_contDiffOn g hea).continuousOn.mono hKs).mul
              ((hφ_smooth.continuous.comp_continuousOn ((continuousOn_extend_symm ea).mono hKs)).mul
                ((chartDivergence_continuousOn g heb hX).comp
                  ((continuousOn_extend_symm ea).mono hKs)
                  (by rintro _ ⟨x, hx, rfl⟩
                      rw [(ea.extend I).left_inv ((ea.extend_source (I := I)).symm ▸ (hK_W hx).1.1.1)]
                      exact (hK_W hx).1.1.2)))
          refine integrableOn_of_compact_subset (measurableSet_extend_target ea) hKc hKs
            (hcd.integrableOn_compact hKc) fun y hyt hnot => ?_
          have hφ0 : φ ((ea.extend I).symm y) = 0 := by
            by_contra hne; exact hnot ⟨(ea.extend I).symm y, hφ_tsupp (subset_tsupport _ hne),
              (ea.extend I).right_inv hyt⟩
          rw [hφ0, zero_mul, mul_zero]
      have hdiff_pos : 0 < ∫ y in (ea.extend I).target,
          chartVolumeDensity g ea y * (φ ((ea.extend I).symm y) *
            (chartDivergence g ea X ((ea.extend I).symm y) -
              chartDivergence g eb X ((ea.extend I).symm y))) ∂volume := by
        have hKc : IsCompact ((ea.extend I) '' K_M) :=
          hK_comp.image_of_continuousOn
            ((ea.contMDiffOn_extend (I := I) hea).continuousOn.mono (fun x hx => (hK_W hx).1.1.1))
        have hKs : (ea.extend I) '' K_M ⊆ (ea.extend I).target := by
          rintro _ ⟨x, hx, rfl⟩
          exact (ea.extend I).map_source ((ea.extend_source (I := I)).symm ▸ (hK_W hx).1.1.1)
        have hcd : ContinuousOn (fun y => chartVolumeDensity g ea y * (φ ((ea.extend I).symm y) *
            (chartDivergence g ea X ((ea.extend I).symm y) -
              chartDivergence g eb X ((ea.extend I).symm y)))) ((ea.extend I) '' K_M) :=
          ((chartVolumeDensity_contDiffOn g hea).continuousOn.mono hKs).mul
            ((hφ_smooth.continuous.comp_continuousOn ((continuousOn_extend_symm ea).mono hKs)).mul
              (hδ_cont.comp ((continuousOn_extend_symm ea).mono hKs)
                (by rintro _ ⟨x, hx, rfl⟩
                    rw [(ea.extend I).left_inv ((ea.extend_source (I := I)).symm ▸ (hK_W hx).1.1.1)]
                    exact (hK_W hx).1.1)))
        have hint : IntegrableOn (fun y => chartVolumeDensity g ea y * (φ ((ea.extend I).symm y) *
            (chartDivergence g ea X ((ea.extend I).symm y) -
              chartDivergence g eb X ((ea.extend I).symm y)))) (ea.extend I).target volume :=
          integrableOn_of_compact_subset (measurableSet_extend_target ea) hKc hKs
            (hcd.integrableOn_compact hKc) fun y hyt hnot => by
              have hφ0 : φ ((ea.extend I).symm y) = 0 := by
                by_contra hne; exact hnot ⟨(ea.extend I).symm y, hφ_tsupp (subset_tsupport _ hne),
                  (ea.extend I).right_inv hyt⟩
              rw [hφ0, zero_mul, mul_zero]
        have hnn : ∀ y ∈ (ea.extend I).target,
            0 ≤ chartVolumeDensity g ea y * (φ ((ea.extend I).symm y) *
              (chartDivergence g ea X ((ea.extend I).symm y) -
                chartDivergence g eb X ((ea.extend I).symm y))) := fun y hy => by
          by_cases hφ0 : φ ((ea.extend I).symm y) = 0
          · rw [hφ0, zero_mul, mul_zero]
          · have hxW := hK_W (hφ_tsupp (subset_tsupport _ hφ0))
            have hφnn : 0 ≤ φ ((ea.extend I).symm y) := by
              change 0 ≤ if (ea.extend I).symm y ∈ ea.source then b (ea.extend I ((ea.extend I).symm y)) else 0
              rw [ite_eq_left hxW.1.1.1]; exact b.nonneg
            exact mul_nonneg (chartVolumeDensity_nonneg g ea y) (mul_nonneg hφnn (le_of_lt hxW.1.2))
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          ((ae_restrict_mem (measurableSet_extend_target ea)).mono hnn) hint]
        refine lt_of_lt_of_le (Metric.measure_ball_pos volume (ea.extend I q) (by linarith : 0 < r / 4)) ?_
        refine measure_mono fun y hy => ?_
        have hyK : y ∈ K := Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by linarith : r / 4 ≤ r / 2) hy)
        obtain ⟨x, hxW, hxy⟩ := hK_sub hyK
        have hyt : y ∈ (ea.extend I).target :=
          hxy ▸ (ea.extend I).map_source ((ea.extend_source (I := I)).symm ▸ hxW.1.1.1)
        have hsymm_eq : (ea.extend I).symm y = x := by
          rw [← hxy]; exact (ea.extend I).left_inv ((ea.extend_source (I := I)).symm ▸ hxW.1.1.1)
        refine ⟨?_, hyt⟩
        simp only [Function.mem_support, hsymm_eq, φ, hxW.1.1.1, ite_true, hxy]
        have hρp := chartVolumeDensity_pos g hea hyt
        have hbp : 0 < b y :=
          b.pos_of_mem_ball (Metric.ball_subset_ball (by linarith : r / 4 ≤ r / 2) hy)
        change chartVolumeDensity g ea y *
          (b y * (chartDivergence g ea X x - chartDivergence g eb X x)) ≠ 0
        exact (mul_pos hρp (mul_pos hbp hxW.1.2)).ne'
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpos_case e₂ e₁ he₂ he₁ hq₂ hq₁ (sub_pos.mpr hlt)
    · exact hpos_case e₁ e₂ he₁ he₂ hq₁ hq₂ (sub_pos.mpr hgt)
  -- Extend from dense interior to all of `e₁.source ∩ e₂.source` by continuity.
  by_contra hne
  have hc1 : ContinuousAt (chartDivergence g e₁ X) p :=
    (chartDivergence_continuousOn g he₁ hX).continuousAt (e₁.open_source.mem_nhds hp₁)
  have hc2 : ContinuousAt (chartDivergence g e₂ X) p :=
    (chartDivergence_continuousOn g he₂ hX).continuousAt (e₂.open_source.mem_nhds hp₂)
  have hmem : {q | chartDivergence g e₁ X q ≠ chartDivergence g e₂ X q} ∈ 𝓝 p :=
    Filter.mem_of_superset
      ((hc1.sub hc2).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne)))
      fun q hq => sub_ne_zero.mp hq
  obtain ⟨V, hV_sub, hV_open, hpV⟩ := mem_nhds_iff.mp
    (Filter.inter_mem hmem ((e₁.open_source.inter e₂.open_source).mem_nhds ⟨hp₁, hp₂⟩))
  obtain ⟨q, hqi, hqV⟩ := hadm.dense_interior.exists_mem_open hV_open ⟨p, hpV⟩
  exact (hV_sub hqV).1 (hint_eq q (hV_sub hqV).2.1 (hV_sub hqV).2.2 hqi)

/-- The canonical intrinsic metric divergence `div_g(X)` at `p : M`, evaluated in `chartAt H p`. -/
def metricDivergence (g : PseudoRiemannianMetric I M)
    (X : PseudoRiemannianMetric.TangentField I M) (p : M) : ℝ :=
  chartDivergence g (chartAt H p) X p

omit [MeasurableSpace M] [BorelSpace M] in
/-- On any maximal-atlas chart `e`, `metricDivergence g X p = chartDivergence g e X p`. -/
theorem metricDivergence_eq_chartDivergence (hadm : AdmissibleModel I M) [T2Space M]
    (g : PseudoRiemannianMetric I M) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M)
    {X : PseudoRiemannianMetric.TangentField I M}
    (hX : ContMDiff I I.tangent 1 (T% X)) {p : M} (hp : p ∈ e.source) :
    metricDivergence g X p = chartDivergence g e X p :=
  chartDivergence_eq_of_mem_inter hadm g (IsManifold.chart_mem_maximalAtlas p) he hX
    (mem_chart_source H p) hp

omit [MeasurableSpace M] [BorelSpace M] in
theorem metricDivergence_continuous (hadm : AdmissibleModel I M) [T2Space M]
    (g : PseudoRiemannianMetric I M) {X : PseudoRiemannianMetric.TangentField I M}
    (hX : ContMDiff I I.tangent 1 (T% X)) :
    Continuous (metricDivergence g X) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hc := (chartDivergence_continuousOn g (IsManifold.chart_mem_maximalAtlas p) hX).continuousAt
    ((chartAt H p).open_source.mem_nhds (mem_chart_source H p))
  exact hc.congr (by
    filter_upwards [(chartAt H p).open_source.mem_nhds (mem_chart_source H p)] with q hq
    exact (metricDivergence_eq_chartDivergence hadm g (IsManifold.chart_mem_maximalAtlas p) hX hq).symm)

end GeneralModel

section BoundaryMeasure

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

local notation "EucB" => EuclideanSpace ℝ (Fin m)
local notation "H∂" => EuclideanHalfSpace (m + 1)
local notation "I∂" => modelWithCornersEuclideanHalfSpace (m + 1)

/-- Boundary coordinate Lebesgue integral of `f : M → ℝ≥0∞` weighted by `√|det g∂|`. -/
def boundaryChartLIntegral (g : PseudoRiemannianMetric I∂ M) (e : OpenPartialHomeomorph M H∂)
    (f : M → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y' in boundaryDom e,
    ENNReal.ofReal (boundaryVolumeDensity g e y') *
      f ((e.extend I∂).symm (halfSpaceEmbedding m y')) ∂volume

omit [MeasurableSpace M] [BorelSpace M] in
/-- Change-of-variables invariance of `boundaryChartLIntegral` across overlapping boundary charts. -/
theorem boundaryChartLIntegral_eq_of_support_subset (g : PseudoRiemannianMetric I∂ M)
    {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {f : M → ℝ≥0∞} (hsupp : ∀ p : M, f p ≠ 0 → p ∈ e₁.source ∩ e₂.source) :
    boundaryChartLIntegral g e₁ f = boundaryChartLIntegral g e₂ f := by
  have hrestrict : ∀ (ea eb : OpenPartialHomeomorph M H∂)
      (hsup : ∀ p, f p ≠ 0 → p ∈ ea.source ∩ eb.source),
      boundaryChartLIntegral g ea f =
        ∫⁻ y' in boundaryOverlap ea eb,
          ENNReal.ofReal (boundaryVolumeDensity g ea y') *
            f ((ea.extend I∂).symm (halfSpaceEmbedding m y')) ∂volume := by
    intro ea eb hsup
    unfold boundaryChartLIntegral
    symm
    refine setLIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (isOpen_boundaryOverlap ea eb).measurableSet (isOpen_boundaryDom ea).measurableSet
      (fun _ hy' => hy'.1) ?_
    filter_upwards with y' hy'_diff
    have hnot_eb : (ea.extend I∂).symm (halfSpaceEmbedding m y') ∉ eb.source := fun hmem =>
      hy'_diff.2 ⟨hy'_diff.1, (eb.extend_source (I := I∂)).symm ▸ hmem⟩
    have hf0 : f ((ea.extend I∂).symm (halfSpaceEmbedding m y')) = 0 := by
      by_contra hne; exact hnot_eb (hsup _ hne).2
    rw [hf0, mul_zero]
  rw [hrestrict e₁ e₂ hsupp, hrestrict e₂ e₁ (fun p hp => (hsupp p hp).symm)]
  have hf' : ∀ y' ∈ boundaryOverlap e₁ e₂,
      HasFDerivWithinAt (boundaryTransition e₁ e₂)
        (fderiv ℝ (boundaryTransition e₁ e₂) y') (boundaryOverlap e₁ e₂) y' := fun y' hy' => by
    have hf := boundaryTransition_hasFDerivAt he₁ he₂ hy'
    exact (hf.fderiv.symm ▸ hf).hasFDerivWithinAt
  rw [← boundaryTransition_image he₁ he₂,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (isOpen_boundaryOverlap e₁ e₂).measurableSet hf' (boundaryTransition_injOn he₁ he₂)]
  refine setLIntegral_congr_fun (isOpen_boundaryOverlap e₁ e₂).measurableSet fun y' hy' => ?_
  have hbase : (e₂.extend I∂).symm (halfSpaceEmbedding m (boundaryTransition e₁ e₂ y')) =
      (e₁.extend I∂).symm (halfSpaceEmbedding m y') := by
    rw [boundaryTransition_embed_eq he₁ he₂ hy']
    change (e₂.extend I∂).symm (e₂.extend I∂ ((e₁.extend I∂).symm (halfSpaceEmbedding m y'))) = _
    exact (e₂.extend I∂).left_inv hy'.2
  rw [hbase, boundaryVolumeDensity_transform g he₁ he₂ hy', ENNReal.ofReal_mul (abs_nonneg _),
    mul_assoc]

omit [MeasurableSpace M] [BorelSpace M] in
/-- Real-valued boundary change-of-variables invariance for Bochner integrals. -/
theorem boundaryChartIntegral_eq_of_support_subset (g : PseudoRiemannianMetric I∂ M)
    {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {f : M → ℝ} (hsupp : ∀ p : M, f p ≠ 0 → p ∈ e₁.source ∩ e₂.source) :
    ∫ y' in boundaryDom e₁,
      boundaryVolumeDensity g e₁ y' * f ((e₁.extend I∂).symm (halfSpaceEmbedding m y')) ∂volume =
    ∫ y' in boundaryDom e₂,
      boundaryVolumeDensity g e₂ y' * f ((e₂.extend I∂).symm (halfSpaceEmbedding m y')) ∂volume := by
  have hrestrict : ∀ (ea eb : OpenPartialHomeomorph M H∂)
      (hsup : ∀ p, f p ≠ 0 → p ∈ ea.source ∩ eb.source),
      ∫ y' in boundaryDom ea,
        boundaryVolumeDensity g ea y' * f ((ea.extend I∂).symm (halfSpaceEmbedding m y')) ∂volume =
      ∫ y' in boundaryOverlap ea eb,
        boundaryVolumeDensity g ea y' * f ((ea.extend I∂).symm (halfSpaceEmbedding m y')) ∂volume := by
    intro ea eb hsup
    symm
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero'
      (isOpen_boundaryOverlap ea eb).measurableSet
      (isOpen_boundaryDom ea).measurableSet (fun _ hy' => hy'.1) ?_
    filter_upwards with y' hy'_diff
    have hnot_eb : (ea.extend I∂).symm (halfSpaceEmbedding m y') ∉ eb.source := fun hmem =>
      hy'_diff.2 ⟨hy'_diff.1, (eb.extend_source (I := I∂)).symm ▸ hmem⟩
    have hf0 : f ((ea.extend I∂).symm (halfSpaceEmbedding m y')) = 0 := by
      by_contra hne; exact hnot_eb (hsup _ hne).2
    rw [hf0, mul_zero]
  rw [hrestrict e₁ e₂ hsupp, hrestrict e₂ e₁ (fun p hp => (hsupp p hp).symm)]
  have hf' : ∀ y' ∈ boundaryOverlap e₁ e₂,
      HasFDerivWithinAt (boundaryTransition e₁ e₂)
        (fderiv ℝ (boundaryTransition e₁ e₂) y') (boundaryOverlap e₁ e₂) y' := fun y' hy' => by
    have hf := boundaryTransition_hasFDerivAt he₁ he₂ hy'
    exact (hf.fderiv.symm ▸ hf).hasFDerivWithinAt
  rw [← boundaryTransition_image he₁ he₂,
    integral_image_eq_integral_abs_det_fderiv_smul volume
      (isOpen_boundaryOverlap e₁ e₂).measurableSet hf' (boundaryTransition_injOn he₁ he₂)]
  refine setIntegral_congr_fun (isOpen_boundaryOverlap e₁ e₂).measurableSet fun y' hy' => ?_
  have hbase : (e₂.extend I∂).symm (halfSpaceEmbedding m (boundaryTransition e₁ e₂ y')) =
      (e₁.extend I∂).symm (halfSpaceEmbedding m y') := by
    rw [boundaryTransition_embed_eq he₁ he₂ hy']
    change (e₂.extend I∂).symm (e₂.extend I∂ ((e₁.extend I∂).symm (halfSpaceEmbedding m y'))) = _
    exact (e₂.extend I∂).left_inv hy'.2
  simp only [smul_eq_mul, hbase]
  rw [boundaryVolumeDensity_transform g he₁ he₂ hy', mul_assoc]

/-- The local boundary measure obtained by pushing forward `√|det g∂| dS` along
`y' ↦ (e.extend I∂).symm (0, y')`. -/
def boundaryChartMeasure (g : PseudoRiemannianMetric I∂ M) (e : OpenPartialHomeomorph M H∂) :
    Measure M :=
  Measure.map (fun y' => (e.extend I∂).symm (halfSpaceEmbedding m y'))
    ((volume.restrict (boundaryDom e)).withDensity
      (fun y' => ENNReal.ofReal (boundaryVolumeDensity g e y')))

lemma boundaryChartMeasure_lintegral (g : PseudoRiemannianMetric I∂ M)
    {e : OpenPartialHomeomorph M H∂} (he : e ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(boundaryChartMeasure g e) = boundaryChartLIntegral g e f := by
  have hd_meas : MeasurableSet (boundaryDom e) := (isOpen_boundaryDom e).measurableSet
  have hcont_map : ContinuousOn (fun y' => (e.extend I∂).symm (halfSpaceEmbedding m y'))
      (boundaryDom e) :=
    (continuousOn_extend_symm e).comp ((halfSpaceEmbedding m).continuous).continuousOn
      (fun _ hy' => hy')
  have hmap_aem : AEMeasurable (fun y' => (e.extend I∂).symm (halfSpaceEmbedding m y'))
      ((volume.restrict (boundaryDom e)).withDensity
        (fun y' => ENNReal.ofReal (boundaryVolumeDensity g e y'))) :=
    (hcont_map.aemeasurable hd_meas).mono_ac (withDensity_absolutelyContinuous _ _)
  have hρ_aem : AEMeasurable (fun y' => ENNReal.ofReal (boundaryVolumeDensity g e y'))
      (volume.restrict (boundaryDom e)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (boundaryVolumeDensity_continuousOn g he)).aemeasurable hd_meas
  rw [boundaryChartMeasure, lintegral_map' hf.aemeasurable hmap_aem,
    show (fun a => f ((e.extend I∂).symm (halfSpaceEmbedding m a))) =
      f ∘ (fun y' => (e.extend I∂).symm (halfSpaceEmbedding m y')) from rfl,
    lintegral_withDensity_eq_lintegral_mul₀ hρ_aem
      (hf.comp_aemeasurable (hcont_map.aemeasurable hd_meas))]
  rfl

lemma boundaryChartMeasure_integrable_of_hasCompactSupport [T2Space M]
    (g : PseudoRiemannianMetric I∂ M) {e : OpenPartialHomeomorph M H∂}
    (he : e ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {f : M → ℝ} (hf_cont : Continuous f) (hcomp : HasCompactSupport f)
    (hsupp : tsupport f ⊆ e.source) :
    Integrable f (boundaryChartMeasure g e) := by
  have hd_meas : MeasurableSet (boundaryDom e) := (isOpen_boundaryDom e).measurableSet
  set K : Set EucB := halfSpaceProj m '' ((e.extend I∂) '' (tsupport f ∩ I∂.boundary M))
  have hbd_closed : IsClosed (I∂.boundary M) := I∂.isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hK_comp : IsCompact K :=
    ((hcomp.isCompact.inter_right hbd_closed).image_of_continuousOn
      ((e.contMDiffOn_extend (I := I∂) he).continuousOn.mono
        (inter_subset_left.trans hsupp))).image ((halfSpaceProj m).continuous)
  have hK_sub : K ⊆ boundaryDom e := by
    rintro _ ⟨_, ⟨p, ⟨hp_ts, hp_bd⟩, rfl⟩, rfl⟩
    have hp_s := hsupp hp_ts
    have h0 := (isBoundaryPoint_iff_extend_zero he hp_s).mp hp_bd
    show halfSpaceEmbedding m (halfSpaceProj m (e.extend I∂ p)) ∈ (e.extend I∂).target
    rw [halfSpaceEmbedding_proj_of_zero h0]
    exact (e.extend I∂).map_source ((e.extend_source (I := I∂)).symm ▸ hp_s)
  have hcont_map : ContinuousOn (fun y' => (e.extend I∂).symm (halfSpaceEmbedding m y'))
      (boundaryDom e) :=
    (continuousOn_extend_symm e).comp ((halfSpaceEmbedding m).continuous).continuousOn
      (fun _ hy' => hy')
  have hρf_cont : ContinuousOn (fun y' => boundaryVolumeDensity g e y' *
      f ((e.extend I∂).symm (halfSpaceEmbedding m y'))) (boundaryDom e) :=
    (boundaryVolumeDensity_continuousOn g he).mul (hf_cont.comp_continuousOn hcont_map)
  have hρf_int : IntegrableOn (fun y' => boundaryVolumeDensity g e y' *
      f ((e.extend I∂).symm (halfSpaceEmbedding m y'))) (boundaryDom e) volume := by
    refine integrableOn_of_compact_subset hd_meas hK_comp hK_sub
      ((hρf_cont.mono hK_sub).integrableOn_compact hK_comp) fun y' hd hnot => ?_
    have hnt : (e.extend I∂).symm (halfSpaceEmbedding m y') ∉ tsupport f := fun hts =>
      hnot ⟨e.extend I∂ ((e.extend I∂).symm (halfSpaceEmbedding m y')),
        ⟨(e.extend I∂).symm (halfSpaceEmbedding m y'), ⟨hts, by
          have hps : (e.extend I∂).symm (halfSpaceEmbedding m y') ∈ e.source :=
            (e.extend_source (I := I∂)) ▸ (e.extend I∂).map_target hd
          change I∂.IsBoundaryPoint ((e.extend I∂).symm (halfSpaceEmbedding m y'))
          rw [isBoundaryPoint_iff_extend_zero he hps, (e.extend I∂).right_inv hd]
          exact halfSpaceEmbedding_zero m y'⟩, rfl⟩,
        by rw [(e.extend I∂).right_inv hd, halfSpaceProj_comp_embedding]⟩
    rw [image_eq_zero_of_notMem_tsupport hnt, mul_zero]
  have hmap_aem : AEMeasurable (fun y' => (e.extend I∂).symm (halfSpaceEmbedding m y'))
      ((volume.restrict (boundaryDom e)).withDensity
        (fun y' => ENNReal.ofReal (boundaryVolumeDensity g e y'))) :=
    (hcont_map.aemeasurable hd_meas).mono_ac (withDensity_absolutelyContinuous _ _)
  have hρ_aem : AEMeasurable (fun y' => ENNReal.ofReal (boundaryVolumeDensity g e y'))
      (volume.restrict (boundaryDom e)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (boundaryVolumeDensity_continuousOn g he)).aemeasurable hd_meas
  rw [boundaryChartMeasure, integrable_map_measure hf_cont.aestronglyMeasurable hmap_aem,
    integrable_withDensity_iff_integrable_smul₀' hρ_aem
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact hρf_int.congr_fun (fun y' _ => by
    rw [smul_eq_mul, ENNReal.toReal_ofReal (by unfold boundaryVolumeDensity; exact Real.sqrt_nonneg _)]
    rfl) hd_meas

/-- Partition-of-unity assembly of the intrinsic boundary measure `dS_g`. -/
def boundaryMeasureFrom (g : PseudoRiemannianMetric I∂ M) {ι : Type*}
    (e : ι → OpenPartialHomeomorph M H∂) (ρ : SmoothPartitionOfUnity ι I∂ M univ)
    (s : Finset ι) : Measure M :=
  Measure.sum fun i : s =>
    (boundaryChartMeasure g (e i.1)).withDensity (fun x => ENNReal.ofReal (ρ i.1 x))

/-- Independence of `boundaryMeasureFrom` from the choice of charts and partition of unity. -/
private lemma boundaryMeasureFrom_apply (g : PseudoRiemannianMetric I∂ M) {ι : Type*}
    (e : ι → OpenPartialHomeomorph M H∂) (ρ : SmoothPartitionOfUnity ι I∂ M univ)
    (s : Finset ι) (he : ∀ i ∈ s, e i ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {A : Set M} (hA : MeasurableSet A) :
    boundaryMeasureFrom g e ρ s A =
      ∑ i ∈ s, boundaryChartLIntegral g (e i)
        (fun x => ENNReal.ofReal (ρ i x) * A.indicator 1 x) := by
  unfold boundaryMeasureFrom
  rw [Measure.sum_apply_of_countable _ A, tsum_fintype, ← Finset.sum_attach s]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [withDensity_apply _ hA, ← lintegral_indicator hA]
  have hmeas : Measurable (fun x => ENNReal.ofReal (ρ i.1 x) * A.indicator 1 x) :=
    (ENNReal.continuous_ofReal.comp (ρ i.1).contMDiff.continuous).measurable.mul
      (measurable_const.indicator hA)
  rw [← boundaryChartMeasure_lintegral g (he i.1 i.2) hmeas]
  congr 1; funext x; by_cases hx : x ∈ A <;> simp [hx]

private lemma boundaryMeasureFrom_split (g : PseudoRiemannianMetric I∂ M) {ιA ιB : Type*}
    (eA : ιA → OpenPartialHomeomorph M H∂) (ρA : SmoothPartitionOfUnity ιA I∂ M univ)
    (sA : Finset ιA) (heA : ∀ i ∈ sA, eA i ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (ρB : SmoothPartitionOfUnity ιB I∂ M univ) (sB : Finset ιB)
    (hfinB : ∀ x : M, ∑ j ∈ sB, ρB j x = 1) {A : Set M} (hA : MeasurableSet A) :
    ∑ i ∈ sA, boundaryChartLIntegral g (eA i) (fun x => ENNReal.ofReal (ρA i x) * A.indicator 1 x) =
    ∑ i ∈ sA, ∑ j ∈ sB, boundaryChartLIntegral g (eA i)
      (fun x => ENNReal.ofReal (ρA i x * ρB j x) * A.indicator 1 x) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hpt : ∀ x : M, ENNReal.ofReal (ρA i x) * A.indicator 1 x =
      ∑ j ∈ sB, ENNReal.ofReal (ρA i x * ρB j x) * A.indicator 1 x := fun x => by
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      mul_nonneg (ρA.nonneg i x) (ρB.nonneg j x)), ← Finset.mul_sum, hfinB x, mul_one]
  unfold boundaryChartLIntegral
  simp_rw [hpt, Finset.mul_sum]
  have hd_meas : MeasurableSet (boundaryDom (eA i)) := (isOpen_boundaryDom (eA i)).measurableSet
  have hcont_map : ContinuousOn (fun y' => ((eA i).extend I∂).symm (halfSpaceEmbedding m y'))
      (boundaryDom (eA i)) :=
    (continuousOn_extend_symm (eA i)).comp ((halfSpaceEmbedding m).continuous).continuousOn
      (fun _ hy' => hy')
  have hρ_aem : AEMeasurable (fun y' => ENNReal.ofReal (boundaryVolumeDensity g (eA i) y'))
      (volume.restrict (boundaryDom (eA i))) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (boundaryVolumeDensity_continuousOn g (heA i hi))).aemeasurable hd_meas
  exact lintegral_finsetSum' sB fun j _ =>
    hρ_aem.mul (((ENNReal.continuous_ofReal.comp ((ρA i).contMDiff.continuous.mul (ρB j).contMDiff.continuous)).measurable.mul
      (measurable_const.indicator hA)).comp_aemeasurable (hcont_map.aemeasurable hd_meas))

theorem boundaryMeasureFrom_eq (g : PseudoRiemannianMetric I∂ M)
    {ι₁ ι₂ : Type*}
    {e₁ : ι₁ → OpenPartialHomeomorph M H∂} {ρ₁ : SmoothPartitionOfUnity ι₁ I∂ M univ} {s₁ : Finset ι₁}
    (he₁ : ∀ i ∈ s₁, e₁ i ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (hsub₁ : ∀ i, tsupport (ρ₁ i) ⊆ (e₁ i).source)
    (hfin₁ : ∀ x : M, ∑ i ∈ s₁, ρ₁ i x = 1)
    {e₂ : ι₂ → OpenPartialHomeomorph M H∂} {ρ₂ : SmoothPartitionOfUnity ι₂ I∂ M univ} {s₂ : Finset ι₂}
    (he₂ : ∀ j ∈ s₂, e₂ j ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (hsub₂ : ∀ j, tsupport (ρ₂ j) ⊆ (e₂ j).source)
    (hfin₂ : ∀ x : M, ∑ j ∈ s₂, ρ₂ j x = 1) :
    boundaryMeasureFrom g e₁ ρ₁ s₁ = boundaryMeasureFrom g e₂ ρ₂ s₂ := by
  ext A hA
  rw [boundaryMeasureFrom_apply g e₁ ρ₁ s₁ he₁ hA,
    boundaryMeasureFrom_apply g e₂ ρ₂ s₂ he₂ hA,
    boundaryMeasureFrom_split g e₁ ρ₁ s₁ he₁ ρ₂ s₂ hfin₂ hA,
    boundaryMeasureFrom_split g e₂ ρ₂ s₂ he₂ ρ₁ s₁ hfin₁ hA,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
  have heq := boundaryChartLIntegral_eq_of_support_subset g (he₁ i hi) (he₂ j hj)
    (f := fun x => ENNReal.ofReal (ρ₁ i x * ρ₂ j x) * A.indicator 1 x) fun p hp => by
      have hne : ρ₁ i p * ρ₂ j p ≠ 0 := by intro h0; exact hp (by simp [h0])
      exact ⟨hsub₁ i (subset_tsupport _ (left_ne_zero_of_mul hne)),
        hsub₂ j (subset_tsupport _ (right_ne_zero_of_mul hne))⟩
  simpa only [mul_comm (ρ₁ i _)] using heq

/-- The canonical intrinsic boundary measure `dS_g` on a compact Hausdorff half-space manifold. -/
def boundaryMeasure [CompactSpace M] [T2Space M] (g : PseudoRiemannianMetric I∂ M) :
    Measure M :=
  let h := exists_finite_chart_partition (I := I∂) (M := M)
  boundaryMeasureFrom g (fun x => chartAt H∂ x) h.choose h.choose_spec.choose

theorem boundaryMeasure_eq_of_partition [CompactSpace M] [T2Space M]
    (g : PseudoRiemannianMetric I∂ M)
    {ι : Type*} {e : ι → OpenPartialHomeomorph M H∂}
    {ρ : SmoothPartitionOfUnity ι I∂ M univ} {s : Finset ι}
    (he : ∀ i ∈ s, e i ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (hsub : ∀ i, tsupport (ρ i) ⊆ (e i).source)
    (hfin : ∀ x : M, ∑ i ∈ s, ρ i x = 1) :
    boundaryMeasure g = boundaryMeasureFrom g e ρ s := by
  let h := exists_finite_chart_partition (I := I∂) (M := M)
  exact boundaryMeasureFrom_eq g
    (fun x _ => IsManifold.chart_mem_maximalAtlas x)
    h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2
    he hsub hfin

theorem boundaryMeasure_integral_eq_sum_chartIntegral [CompactSpace M] [T2Space M]
    (g : PseudoRiemannianMetric I∂ M)
    {ι : Type*} {e : ι → OpenPartialHomeomorph M H∂}
    {ρ : SmoothPartitionOfUnity ι I∂ M univ} {s : Finset ι}
    (he : ∀ i ∈ s, e i ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (hsub : ∀ i, tsupport (ρ i) ⊆ (e i).source)
    (hfin : ∀ x : M, ∑ i ∈ s, ρ i x = 1)
    {f : M → ℝ} (hf_cont : Continuous f) :
    ∫ x, f x ∂(boundaryMeasure g) =
      ∑ i ∈ s, ∫ y' in boundaryDom (e i),
        boundaryVolumeDensity g (e i) y' *
          (ρ i (((e i).extend I∂).symm (halfSpaceEmbedding m y')) *
            f (((e i).extend I∂).symm (halfSpaceEmbedding m y'))) ∂volume := by
  rw [boundaryMeasure_eq_of_partition g he hsub hfin]
  unfold boundaryMeasureFrom
  have hint_term : ∀ i ∈ s,
      Integrable f ((boundaryChartMeasure g (e i)).withDensity (fun x => ENNReal.ofReal (ρ i x))) := by
    intro i hi
    have hρ_m : Measurable (fun x => ENNReal.ofReal (ρ i x)) :=
      (ENNReal.continuous_ofReal.comp (ρ i).contMDiff.continuous).measurable
    rw [integrable_withDensity_iff_integrable_smul₀' hρ_m.aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact (boundaryChartMeasure_integrable_of_hasCompactSupport g (he i hi)
      ((ρ i).contMDiff.continuous.mul hf_cont) (HasCompactSupport.of_compactSpace _)
      ((tsupport_mul_subset_left (f := fun x => ρ i x) (g := f)).trans (hsub i))).congr
      (Filter.Eventually.of_forall fun x => by
        simp [smul_eq_mul, ENNReal.toReal_ofReal (ρ.nonneg i x)])
  rw [Measure.sum_fintype, integral_finsetSum_measure (fun i _ => hint_term i.1 i.2),
    ← Finset.sum_attach s]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd_meas : MeasurableSet (boundaryDom (e i.1)) := (isOpen_boundaryDom (e i.1)).measurableSet
  have hcont_map : ContinuousOn (fun y' => ((e i.1).extend I∂).symm (halfSpaceEmbedding m y'))
      (boundaryDom (e i.1)) :=
    (continuousOn_extend_symm (e i.1)).comp ((halfSpaceEmbedding m).continuous).continuousOn
      (fun _ hy' => hy')
  have hmap_aem : AEMeasurable (fun y' => ((e i.1).extend I∂).symm (halfSpaceEmbedding m y'))
      ((volume.restrict (boundaryDom (e i.1))).withDensity
        (fun y' => ENNReal.ofReal (boundaryVolumeDensity g (e i.1) y'))) :=
    (hcont_map.aemeasurable hd_meas).mono_ac (withDensity_absolutelyContinuous _ _)
  have hρ_m : Measurable (fun x => ENNReal.ofReal (ρ i.1 x)) :=
    (ENNReal.continuous_ofReal.comp (ρ i.1).contMDiff.continuous).measurable
  have hdens_aem : AEMeasurable (fun y' => ENNReal.ofReal (boundaryVolumeDensity g (e i.1) y'))
      (volume.restrict (boundaryDom (e i.1))) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (boundaryVolumeDensity_continuousOn g (he i.1 i.2))).aemeasurable hd_meas
  rw [integral_withDensity_eq_integral_toReal_smul hρ_m
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hfn : (fun x => (ENNReal.ofReal (ρ i.1 x)).toReal • f x) = fun x => ρ i.1 x * f x := by
    funext x; simp [smul_eq_mul, ENNReal.toReal_ofReal (ρ.nonneg i.1 x)]
  rw [hfn, boundaryChartMeasure,
    integral_map (f := fun x => ρ i.1 x * f x) hmap_aem
      ((ρ i.1).contMDiff.continuous.mul hf_cont).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hdens_aem
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun hd_meas fun y' _ => by
    rw [smul_eq_mul, ENNReal.toReal_ofReal (by unfold boundaryVolumeDensity; exact Real.sqrt_nonneg _)]

/-- `boundaryMeasure g` is supported on the manifold boundary `I∂.boundary M`. -/
theorem boundaryMeasure_compl_boundary [CompactSpace M] [T2Space M]
    (g : PseudoRiemannianMetric I∂ M) :
    boundaryMeasure g (I∂.boundary M)ᶜ = 0 := by
  let h := exists_finite_chart_partition (I := I∂) (M := M)
  let ρ := h.choose
  let s := h.choose_spec.choose
  change boundaryMeasureFrom g (fun x => chartAt H∂ x) ρ s (I∂.boundary M)ᶜ = 0
  unfold boundaryMeasureFrom
  have hopen : MeasurableSet (I∂.boundary M)ᶜ :=
    (I∂.isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)).isOpen_compl.measurableSet
  rw [Measure.sum_apply_of_countable _ _, tsum_fintype]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [withDensity_apply _ hopen, ← lintegral_indicator hopen]
  have hmeas : Measurable ((I∂.boundary M)ᶜ.indicator (fun x => ENNReal.ofReal (ρ i.1 x))) :=
    (ENNReal.continuous_ofReal.comp (ρ i.1).contMDiff.continuous).measurable.indicator hopen
  rw [boundaryChartMeasure_lintegral g (IsManifold.chart_mem_maximalAtlas i.1) hmeas]
  unfold boundaryChartLIntegral
  have h0 : ∀ y' ∈ boundaryDom (chartAt H∂ i.1),
      ENNReal.ofReal (boundaryVolumeDensity g (chartAt H∂ i.1) y') *
        (I∂.boundary M)ᶜ.indicator (fun x => ENNReal.ofReal (ρ i.1 x))
          (((chartAt H∂ i.1).extend I∂).symm (halfSpaceEmbedding m y')) = 0 := by
    intro y' hy'
    have hps : ((chartAt H∂ i.1).extend I∂).symm (halfSpaceEmbedding m y') ∈
        (chartAt H∂ i.1).source :=
      ((chartAt H∂ i.1).extend_source (I := I∂)) ▸ ((chartAt H∂ i.1).extend I∂).map_target hy'
    have hbd : I∂.IsBoundaryPoint (((chartAt H∂ i.1).extend I∂).symm (halfSpaceEmbedding m y')) := by
      rw [isBoundaryPoint_iff_extend_zero (IsManifold.chart_mem_maximalAtlas i.1) hps,
        ((chartAt H∂ i.1).extend I∂).right_inv hy']
      exact halfSpaceEmbedding_zero m y'
    rw [Set.indicator_of_notMem (not_not.mpr hbd), mul_zero]
  rw [lintegral_congr_ae ((ae_restrict_iff' (isOpen_boundaryDom _).measurableSet).mpr
    (Filter.Eventually.of_forall h0)), lintegral_zero]

/-- `boundaryMeasure g` is a finite measure on every compact Hausdorff half-space manifold. -/
theorem isFiniteMeasure_boundaryMeasure [CompactSpace M] [T2Space M]
    (g : PseudoRiemannianMetric I∂ M) :
    IsFiniteMeasure (boundaryMeasure g) := by
  refine ⟨?_⟩
  let h := exists_finite_chart_partition (I := I∂) (M := M)
  let ρ := h.choose
  let s := h.choose_spec.choose
  have hsub := h.choose_spec.choose_spec.1
  change boundaryMeasureFrom g (fun x => chartAt H∂ x) ρ s univ < (⊤ : ℝ≥0∞)
  unfold boundaryMeasureFrom
  rw [Measure.sum_apply_of_countable _ univ, tsum_fintype]
  refine ENNReal.sum_lt_top.mpr fun i _ => ?_
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have he : chartAt H∂ i.1 ∈ IsManifold.maximalAtlas I∂ ∞ M := IsManifold.chart_mem_maximalAtlas i.1
  have hρ_int := boundaryChartMeasure_integrable_of_hasCompactSupport g he
    (ρ i.1).contMDiff.continuous (HasCompactSupport.of_compactSpace _) (hsub i.1)
  have hlt := hρ_int.hasFiniteIntegral
  rwa [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (ρ.nonneg i.1))] at hlt

theorem boundaryMeasure_eq_zero_of_boundary_empty [CompactSpace M] [T2Space M]
    (g : PseudoRiemannianMetric I∂ M) (hempty : I∂.boundary M = ∅) :
    boundaryMeasure g = 0 := by
  ext A _
  have h := boundaryMeasure_compl_boundary g
  rw [hempty, compl_empty] at h
  exact measure_mono_null (subset_univ A) h

end BoundaryMeasure

end TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
