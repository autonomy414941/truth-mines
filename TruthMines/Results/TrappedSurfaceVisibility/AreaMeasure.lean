module

public import TruthMines.Results.TrappedSurfaceVisibility.Statement
import TruthMines.Core.Geometry.Lorentzian.Hypersurface.InducedMetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Sum

/-!
# Intrinsic `2`-Area API, Open-Disk Reparametrization, and Non-Injective Riemannian Area Jacobian Inequality

This module establishes the measure-theoretic foundation for `inducedAreaMeasure`:

1. Pullback `PseudoRiemannianMetric I₂ B` (`pullbackRiemannianMetric`) of any smooth spacelike
   immersion `ι : B → M`, identifying `inducedChartGram`, `inducedChartAreaDensity`, and
   `inducedChartMeasure` with `ManifoldDivergence.{chartGram, chartVolumeDensity, chartMeasure}`.
2. Agreement with `ManifoldDivergence.metricVolumeMeasure` on compact `2`-surfaces `S`, giving
   finiteness (`inducedAreaMeasure g ι univ < ⊤`) and strict positivity (`0 < inducedAreaMeasure g ι univ`).
3. Exact coordinate evaluation on measurable subsets inside any maximal-atlas chart (`inducedAreaMeasure_subset_chart`),
   and smooth injective open-disk reparametrization (`lintegral_ball_le_inducedAreaMeasure_of_sub_range`).
4. Weighted non-injective `ℝ²` and `2`-manifold Jacobian area inequality
   (`setLIntegral_le_of_image_fderivWithin`, `inducedAreaMeasure_le_of_countable_patches`) via
   `MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology BigOperators ENNReal

namespace TruthMines.Results.TrappedSurfaceVisibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

local notation "I₄" => 𝓘(ℝ, V₄)
local notation "I₂" => 𝓘(ℝ, V₂)

/-! ### 1. Pullback `PseudoRiemannianMetric` of a Smooth Spacelike `2`-Immersion -/

/-- Pullback bilinear form `(ι^* g)_x(u, v) = g_{ι x}(dι_x u, dι_x v)` on a `2`-manifold `B`. -/
def pullbackForm {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) {B : Type*} [TopologicalSpace B] [ChartedSpace V₂ B]
    (ι : B → M) (x : B) : TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x →L[ℝ] ℝ :=
  (g.form (ι x)).bilinearComp (mfderiv I₂ I₄ ι x) (mfderiv I₂ I₄ ι x)

@[simp] lemma pullbackForm_apply {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
    [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M) {B : Type*} [TopologicalSpace B]
    [ChartedSpace V₂ B] (ι : B → M) (x : B) (u v : TangentSpace I₂ x) :
    pullbackForm g ι x u v = g.form (ι x) (mfderiv I₂ I₄ ι x u) (mfderiv I₂ I₄ ι x v) := rfl

/-- Any smooth spacelike `2`-immersion `ι : B → M` pulls `g` back to a smooth positive-definite
`PseudoRiemannianMetric I₂ B`. -/
def pullbackRiemannianMetric {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
    [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M)
    {B : Type*} [TopologicalSpace B] [ChartedSpace V₂ B] [IsManifold I₂ ∞ B]
    (ι : B → M) (hsm : ContMDiff I₂ I₄ ∞ ι)
    (hsp : ∀ (x : B) (u : TangentSpace I₂ x), u ≠ 0 →
      0 < g.form (ι x) (mfderiv I₂ I₄ ι x u) (mfderiv I₂ I₄ ι x u)) :
    PseudoRiemannianMetric I₂ B where
  form := pullbackForm g ι
  smooth_form := by
    apply AtlasChart.bilinearSection_smooth_of_fields
    intro c hc s hs u v
    have hsmap := hsm.contMDiffAt (x := s)
    have pushed (w : V₂) : ContMDiffAt I₂ (𝓘(ℝ, V₄)).tangent ∞
        (fun q => TotalSpace.mk' V₄ (ι q) (mfderiv I₂ I₄ ι q (AtlasChart.field c w q))) s := by
      have hm : ContMDiffAt (𝓘(ℝ, V₂)).tangent (𝓘(ℝ, V₄)).tangent ∞ (tangentMap I₂ I₄ ι)
          ⟨s, AtlasChart.field c w s⟩ := hsmap.contMDiffAt_tangentMap (by simp)
      exact hm.comp s (AtlasChart.field_smooth c hc w hs)
    have hf : ContMDiffAt I₂ (ModelWithCorners.prod I₄ 𝓘(ℝ, V₄ →L[ℝ] V₄ →L[ℝ] ℝ)) ∞
        (fun q => TotalSpace.mk' (V₄ →L[ℝ] V₄ →L[ℝ] ℝ)
          (E := fun x : M => TangentSpace I₄ x →L[ℝ] TangentSpace I₄ x →L[ℝ] ℝ)
          (ι q) (g.form (ι q))) s :=
      (g.smooth_form (ι s)).comp s hsmap
    have hp : ContMDiffAt I₂ (ModelWithCorners.prod I₄ 𝓘(ℝ, ℝ)) ∞ (fun q =>
        TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (ι q)
          (pullbackForm g ι q (AtlasChart.field c u q) (AtlasChart.field c v q))) s :=
      hf.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) (pushed u) (pushed v)
    have hcoord := (Bundle.contMDiffAt_totalSpace.mp hp).2
    simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using hcoord
  symmetric x u v := g.symmetric (ι x) _ _
  nondegenerate x u₁ u₂ hu := by
    by_contra hne
    have hsub : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
    have hpos := hsp x (u₁ - u₂) hsub
    have hzero : pullbackForm g ι x (u₁ - u₂) (u₁ - u₂) = 0 := by
      have hsym : pullbackForm g ι x (u₁ - u₂) u₁ = pullbackForm g ι x u₁ (u₁ - u₂) :=
        g.symmetric (ι x) _ _
      have hsym2 : pullbackForm g ι x (u₁ - u₂) u₂ = pullbackForm g ι x u₂ (u₁ - u₂) :=
        g.symmetric (ι x) _ _
      rw [map_sub, hsym, hsym2, hu, sub_self]
    exact hpos.ne' hzero

lemma axes2_eq_single (a : Fin 2) :
    axes2 a = EuclideanSpace.single a (1 : ℝ) := by
  simp [axes2, EuclideanSpace.basisFun_apply]

lemma mem_extend_I2_target {B : Type*} [TopologicalSpace B] [ChartedSpace V₂ B]
    (e : OpenPartialHomeomorph B V₂) {y : V₂} :
    y ∈ (e.extend I₂).target ↔ y ∈ e.target := by
  simp

lemma measurableSet_image_chart {B : Type*} [TopologicalSpace B]
    [MeasurableSpace B] [BorelSpace B]
    (e : OpenPartialHomeomorph B V₂) {A : Set B} (hA : MeasurableSet A) (hsub : A ⊆ e.source) :
    MeasurableSet (e '' A) := by
  have heq : e '' A = Subtype.val '' ((e.target.domRestrict e.symm) ⁻¹' A) := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨e z, e.map_source (hsub hz)⟩, ?_, rfl⟩
      change e.symm (e z) ∈ A
      rw [e.left_inv (hsub hz)]
      exact hz
    · rintro ⟨⟨y', hy'⟩, hpre, rfl⟩
      exact ⟨e.symm y', hpre, e.right_inv hy'⟩
  rw [heq]
  exact (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image.mpr
    (e.continuousOn_symm.domRestrict.measurable hA)

lemma chartGram_pullback_eq {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
    [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M)
    {B : Type*} [TopologicalSpace B] [ChartedSpace V₂ B] [IsManifold I₂ ∞ B]
    (ι : B → M) (hsm : ContMDiff I₂ I₄ ∞ ι)
    (hsp : ∀ (x : B) (u : TangentSpace I₂ x), u ≠ 0 →
      0 < g.form (ι x) (mfderiv I₂ I₄ ι x u) (mfderiv I₂ I₄ ι x u))
    {e : OpenPartialHomeomorph B V₂} (he : e ∈ IsManifold.maximalAtlas I₂ ∞ B)
    {y : V₂} (hy : y ∈ e.target) :
    chartGram (pullbackRiemannianMetric g ι hsm hsp) e y = inducedChartGram g ι e y := by
  ext a b
  have hfld : ∀ c : Fin 2,
      mfderivWithin I₂ I₂ (e.extend I₂).symm (range I₂) y (EuclideanSpace.single c 1) =
        AtlasChart.field e (axes2 c) (e.symm y) := by
    intro c
    rw [axes2_eq_single, show range I₂ = univ by simp, mfderivWithin_univ]
    change mfderiv I₂ I₂ e.symm y (EuclideanSpace.single c 1) = _
    exact (AtlasChart.field_eq_inverse_derivative e he hy (EuclideanSpace.single c 1)).symm
  simp only [chartGram, pullbackRiemannianMetric, pullbackForm_apply, inducedChartGram]
  change g.form (ι (e.symm y))
    (mfderiv I₂ I₄ ι (e.symm y)
      (mfderivWithin I₂ I₂ (e.extend I₂).symm (range I₂) y (EuclideanSpace.single a 1)))
    (mfderiv I₂ I₄ ι (e.symm y)
      (mfderivWithin I₂ I₂ (e.extend I₂).symm (range I₂) y (EuclideanSpace.single b 1))) = _
  rw [hfld a, hfld b]

lemma chartVolumeDensity_pullback_eq {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
    [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M)
    {B : Type*} [TopologicalSpace B] [ChartedSpace V₂ B] [IsManifold I₂ ∞ B]
    (ι : B → M) (hsm : ContMDiff I₂ I₄ ∞ ι)
    (hsp : ∀ (x : B) (u : TangentSpace I₂ x), u ≠ 0 →
      0 < g.form (ι x) (mfderiv I₂ I₄ ι x u) (mfderiv I₂ I₄ ι x u))
    {e : OpenPartialHomeomorph B V₂} (he : e ∈ IsManifold.maximalAtlas I₂ ∞ B)
    {y : V₂} (hy : y ∈ e.target) :
    chartVolumeDensity (pullbackRiemannianMetric g ι hsm hsp) e y =
      inducedChartAreaDensity g ι e y := by
  unfold chartVolumeDensity inducedChartAreaDensity
  rw [chartGram_pullback_eq g ι hsm hsp he hy]

lemma chartMeasure_pullback_eq {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
    [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M)
    {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
    [ChartedSpace V₂ B] [IsManifold I₂ ∞ B]
    (ι : B → M) (hsm : ContMDiff I₂ I₄ ∞ ι)
    (hsp : ∀ (x : B) (u : TangentSpace I₂ x), u ≠ 0 →
      0 < g.form (ι x) (mfderiv I₂ I₄ ι x u) (mfderiv I₂ I₄ ι x u))
    {e : OpenPartialHomeomorph B V₂} (he : e ∈ IsManifold.maximalAtlas I₂ ∞ B) :
    chartMeasure (pullbackRiemannianMetric g ι hsm hsp) e = inducedChartMeasure g ι e := by
  unfold chartMeasure inducedChartMeasure
  have htarget : (e.extend I₂).target = e.target := by simp
  have hsymm : ((e.extend I₂).symm : V₂ → B) = e.symm := rfl
  rw [htarget, hsymm]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem e.open_target.measurableSet] with y hy
  rw [chartVolumeDensity_pullback_eq g ι hsm hsp he hy]

/-! ### 2. Chart Evaluation, Compact Agreement with `metricVolumeMeasure`, and Positivity -/

lemma inducedAreaMeasure_apply_eq_tsum {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
    [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M)
    {B : Type*} [TopologicalSpace B] [T2Space B] [SigmaCompactSpace B]
    [MeasurableSpace B] [BorelSpace B] [ChartedSpace V₂ B] [IsManifold I₂ ∞ B]
    (ι : B → M) (hsm : ContMDiff I₂ I₄ ∞ ι)
    (hsp : ∀ (x : B) (u : TangentSpace I₂ x), u ≠ 0 →
      0 < g.form (ι x) (mfderiv I₂ I₄ ι x u) (mfderiv I₂ I₄ ι x u))
    {A : Set B} (hA : MeasurableSet A) :
    let ρ := (SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I₂ B).choose
    inducedAreaMeasure g ι A =
      ∑' x : B, chartLIntegral (pullbackRiemannianMetric g ι hsm hsp) (chartAt V₂ x)
        (fun z => ENNReal.ofReal (ρ x z) * A.indicator 1 z) := by
  intro ρ
  unfold inducedAreaMeasure
  dsimp only
  rw [Measure.sum_apply _ hA]
  congr 1; funext x
  rw [← chartMeasure_pullback_eq g ι hsm hsp (IsManifold.chart_mem_maximalAtlas x),
    withDensity_apply _ hA, ← lintegral_indicator hA]
  have hmeas : Measurable (fun z => ENNReal.ofReal (ρ x z) * A.indicator 1 z) :=
    (ENNReal.continuous_ofReal.comp (ρ x).contMDiff.continuous).measurable.mul
      (measurable_const.indicator hA)
  rw [← chartMeasure_lintegral (pullbackRiemannianMetric g ι hsm hsp)
    (IsManifold.chart_mem_maximalAtlas x) hmeas]
  congr 1; funext z
  by_cases hz : z ∈ A <;> simp [ρ, hz]

/-- On a compact `2`-manifold `S`, `inducedAreaMeasure g ι` agrees identically with
`ManifoldDivergence.metricVolumeMeasure` of `pullbackRiemannianMetric`. -/
theorem inducedAreaMeasure_eq_metricVolumeMeasure {M : Type*} [TopologicalSpace M]
    [ChartedSpace V₄ M] [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S] [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    (ι : S → M) (hsm : ContMDiff I₂ I₄ ∞ ι)
    (hsp : ∀ (x : S) (u : TangentSpace I₂ x), u ≠ 0 →
      0 < g.form (ι x) (mfderiv I₂ I₄ ι x u) (mfderiv I₂ I₄ ι x u)) :
    inducedAreaMeasure g ι =
      metricVolumeMeasure (pullbackRiemannianMetric g ι hsm hsp) := by
  let ρ := (SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I₂ S).choose
  have hsub : ∀ x : S, tsupport (ρ x) ⊆ (chartAt V₂ x).source :=
    (SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I₂ S).choose_spec
  have hfin : {x : S | (Function.support (ρ x)).Nonempty}.Finite :=
    LocallyFinite.finite_nonempty_of_compact fun x =>
      let ⟨U, hU, hf⟩ := ρ.locallyFinite x
      ⟨U, hU, hf⟩
  let s : Finset S := hfin.toFinset
  have hsum_one : ∀ z : S, ∑ x ∈ s, ρ x z = 1 := fun z => by
    rw [← ρ.sum_eq_one (mem_univ z)]
    exact (finsum_eq_sum_of_support_subset _ fun i hi => hfin.mem_toFinset.mpr ⟨z, hi⟩).symm
  rw [metricVolumeMeasure_eq_of_partition admissibleModel_boundaryless
    (pullbackRiemannianMetric g ι hsm hsp)
    (fun x _ => IsManifold.chart_mem_maximalAtlas x) hsub hsum_one]
  ext A hA
  have htsum := inducedAreaMeasure_apply_eq_tsum g ι hsm hsp hA
  dsimp only at htsum
  rw [htsum]
  have hzero : ∀ x ∉ s,
      chartLIntegral (pullbackRiemannianMetric g ι hsm hsp) (chartAt V₂ x)
        (fun z => ENNReal.ofReal (ρ x z) * A.indicator 1 z) = 0 := by
    intro x hxs
    have hρ0 : ∀ z : S, ρ x z = 0 := by
      intro z
      by_contra hne
      exact hxs (hfin.mem_toFinset.mpr ⟨z, hne⟩)
    unfold chartLIntegral
    simp [ρ, hρ0]
  rw [tsum_eq_sum (s := s) hzero]
  unfold metricVolumeMeasureFrom
  rw [Measure.sum_apply_of_countable _ A, tsum_fintype, ← Finset.sum_attach s]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [withDensity_apply _ hA, ← lintegral_indicator hA]
  have hmeas : Measurable (fun z => ENNReal.ofReal (ρ i.1 z) * A.indicator 1 z) :=
    (ENNReal.continuous_ofReal.comp (ρ i.1).contMDiff.continuous).measurable.mul
      (measurable_const.indicator hA)
  rw [← chartMeasure_lintegral (pullbackRiemannianMetric g ι hsm hsp)
    (IsManifold.chart_mem_maximalAtlas i.1) hmeas]
  congr 1; funext z
  by_cases hz : z ∈ A <;> simp [ρ, hz]

/-- Every compact spacelike `2`-surface has finite induced area. -/
theorem inducedAreaMeasure_univ_lt_top {M : Type*} [TopologicalSpace M]
    [ChartedSpace V₄ M] [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S] [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    (ι : S → M) (hsm : ContMDiff I₂ I₄ ∞ ι)
    (hsp : ∀ (x : S) (u : TangentSpace I₂ x), u ≠ 0 →
      0 < g.form (ι x) (mfderiv I₂ I₄ ι x u) (mfderiv I₂ I₄ ι x u)) :
    inducedAreaMeasure g ι Set.univ < ⊤ := by
  rw [inducedAreaMeasure_eq_metricVolumeMeasure g ι hsm hsp]
  have := isFiniteMeasure_metricVolumeMeasure (pullbackRiemannianMetric g ι hsm hsp)
  exact measure_lt_top _ Set.univ

/-- Exact local chart formula for `inducedAreaMeasure` on any measurable subset `A ⊆ e.source` of a
maximal-atlas chart `e` on a `σ`-compact Hausdorff `2`-manifold `B`. -/
theorem inducedAreaMeasure_subset_chart {M : Type*} [TopologicalSpace M]
    [ChartedSpace V₄ M] [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M)
    {B : Type*} [TopologicalSpace B] [T2Space B] [SigmaCompactSpace B]
    [MeasurableSpace B] [BorelSpace B] [ChartedSpace V₂ B] [IsManifold I₂ ∞ B]
    (ι : B → M) (hsm : ContMDiff I₂ I₄ ∞ ι)
    (hsp : ∀ (x : B) (u : TangentSpace I₂ x), u ≠ 0 →
      0 < g.form (ι x) (mfderiv I₂ I₄ ι x u) (mfderiv I₂ I₄ ι x u))
    {e : OpenPartialHomeomorph B V₂} (he : e ∈ IsManifold.maximalAtlas I₂ ∞ B)
    {A : Set B} (hA : MeasurableSet A) (hsubA : A ⊆ e.source) :
    inducedAreaMeasure g ι A =
      ∫⁻ y in e '' A, ENNReal.ofReal (inducedChartAreaDensity g ι e y) ∂volume := by
  let gB := pullbackRiemannianMetric g ι hsm hsp
  let ρ := (SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I₂ B).choose
  have hsubρ : ∀ x : B, tsupport (ρ x) ⊆ (chartAt V₂ x).source :=
    (SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I₂ B).choose_spec
  have htsum : inducedAreaMeasure g ι A =
      ∑' x : B, chartLIntegral gB (chartAt V₂ x)
        (fun z => ENNReal.ofReal (ρ x z) * A.indicator 1 z) :=
    inducedAreaMeasure_apply_eq_tsum g ι hsm hsp hA
  rw [htsum]
  have hterm : ∀ x : B,
      chartLIntegral gB (chartAt V₂ x) (fun z => ENNReal.ofReal (ρ x z) * A.indicator 1 z) =
      chartLIntegral gB e (fun z => ENNReal.ofReal (ρ x z) * A.indicator 1 z) := by
    intro x
    refine chartLIntegral_eq_of_support_subset admissibleModel_boundaryless gB
      (IsManifold.chart_mem_maximalAtlas x) he
      (f := fun z => ENNReal.ofReal (ρ x z) * A.indicator 1 z) fun z hz => ?_
    have hρz : ρ x z ≠ 0 := by
      intro h0; exact hz (by simp [h0])
    have hzA : z ∈ A := by
      by_contra hnot; exact hz (by simp [hnot])
    exact ⟨hsubρ x (subset_tsupport _ hρz), hsubA hzA⟩
  simp_rw [hterm]
  have htarget : (e.extend I₂).target = e.target := by simp
  have hint_eq : ∀ x : B,
      chartLIntegral gB e (fun z => ENNReal.ofReal (ρ x z) * A.indicator 1 z) =
      ∫⁻ y in e.target,
        ENNReal.ofReal (chartVolumeDensity gB e y) *
          (ENNReal.ofReal (ρ x (e.symm y)) * A.indicator 1 (e.symm y)) ∂volume := fun _ => by
    unfold chartLIntegral
    rw [htarget]
    rfl
  simp_rw [hint_eq]
  let Active : Set B := {x : B | (Function.support (ρ x)).Nonempty}
  have hActive_count : Active.Countable := by
    have hcov : Active ⊆ ⋃ n : ℕ,
        {x : B | (Function.support (ρ x) ∩ compactCovering B n).Nonempty} := by
      intro x ⟨z, hz⟩
      have hz_cov : z ∈ ⋃ n : ℕ, compactCovering B n := by
        rw [iUnion_compactCovering]; exact Set.mem_univ z
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz_cov
      exact Set.mem_iUnion.mpr ⟨n, ⟨z, hz, hn⟩⟩
    refine Set.Countable.mono hcov (Set.countable_iUnion fun n => ?_)
    exact (ρ.locallyFinite.finite_nonempty_inter_compact (isCompact_compactCovering B n)).countable
  have : Countable Active := hActive_count.to_subtype
  have hmeas_t : MeasurableSet e.target := e.open_target.measurableSet
  have hfn_meas : ∀ x : Active,
      AEMeasurable (fun y => ENNReal.ofReal (chartVolumeDensity gB e y) *
        (ENNReal.ofReal (ρ x.1 (e.symm y)) * A.indicator 1 (e.symm y)))
        (volume.restrict e.target) := by
    intro x
    have hcd : ContinuousOn (chartVolumeDensity gB e) e.target :=
      htarget ▸ (chartVolumeDensity_contDiffOn gB he).continuousOn
    have h1 : AEMeasurable (fun y => ENNReal.ofReal (chartVolumeDensity gB e y))
        (volume.restrict e.target) :=
      (ENNReal.continuous_ofReal.comp_continuousOn hcd).aemeasurable hmeas_t
    have h2 : Measurable (fun z => ENNReal.ofReal (ρ x.1 z) * A.indicator 1 z) :=
      (ENNReal.continuous_ofReal.comp (ρ x.1).contMDiff.continuous).measurable.mul
        (measurable_const.indicator hA)
    exact h1.mul (h2.comp_aemeasurable (e.continuousOn_symm.aemeasurable hmeas_t))
  have htsum_act : (∑' x : B, ∫⁻ y in e.target,
      ENNReal.ofReal (chartVolumeDensity gB e y) *
        (ENNReal.ofReal (ρ x (e.symm y)) * A.indicator 1 (e.symm y)) ∂volume) =
    ∑' x : Active, ∫⁻ y in e.target,
      ENNReal.ofReal (chartVolumeDensity gB e y) *
        (ENNReal.ofReal (ρ x.1 (e.symm y)) * A.indicator 1 (e.symm y)) ∂volume := by
    refine (tsum_subtype_eq_of_support_subset ?_).symm
    intro x hx
    contrapose! hx
    have hρ0 : ∀ z : B, ρ x z = 0 := fun z => by
      by_contra hne; exact hx ⟨z, hne⟩
    simp [hρ0]
  rw [htsum_act, ← lintegral_tsum hfn_meas]
  have heq_img : e '' A = e.target ∩ e.symm ⁻¹' A := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨e.map_source (hsubA hz), ?_⟩
      change e.symm (e z) ∈ A
      rw [e.left_inv (hsubA hz)]
      exact hz
    · rintro ⟨hyt, hpre⟩
      exact ⟨e.symm y, hpre, e.right_inv hyt⟩
  have hmeas_img : MeasurableSet (e '' A) := measurableSet_image_chart e hA hsubA
  rw [← lintegral_indicator hmeas_t, ← lintegral_indicator hmeas_img]
  refine lintegral_congr fun y => ?_
  by_cases hyt : y ∈ e.target
  · have hsum_y : ∑' x : Active, ENNReal.ofReal (ρ x.1 (e.symm y)) = 1 := by
      have hact_y : ∑' x : Active, ENNReal.ofReal (ρ x.1 (e.symm y)) =
          ∑' x : B, ENNReal.ofReal (ρ x (e.symm y)) := by
        refine tsum_subtype_eq_of_support_subset
          (f := fun x : B => ENNReal.ofReal (ρ x (e.symm y))) ?_
        intro x hx
        have hne : ρ x (e.symm y) ≠ 0 := fun h0 => hx (by simp [h0])
        exact ⟨e.symm y, hne⟩
      rw [hact_y]
      have hfin_y : {x : B | ρ x (e.symm y) ≠ 0}.Finite := ρ.locallyFinite.point_finite (e.symm y)
      rw [tsum_eq_sum (s := hfin_y.toFinset) fun x hx => by
        have h0 : ρ x (e.symm y) = 0 := by
          by_contra hne; exact hx (hfin_y.mem_toFinset.mpr hne)
        simp [h0]]
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => ρ.nonneg x (e.symm y)]
      have hfs : ∑ x ∈ hfin_y.toFinset, ρ x (e.symm y) = ∑ᶠ x : B, ρ x (e.symm y) :=
        (finsum_eq_sum_of_support_subset _ fun x hx => hfin_y.mem_toFinset.mpr hx).symm
      rw [hfs, ρ.sum_eq_one (mem_univ _), ENNReal.ofReal_one]
    by_cases hyA : y ∈ e '' A
    · have hzA : e.symm y ∈ A := (heq_img ▸ hyA).2
      simp only [Set.indicator_of_mem hyt, Set.indicator_of_mem hyA, Set.indicator_of_mem hzA,
        Pi.one_apply, mul_one, ENNReal.tsum_mul_left, hsum_y]
      rw [chartVolumeDensity_pullback_eq g ι hsm hsp he hyt]
    · have hzA : e.symm y ∉ A := fun hz => hyA (heq_img.symm ▸ ⟨hyt, hz⟩)
      simp [Set.indicator_of_mem hyt, Set.indicator_of_notMem hyA, Set.indicator_of_notMem hzA]
  · have hyA : y ∉ e '' A := fun h => hyt (heq_img ▸ h).1
    simp [Set.indicator_of_notMem hyt, Set.indicator_of_notMem hyA]

/-- Every nonempty spacelike `2`-surface has strictly positive induced area. -/
theorem inducedAreaMeasure_univ_pos {M : Type*} [TopologicalSpace M]
    [ChartedSpace V₄ M] [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M)
    {B : Type*} [TopologicalSpace B] [T2Space B] [SigmaCompactSpace B] [Nonempty B]
    [MeasurableSpace B] [BorelSpace B] [ChartedSpace V₂ B] [IsManifold I₂ ∞ B]
    (ι : B → M) (hsm : ContMDiff I₂ I₄ ∞ ι)
    (hsp : ∀ (x : B) (u : TangentSpace I₂ x), u ≠ 0 →
      0 < g.form (ι x) (mfderiv I₂ I₄ ι x u) (mfderiv I₂ I₄ ι x u)) :
    0 < inducedAreaMeasure g ι Set.univ := by
  obtain ⟨x₀⟩ := ‹Nonempty B›
  let e := chartAt V₂ x₀
  have he : e ∈ IsManifold.maximalAtlas I₂ ∞ B := IsManifold.chart_mem_maximalAtlas x₀
  have hx₀ : e x₀ ∈ e.target := e.map_source (mem_chart_source V₂ x₀)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp e.open_target (e x₀) hx₀
  let K : Set V₂ := Metric.closedBall (e x₀) (r / 2)
  have hK_sub : K ⊆ e.target :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  let A : Set B := e.symm '' K
  have hK_comp : IsCompact K := isCompact_closedBall (e x₀) (r / 2)
  have hA_comp : IsCompact A := hK_comp.image_of_continuousOn (e.continuousOn_symm.mono hK_sub)
  have hA_meas : MeasurableSet A := hA_comp.isClosed.measurableSet
  have hA_src : A ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩; exact e.map_target (hK_sub hy)
  have heA : e '' A = K := by
    ext y; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [e.right_inv (hK_sub hz)]
    · intro hy; exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.right_inv (hK_sub hy)⟩
  calc 0 < ∫⁻ y in K, ENNReal.ofReal (inducedChartAreaDensity g ι e y) ∂volume := by
        have hK_ext : K ⊆ (e.extend I₂).target := fun y hy =>
          (mem_extend_I2_target e).mpr (hK_sub hy)
        have hcont : ContinuousOn (inducedChartAreaDensity g ι e) K := by
          have h := (chartVolumeDensity_contDiffOn (pullbackRiemannianMetric g ι hsm hsp) he).continuousOn.mono hK_ext
          exact h.congr fun y hy => (chartVolumeDensity_pullback_eq g ι hsm hsp he (hK_sub hy)).symm
        obtain ⟨y_min, hy_min, hmin⟩ := hK_comp.exists_isMinOn
          ⟨e x₀, Metric.mem_closedBall_self (half_pos hr_pos).le⟩ hcont
        have hd_pos : 0 < inducedChartAreaDensity g ι e y_min := by
          rw [← chartVolumeDensity_pullback_eq g ι hsm hsp he (hK_sub hy_min)]
          exact chartVolumeDensity_pos (pullbackRiemannianMetric g ι hsm hsp) he (hK_ext hy_min)
        have hvol_pos : 0 < volume K :=
          lt_of_lt_of_le (Metric.measure_ball_pos volume (e x₀) (half_pos hr_pos))
            (measure_mono Metric.ball_subset_closedBall)
        calc 0 < ENNReal.ofReal (inducedChartAreaDensity g ι e y_min) * volume K :=
              ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hd_pos).ne' hvol_pos.ne'
          _ = ∫⁻ _ in K, ENNReal.ofReal (inducedChartAreaDensity g ι e y_min) ∂volume := by
              rw [setLIntegral_const]
          _ ≤ ∫⁻ y in K, ENNReal.ofReal (inducedChartAreaDensity g ι e y) ∂volume :=
              setLIntegral_mono' measurableSet_closedBall fun y hy =>
                ENNReal.ofReal_le_ofReal (hmin hy)
    _ = inducedAreaMeasure g ι A := by
        rw [inducedAreaMeasure_subset_chart g ι hsm hsp he hA_meas hA_src, heA]
    _ ≤ inducedAreaMeasure g ι Set.univ := measure_mono (subset_univ A)

/-! ### 3. Weighted Non-Injective `ℝ²` and `2`-Manifold Area Jacobian Inequality -/

/-- The `2 × 2` Lorentzian Gram determinant `g(X₁, X₁) g(X₂, X₂) - g(X₁, X₂)²` of two tangent
vectors at `p ∈ M`. -/
def gramDet2 {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (p : M) (X₁ X₂ : TangentSpace I₄ p) : ℝ :=
  g.form p X₁ X₁ * g.form p X₂ X₂ - (g.form p X₁ X₂) ^ 2

lemma det_matrix_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 :=
  Matrix.det_fin_two A

lemma inducedChartGram_det_eq_gramDet2 {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
    [IsManifold I₄ ∞ M] (g : LorentzianMetric I₄ M)
    {B : Type*} [TopologicalSpace B] [ChartedSpace V₂ B]
    (ι : B → M) (e : OpenPartialHomeomorph B V₂) (y : V₂) :
    (inducedChartGram g ι e y).det =
      gramDet2 g (ι (e.symm y))
        (mfderiv I₂ I₄ ι (e.symm y) (AtlasChart.field e (axes2 0) (e.symm y)))
        (mfderiv I₂ I₄ ι (e.symm y) (AtlasChart.field e (axes2 1) (e.symm y))) := by
  rw [det_matrix_fin2]
  simp only [inducedChartGram, gramDet2]
  have hsym := g.symmetric (ι (e.symm y))
    (mfderiv I₂ I₄ ι (e.symm y) (AtlasChart.field e (axes2 1) (e.symm y)))
    (mfderiv I₂ I₄ ι (e.symm y) (AtlasChart.field e (axes2 0) (e.symm y)))
  rw [hsym, sq]

lemma gramDet2_linear_comb {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (p : M) (E₀ E₁ : TangentSpace I₄ p)
    (a₀₀ a₁₀ a₀₁ a₁₁ : ℝ) :
    gramDet2 g p (a₀₀ • E₀ + a₁₀ • E₁) (a₀₁ • E₀ + a₁₁ • E₁) =
      (a₀₀ * a₁₁ - a₀₁ * a₁₀) ^ 2 * gramDet2 g p E₀ E₁ := by
  unfold gramDet2
  have hs : g.form p E₁ E₀ = g.form p E₀ E₁ := g.symmetric p E₁ E₀
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hs]
  ring

/-- Weighted non-injective Jacobian inequality on `V₂ = ℝ²`: for any measurable `s ⊆ V₂`, any map
`f : V₂ → V₂` differentiable within `s` with derivative `f'`, any measurable subset
`M_sub ⊆ f '' s`, and any measurable nonnegative weight `w : V₂ → ℝ≥0∞`,
`∫⁻ y in M_sub, w y ∂volume ≤ ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * w (f x) ∂volume`. -/
theorem setLIntegral_le_of_image_fderivWithin
    {s M_sub : Set V₂} (hs : MeasurableSet s)
    {f : V₂ → V₂} {f' : V₂ → V₂ →L[ℝ] V₂}
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hsub : M_sub ⊆ f '' s)
    {w : V₂ → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ y in M_sub, w y ∂volume ≤
      ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * w (f x) ∂volume := by
  classical
  let u : V₂ → V₂ := Set.piecewise s f 0
  have hu_eq : Set.EqOn u f s := Set.piecewise_eqOn s f 0
  have hu_cont : ContinuousOn f s := fun x hx => (hf' x hx).differentiableWithinAt.continuousWithinAt
  have hu_meas : Measurable u := hu_cont.measurable_piecewise continuous_zero.continuousOn hs
  have hu' : ∀ x ∈ s, HasFDerivWithinAt u (f' x) s x := fun x hx =>
    (hf' x hx).congr (fun y hy => hu_eq hy) (hu_eq hx)
  have hsub_u : M_sub ⊆ u '' s := by rwa [hu_eq.image_eq]
  have hdet_aem : AEMeasurable (fun x => ENNReal.ofReal |(f' x).det|) (volume.restrict s) :=
    aemeasurable_ofReal_abs_det_fderivWithin volume hs hu'
  let ν : Measure V₂ :=
    Measure.map u ((volume.restrict s).withDensity fun x => ENNReal.ofReal |(f' x).det|)
  have hle_meas : volume.restrict M_sub ≤ ν := by
    rw [Measure.le_iff]
    intro t ht
    rw [Measure.restrict_apply ht,
      Measure.map_apply hu_meas ht,
      withDensity_apply _ (hu_meas ht),
      Measure.restrict_restrict (hu_meas ht),
      Set.inter_comm (u ⁻¹' t) s]
    have himg_sub : t ∩ M_sub ⊆ u '' (s ∩ u ⁻¹' t) := by
      rintro y ⟨hyt, hyM⟩
      obtain ⟨x, hxs, rfl⟩ := hsub_u hyM
      exact ⟨x, ⟨hxs, hyt⟩, rfl⟩
    calc volume (t ∩ M_sub)
        ≤ volume (u '' (s ∩ u ⁻¹' t)) := measure_mono himg_sub
      _ ≤ ∫⁻ x in s ∩ u ⁻¹' t, ENNReal.ofReal |(f' x).det| ∂volume :=
          addHaar_image_le_lintegral_abs_det_fderiv volume (hs.inter (hu_meas ht))
            fun x hx => (hu' x hx.1).mono inter_subset_left
  calc ∫⁻ y in M_sub, w y ∂volume
      ≤ ∫⁻ y, w y ∂ν := MeasureTheory.lintegral_mono' hle_meas le_rfl
    _ = ∫⁻ x, w (u x) ∂((volume.restrict s).withDensity fun x => ENNReal.ofReal |(f' x).det|) :=
        lintegral_map hw hu_meas
    _ = ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * w (u x) ∂volume :=
        lintegral_withDensity_eq_lintegral_mul₀ hdet_aem (hw.comp hu_meas).aemeasurable
    _ = ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * w (f x) ∂volume :=
        setLIntegral_congr_fun hs fun x hx => by rw [hu_eq hx]

lemma clm_det_fin2 (L : V₂ →L[ℝ] V₂) :
    L.det = (L (axes2 0)) 0 * (L (axes2 1)) 1 - (L (axes2 1)) 0 * (L (axes2 0)) 1 := by
  have hdet : L.det = (LinearMap.toMatrix axes2 axes2 L.toLinearMap).det :=
    (LinearMap.det_toMatrix axes2 L.toLinearMap).symm
  rw [hdet, det_matrix_fin2]
  have hcoeff : ∀ (v : V₂) (a : Fin 2), axes2.repr v a = v a := by
    intro v a
    change (EuclideanSpace.basisFun (Fin 2) ℝ).repr v a = v a
    simp
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hcoeff]

lemma v2_expand_axes2 (v : V₂) :
    v = v 0 • axes2 0 + v 1 • axes2 1 := by
  ext i
  fin_cases i <;> simp [axes2, EuclideanSpace.basisFun_apply]

/-- Chart-localized Riemannian `2`-area non-expansion: if `f : B₁ → B₂` is smooth on an open set
`U₁ ⊆ e₁.source` with `f '' U₁ ⊆ e₂.source`, `E ⊆ U₁` is measurable, `H ⊆ f '' E` is measurable,
and `df` does not increase `gramDet2` at any `x ∈ E`, then
`inducedAreaMeasure g ι₂ H ≤ inducedAreaMeasure g ι₁ E`. -/
theorem inducedAreaMeasure_le_of_chart_patch
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M)
    {B₁ : Type*} [TopologicalSpace B₁] [T2Space B₁] [SigmaCompactSpace B₁]
    [MeasurableSpace B₁] [BorelSpace B₁] [ChartedSpace V₂ B₁] [IsManifold I₂ ∞ B₁]
    (ι₁ : B₁ → M) (hsm₁ : ContMDiff I₂ I₄ ∞ ι₁)
    (hsp₁ : ∀ (x : B₁) (u : TangentSpace I₂ x), u ≠ 0 →
      0 < g.form (ι₁ x) (mfderiv I₂ I₄ ι₁ x u) (mfderiv I₂ I₄ ι₁ x u))
    {B₂ : Type*} [TopologicalSpace B₂] [T2Space B₂] [SigmaCompactSpace B₂]
    [MeasurableSpace B₂] [BorelSpace B₂] [ChartedSpace V₂ B₂] [IsManifold I₂ ∞ B₂]
    (ι₂ : B₂ → M) (hsm₂ : ContMDiff I₂ I₄ ∞ ι₂)
    (hsp₂ : ∀ (x : B₂) (u : TangentSpace I₂ x), u ≠ 0 →
      0 < g.form (ι₂ x) (mfderiv I₂ I₄ ι₂ x u) (mfderiv I₂ I₄ ι₂ x u))
    {e₁ : OpenPartialHomeomorph B₁ V₂} (he₁ : e₁ ∈ IsManifold.maximalAtlas I₂ ∞ B₁)
    {e₂ : OpenPartialHomeomorph B₂ V₂} (he₂ : e₂ ∈ IsManifold.maximalAtlas I₂ ∞ B₂)
    {U₁ E : Set B₁} {H : Set B₂} {f : B₁ → B₂}
    (hU₁ : IsOpen U₁) (hU₁_src : U₁ ⊆ e₁.source) (hf_src : MapsTo f U₁ e₂.source)
    (hf_sm : ContMDiffOn I₂ I₂ ∞ f U₁)
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ U₁)
    (hH_meas : MeasurableSet H) (hH_sub : H ⊆ f '' E)
    (hjac : ∀ x ∈ E, ∀ u₀ u₁ : TangentSpace I₂ x,
      gramDet2 g (ι₂ (f x))
        (mfderiv I₂ I₄ ι₂ (f x) (mfderiv I₂ I₂ f x u₀))
        (mfderiv I₂ I₄ ι₂ (f x) (mfderiv I₂ I₂ f x u₁)) ≤
      gramDet2 g (ι₁ x) (mfderiv I₂ I₄ ι₁ x u₀) (mfderiv I₂ I₄ ι₁ x u₁)) :
    inducedAreaMeasure g ι₂ H ≤ inducedAreaMeasure g ι₁ E := by
  classical
  have hE_src : E ⊆ e₁.source := hE_sub.trans hU₁_src
  have hH_src : H ⊆ e₂.source := by
    intro z hz
    obtain ⟨x, hxE, rfl⟩ := hH_sub hz
    exact hf_src (hE_sub hxE)
  rw [inducedAreaMeasure_subset_chart g ι₂ hsm₂ hsp₂ he₂ hH_meas hH_src,
    inducedAreaMeasure_subset_chart g ι₁ hsm₁ hsp₁ he₁ hE_meas hE_src]
  let V_open : Set V₂ := e₁.target ∩ e₁.symm ⁻¹' U₁
  let s : Set V₂ := e₁ '' E
  have hs_eq : s = e₁.target ∩ e₁.symm ⁻¹' E := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e₁.map_source (hE_src hx), ?_⟩
      change e₁.symm (e₁ x) ∈ E
      rw [e₁.left_inv (hE_src hx)]
      exact hx
    · rintro ⟨hyt, hx⟩
      exact ⟨e₁.symm y, hx, e₁.right_inv hyt⟩
  have hs_meas : MeasurableSet s := measurableSet_image_chart e₁ hE_meas hE_src
  have hs_sub_V : s ⊆ V_open := by
    rw [hs_eq]
    exact fun y ⟨hyt, hyE⟩ => ⟨hyt, hE_sub hyE⟩
  let M_sub : Set V₂ := e₂ '' H
  have hM_eq : M_sub = e₂.target ∩ e₂.symm ⁻¹' H := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨e₂.map_source (hH_src hz), ?_⟩
      change e₂.symm (e₂ z) ∈ H
      rw [e₂.left_inv (hH_src hz)]
      exact hz
    · rintro ⟨hyt, hz⟩
      exact ⟨e₂.symm y, hz, e₂.right_inv hyt⟩
  have hM_meas : MeasurableSet M_sub := measurableSet_image_chart e₂ hH_meas hH_src
  let F : V₂ → V₂ := fun y => e₂ (f (e₁.symm y))
  have hF_diff : ∀ y ∈ V_open, DifferentiableAt ℝ F y := by
    intro y ⟨hyt, hxU⟩
    have hfx_src : f (e₁.symm y) ∈ e₂.source := hf_src hxU
    have h1 : ContMDiffAt I₂ I₂ ∞ e₁.symm y := contMDiffAt_symm_of_mem_maximalAtlas he₁ hyt
    have h2 : ContMDiffAt I₂ I₂ ∞ f (e₁.symm y) := hf_sm.contMDiffAt (hU₁.mem_nhds hxU)
    have h3 : ContMDiffAt I₂ I₂ ∞ e₂ (f (e₁.symm y)) := contMDiffAt_of_mem_maximalAtlas he₂ hfx_src
    exact ((h3.comp (e₁.symm y) h2).comp y h1).contDiffAt.differentiableAt (by simp)
  have hF_within : ∀ y ∈ s, HasFDerivWithinAt F (fderiv ℝ F y) s y :=
    fun y hy => (hF_diff y (hs_sub_V hy)).hasFDerivAt.hasFDerivWithinAt
  have hM_sub_F : M_sub ⊆ F '' s := by
    rintro _ ⟨z, hzH, rfl⟩
    obtain ⟨x, hxE, rfl⟩ := hH_sub hzH
    refine ⟨e₁ x, ⟨x, hxE, rfl⟩, ?_⟩
    dsimp [F]
    rw [e₁.left_inv (hE_src hxE)]
  let w : V₂ → ℝ≥0∞ :=
    Set.piecewise e₂.target (fun z => ENNReal.ofReal (inducedChartAreaDensity g ι₂ e₂ z)) 0
  have hw_meas : Measurable w := by
    have htarget2 : (e₂.extend I₂).target = e₂.target := by simp
    have hcd2 : ContinuousOn (chartVolumeDensity (pullbackRiemannianMetric g ι₂ hsm₂ hsp₂) e₂) e₂.target :=
      htarget2 ▸ (chartVolumeDensity_contDiffOn (pullbackRiemannianMetric g ι₂ hsm₂ hsp₂) he₂).continuousOn
    have hcont : ContinuousOn (fun z => ENNReal.ofReal (inducedChartAreaDensity g ι₂ e₂ z)) e₂.target :=
      (ENNReal.continuous_ofReal.comp_continuousOn hcd2).congr fun z hz => by
        dsimp [Function.comp]
        rw [chartVolumeDensity_pullback_eq g ι₂ hsm₂ hsp₂ he₂ hz]
    exact hcont.measurable_piecewise continuous_zero.continuousOn e₂.open_target.measurableSet
  have hM_int_eq : ∫⁻ z in M_sub, ENNReal.ofReal (inducedChartAreaDensity g ι₂ e₂ z) ∂volume =
      ∫⁻ z in M_sub, w z ∂volume := by
    refine setLIntegral_congr_fun hM_meas fun z hz => ?_
    have hzt : z ∈ e₂.target := (hM_eq ▸ hz).1
    exact (Set.piecewise_eq_of_mem e₂.target
      (fun z => ENNReal.ofReal (inducedChartAreaDensity g ι₂ e₂ z)) 0 hzt).symm
  rw [hM_int_eq]
  calc ∫⁻ z in M_sub, w z ∂volume
      ≤ ∫⁻ y in s, ENNReal.ofReal |(fderiv ℝ F y).det| * w (F y) ∂volume :=
        setLIntegral_le_of_image_fderivWithin hs_meas hF_within hM_sub_F hw_meas
    _ ≤ ∫⁻ y in s, ENNReal.ofReal (inducedChartAreaDensity g ι₁ e₁ y) ∂volume := by
        refine setLIntegral_mono' hs_meas fun y hy => ?_
        obtain ⟨hyt, hxE⟩ := hs_eq ▸ hy
        let x := e₁.symm y
        have hxU : x ∈ U₁ := hE_sub hxE
        have hfx_src : f x ∈ e₂.source := hf_src hxU
        have hFy_t : F y ∈ e₂.target := e₂.map_source hfx_src
        have hw_Fy : w (F y) = ENNReal.ofReal (inducedChartAreaDensity g ι₂ e₂ (F y)) :=
          Set.piecewise_eq_of_mem e₂.target
            (fun z => ENNReal.ofReal (inducedChartAreaDensity g ι₂ e₂ z)) 0 hFy_t
        rw [hw_Fy, ← ENNReal.ofReal_mul (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hfx_eq : e₂.symm (F y) = f x := e₂.left_inv hfx_src
        let L := fderiv ℝ F y
        have hpush : ∀ a : Fin 2,
            mfderiv I₂ I₂ f x (AtlasChart.field e₁ (axes2 a) x) =
              (L (axes2 a)) 0 • AtlasChart.field e₂ (axes2 0) (f x) +
              (L (axes2 a)) 1 • AtlasChart.field e₂ (axes2 1) (f x) := by
          intro a
          have h1 : ContMDiffAt I₂ I₂ ∞ e₁.symm y := contMDiffAt_symm_of_mem_maximalAtlas he₁ hyt
          have h2 : ContMDiffAt I₂ I₂ ∞ f x := hf_sm.contMDiffAt (hU₁.mem_nhds hxU)
          have h3 : ContMDiffAt I₂ I₂ ∞ e₂ (f x) := contMDiffAt_of_mem_maximalAtlas he₂ hfx_src
          have hL_eq : L (axes2 a) =
              mfderiv I₂ I₂ e₂ (f x) (mfderiv I₂ I₂ f x (AtlasChart.field e₁ (axes2 a) x)) := by
            have hc1 := mfderiv_comp_apply (I := I₂) (I' := I₂) (I'' := I₂)
              (g := (e₂ : B₂ → V₂)) (f := f ∘ (e₁.symm : V₂ → B₁)) y
              (h3.mdifferentiableAt (by simp))
              ((h2.comp y h1).mdifferentiableAt (by simp)) (axes2 a)
            have hc2 := mfderiv_comp_apply (I := I₂) (I' := I₂) (I'' := I₂)
              (g := f) (f := (e₁.symm : V₂ → B₁)) y
              (h2.mdifferentiableAt (by simp))
              (h1.mdifferentiableAt (by simp)) (axes2 a)
            rw [mfderiv_eq_fderiv] at hc1
            change fderiv ℝ F y (axes2 a) = _ at hc1
            rw [hc1, hc2, ← AtlasChart.field_eq_inverse_derivative e₁ he₁ hyt (axes2 a)]
            rfl
          apply (AtlasChart.deriv_invertible e₂ he₂ hfx_src).injective
          rw [← hL_eq, map_add, map_smul, map_smul,
            AtlasChart.push_field e₂ he₂ (axes2 0) hfx_src,
            AtlasChart.push_field e₂ he₂ (axes2 1) hfx_src]
          exact v2_expand_axes2 (L (axes2 a))
        let E₀ := mfderiv I₂ I₄ ι₂ (f x) (AtlasChart.field e₂ (axes2 0) (f x))
        let E₁ := mfderiv I₂ I₄ ι₂ (f x) (AtlasChart.field e₂ (axes2 1) (f x))
        have hdet2_Fy : (inducedChartGram g ι₂ e₂ (F y)).det = gramDet2 g (ι₂ (f x)) E₀ E₁ := by
          rw [inducedChartGram_det_eq_gramDet2, hfx_eq]
        have hdet1_y : (inducedChartGram g ι₁ e₁ y).det =
            gramDet2 g (ι₁ x)
              (mfderiv I₂ I₄ ι₁ x (AtlasChart.field e₁ (axes2 0) x))
              (mfderiv I₂ I₄ ι₁ x (AtlasChart.field e₁ (axes2 1) x)) := by
          rw [inducedChartGram_det_eq_gramDet2]
        have hineq := hjac x hxE (AtlasChart.field e₁ (axes2 0) x) (AtlasChart.field e₁ (axes2 1) x)
        rw [hpush 0, hpush 1, map_add, map_add, map_smul, map_smul, map_smul, map_smul] at hineq
        change gramDet2 g (ι₂ (f x))
          ((L (axes2 0)) 0 • E₀ + (L (axes2 0)) 1 • E₁)
          ((L (axes2 1)) 0 • E₀ + (L (axes2 1)) 1 • E₁) ≤ _ at hineq
        rw [gramDet2_linear_comb, ← clm_det_fin2 L, ← hdet2_Fy, ← hdet1_y] at hineq
        have hFy_ext : F y ∈ (e₂.extend I₂).target := (mem_extend_I2_target e₂).mpr hFy_t
        have hy_ext : y ∈ (e₁.extend I₂).target := (mem_extend_I2_target e₁).mpr hyt
        have hpos2 : 0 ≤ (inducedChartGram g ι₂ e₂ (F y)).det := by
          rw [← chartGram_pullback_eq g ι₂ hsm₂ hsp₂ he₂ hFy_t]
          exact (chartGram_posDef_of_positive (pullbackRiemannianMetric g ι₂ hsm₂ hsp₂)
            hsp₂ he₂ hFy_ext).det_pos.le
        have hpos1 : 0 ≤ (inducedChartGram g ι₁ e₁ y).det := by
          rw [← chartGram_pullback_eq g ι₁ hsm₁ hsp₁ he₁ hyt]
          exact (chartGram_posDef_of_positive (pullbackRiemannianMetric g ι₁ hsm₁ hsp₁)
            hsp₁ he₁ hy_ext).det_pos.le
        unfold inducedChartAreaDensity
        rw [abs_of_nonneg hpos2, abs_of_nonneg hpos1, ← Real.sqrt_sq (abs_nonneg L.det),
          ← Real.sqrt_mul (sq_nonneg |L.det|), sq_abs]
        exact Real.sqrt_le_sqrt hineq

/-- Global `2`-manifold single-patch area non-expansion on a compact subset `K ⊆ U`: if `f : B₁ → B₂`
is smooth on an open set `U ⊆ B₁` (`[SecondCountableTopology B₁]`) and does not increase `gramDet2`
on a compact subset `K ⊆ U`, then `inducedAreaMeasure g ι₂ (f '' K) ≤ inducedAreaMeasure g ι₁ K`. -/
theorem inducedAreaMeasure_image_compact_le
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M)
    {B₁ : Type*} [TopologicalSpace B₁] [T2Space B₁] [SecondCountableTopology B₁]
    [SigmaCompactSpace B₁] [MeasurableSpace B₁] [BorelSpace B₁]
    [ChartedSpace V₂ B₁] [IsManifold I₂ ∞ B₁]
    (ι₁ : B₁ → M) (hsm₁ : ContMDiff I₂ I₄ ∞ ι₁)
    (hsp₁ : ∀ (x : B₁) (u : TangentSpace I₂ x), u ≠ 0 →
      0 < g.form (ι₁ x) (mfderiv I₂ I₄ ι₁ x u) (mfderiv I₂ I₄ ι₁ x u))
    {B₂ : Type*} [TopologicalSpace B₂] [T2Space B₂] [SigmaCompactSpace B₂]
    [MeasurableSpace B₂] [BorelSpace B₂] [ChartedSpace V₂ B₂] [IsManifold I₂ ∞ B₂]
    (ι₂ : B₂ → M) (hsm₂ : ContMDiff I₂ I₄ ∞ ι₂)
    (hsp₂ : ∀ (x : B₂) (u : TangentSpace I₂ x), u ≠ 0 →
      0 < g.form (ι₂ x) (mfderiv I₂ I₄ ι₂ x u) (mfderiv I₂ I₄ ι₂ x u))
    {U K : Set B₁} {f : B₁ → B₂}
    (hU : IsOpen U) (hf_sm : ContMDiffOn I₂ I₂ ∞ f U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hjac : ∀ x ∈ K, ∀ u₀ u₁ : TangentSpace I₂ x,
      gramDet2 g (ι₂ (f x))
        (mfderiv I₂ I₄ ι₂ (f x) (mfderiv I₂ I₂ f x u₀))
        (mfderiv I₂ I₄ ι₂ (f x) (mfderiv I₂ I₂ f x u₁)) ≤
      gramDet2 g (ι₁ x) (mfderiv I₂ I₄ ι₁ x u₀) (mfderiv I₂ I₄ ι₁ x u₁)) :
    inducedAreaMeasure g ι₂ (f '' K) ≤ inducedAreaMeasure g ι₁ K := by
  classical
  -- For each `x ∈ K`, pick an open neighborhood `W x ⊆ U ∩ (chartAt V₂ x).source` mapped into `(chartAt V₂ (f x)).source`
  let W : B₁ → Set B₁ := fun x =>
    U ∩ (chartAt V₂ x).source ∩ {z : B₁ | f z ∈ (chartAt V₂ (f x)).source}
  have hW_open : ∀ x : B₁, IsOpen (W x) := by
    intro x
    have hcont : ContinuousOn f U := hf_sm.continuousOn
    have hpre : IsOpen (U ∩ {z : B₁ | f z ∈ (chartAt V₂ (f x)).source}) :=
      hcont.isOpen_inter_preimage hU (chartAt V₂ (f x)).open_source
    have heq : W x = (U ∩ {z : B₁ | f z ∈ (chartAt V₂ (f x)).source}) ∩ (chartAt V₂ x).source := by
      ext z
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [heq]
    exact hpre.inter (chartAt V₂ x).open_source
  have hW_mem : ∀ x ∈ K, x ∈ W x := fun x hx =>
    ⟨⟨hKU hx, mem_chart_source V₂ x⟩, mem_chart_source V₂ (f x)⟩
  obtain ⟨t, ht_cover⟩ := hK.elim_finite_subcover W hW_open fun x hx =>
    Set.mem_iUnion.mpr ⟨x, hW_mem x hx⟩
  let m := t.card
  let eqv : Fin m ≃ t := (Finset.equivFin t).symm
  let x_pt : Fin m → B₁ := fun i => (eqv i).1
  let E : Fin m → Set B₁ := fun i =>
    (K ∩ W (x_pt i)) \ ⋃ j : {j : Fin m // j < i}, W (x_pt j.1)
  have hE_meas : ∀ i : Fin m, MeasurableSet (E i) := by
    intro i
    refine (hK.isClosed.measurableSet.inter (hW_open (x_pt i)).measurableSet).diff ?_
    exact MeasurableSet.iUnion fun j => (hW_open (x_pt j.1)).measurableSet
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    intro i₁ i₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · intro z hz₁ hz₂
      exact hz₂.2 (Set.mem_iUnion.mpr ⟨⟨i₁, hlt⟩, hz₁.1.2⟩)
    · exact False.elim (hne rfl)
    · intro z hz₁ hz₂
      exact hz₁.2 (Set.mem_iUnion.mpr ⟨⟨i₂, hgt⟩, hz₂.1.2⟩)
  have hE_union : (⋃ i : Fin m, E i) = K := by
    ext z; constructor
    · intro hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      exact hi.1.1
    · intro hzK
      have hcov := ht_cover hzK
      rw [Set.mem_iUnion₂] at hcov
      obtain ⟨p, hp_t, hzp⟩ := hcov
      let S_hit : Finset (Fin m) := Finset.univ.filter fun i => z ∈ W (x_pt i)
      have hS_ne : S_hit.Nonempty := by
        refine ⟨eqv.symm ⟨p, hp_t⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        dsimp [x_pt]; rw [Equiv.apply_symm_apply]; exact hzp
      let i₀ := S_hit.min' hS_ne
      have hi₀_W : z ∈ W (x_pt i₀) := (Finset.mem_filter.mp (Finset.min'_mem S_hit hS_ne)).2
      refine Set.mem_iUnion.mpr ⟨i₀, ⟨⟨hzK, hi₀_W⟩, ?_⟩⟩
      intro hprev
      obtain ⟨⟨j, hj_lt⟩, hzj⟩ := Set.mem_iUnion.mp hprev
      exact not_le_of_gt hj_lt (Finset.min'_le S_hit j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzj⟩))
  -- Cover `f '' K` by measurable subsets `H i ⊆ f '' (E i)` via disjointified compact closures?
  -- Wait: `E i` itself is a difference `Compact \ Open`? NO! Look: `K ∩ (⋃_{j < i} W_j)ᶜ` is CLOSED in `K`,
  -- while `W (x_pt i)` is OPEN, so in a `T2Space` / metric chart, `W (x_pt i)` is an `F_σ` (countable union of closed sets)!
  -- Therefore `E i` is a countable union of COMPACT sets `Q i r`, so `f '' (E i) = ⋃ r, f '' (Q i r)` IS MEASURABLE!
  have hW_fsigma : ∀ i : Fin m, ∃ C : ℕ → Set B₁,
      (∀ r, IsClosed (C r)) ∧ Monotone C ∧ (⋃ r, C r) = W (x_pt i) := by
    intro i
    let e := chartAt V₂ (x_pt i)
    let V_i : Set V₂ := e '' W (x_pt i)
    have hW_src : W (x_pt i) ⊆ e.source := fun z hz => hz.1.2
    have hV_eq : V_i = e.target ∩ e.symm ⁻¹' W (x_pt i) := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨e.map_source (hW_src hz), ?_⟩
        change e.symm (e z) ∈ W (x_pt i)
        rw [e.left_inv (hW_src hz)]
        exact hz
      · rintro ⟨hyt, hz⟩
        exact ⟨e.symm y, hz, e.right_inv hyt⟩
    have hV_open : IsOpen V_i := by
      rw [hV_eq]
      exact e.continuousOn_symm.isOpen_inter_preimage e.open_target (hW_open (x_pt i))
    let F_r : ℕ → Set V₂ := fun r =>
      if V_iᶜ.Nonempty then
        Metric.closedBall (0 : V₂) r ∩ {y : V₂ | ((r : ℝ) + 1)⁻¹ ≤ Metric.infDist y V_iᶜ}
      else
        Metric.closedBall (0 : V₂) r
    have hF_comp : ∀ r : ℕ, IsCompact (F_r r) := by
      intro r
      dsimp only [F_r]
      split_ifs with hne
      · exact (isCompact_closedBall (0 : V₂) r).inter_right
          (isClosed_le continuous_const (Metric.continuous_infDist_pt V_iᶜ))
      · exact isCompact_closedBall (0 : V₂) r
    have hF_sub : ∀ r : ℕ, F_r r ⊆ V_i := by
      intro r y hy
      dsimp only [F_r] at hy
      split_ifs at hy with hne
      · have hpos : 0 < Metric.infDist y V_iᶜ :=
          lt_of_lt_of_le (by positivity) hy.2
        have hnot : y ∉ closure V_iᶜ :=
          (Metric.infDist_pos_iff_notMem_closure hne).mpr hpos
        rw [hV_open.isClosed_compl.closure_eq] at hnot
        exact Set.notMem_compl_iff.mp hnot
      · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
        rw [hne]; trivial
    have hF_mono : Monotone F_r := by
      intro r₁ r₂ hr y hy
      have hr_cast : (r₁ : ℝ) ≤ (r₂ : ℝ) := Nat.cast_le.mpr hr
      dsimp only [F_r] at hy ⊢
      split_ifs at hy ⊢ with hne
      · refine ⟨Metric.closedBall_subset_closedBall hr_cast hy.1, ?_⟩
        exact le_trans (inv_anti₀ (by positivity : (0 : ℝ) < (r₁ : ℝ) + 1) (by linarith)) hy.2
      · exact Metric.closedBall_subset_closedBall hr_cast hy
    have hF_union : (⋃ r : ℕ, F_r r) = V_i := by
      ext y; constructor
      · intro hy; obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hy; exact hF_sub r hr
      · intro hyV
        dsimp only [F_r]
        by_cases hne : V_iᶜ.Nonempty
        · have hnot : y ∉ closure V_iᶜ := by
            rw [hV_open.isClosed_compl.closure_eq]; exact fun hc => hc hyV
          have hpos : 0 < Metric.infDist y V_iᶜ :=
            (Metric.infDist_pos_iff_notMem_closure hne).mp hnot
          obtain ⟨r₁, hr₁⟩ := exists_nat_ge ‖y‖
          obtain ⟨r₂, hr₂⟩ := exists_nat_gt (Metric.infDist y V_iᶜ)⁻¹
          let r := max r₁ r₂
          refine Set.mem_iUnion.mpr ⟨r, ?_⟩
          simp only [hne, ↓reduceIte]
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_closedBall, dist_zero_right]
            exact le_trans hr₁ (Nat.cast_le.mpr (le_max_left r₁ r₂))
          · have hlt : (Metric.infDist y V_iᶜ)⁻¹ < (r : ℝ) + 1 := by
              have h1 : (r₂ : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (le_max_right r₁ r₂)
              linarith
            exact (inv_le_comm₀ (by positivity) hpos).mpr hlt.le
        · obtain ⟨r, hr⟩ := exists_nat_ge ‖y‖
          refine Set.mem_iUnion.mpr ⟨r, ?_⟩
          simp only [hne, ↓reduceIte, Metric.mem_closedBall, dist_zero_right]
          exact hr
    refine ⟨fun r => e.symm '' F_r r, ?_, ?_, ?_⟩
    · intro r
      have hsub_t : F_r r ⊆ e.target := fun y hy => (hV_eq ▸ hF_sub r hy).1
      exact ((hF_comp r).image_of_continuousOn (e.continuousOn_symm.mono hsub_t)).isClosed
    · intro r₁ r₂ hr
      exact Set.image_mono (hF_mono hr)
    · rw [← Set.image_iUnion, hF_union]
      ext z; constructor
      · rintro ⟨y, hyV, rfl⟩
        exact (hV_eq ▸ hyV).2
      · intro hzW
        exact ⟨e z, ⟨z, hzW, rfl⟩, e.left_inv (hW_src hzW)⟩
  calc inducedAreaMeasure g ι₂ (f '' K)
      = inducedAreaMeasure g ι₂ (⋃ i : Fin m, f '' E i) := by
          rw [← Set.image_iUnion, hE_union]
    _ ≤ ∑ i : Fin m, inducedAreaMeasure g ι₂ (f '' E i) :=
          measure_iUnion_fintype_le _ _
    _ ≤ ∑ i : Fin m, inducedAreaMeasure g ι₁ (E i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          obtain ⟨C, hC_closed, _, hC_union⟩ := hW_fsigma i
          let Q : ℕ → Set B₁ := fun r =>
            (K ∩ C r) \ ⋃ j : {j : Fin m // j < i}, W (x_pt j.1)
          have hQ_comp : ∀ r : ℕ, IsCompact (Q r) := by
            intro r
            have hcl : IsClosed (C r \ ⋃ j : {j : Fin m // j < i}, W (x_pt j.1)) :=
              (hC_closed r).sdiff (isOpen_iUnion fun j => hW_open (x_pt j.1))
            have heq : Q r = K ∩ (C r \ ⋃ j : {j : Fin m // j < i}, W (x_pt j.1)) := by
              ext z; simp [Q, and_assoc]
            rw [heq]
            exact hK.inter_right hcl
          have hQ_union : (⋃ r : ℕ, Q r) = E i := by
            ext z
            simp only [Q, E, Set.mem_iUnion, Set.mem_sdiff, Set.mem_inter_iff, ← hC_union]
            tauto
          have hQ_meas_img : MeasurableSet (f '' E i) := by
            rw [← hQ_union, Set.image_iUnion]
            refine MeasurableSet.iUnion fun r => ?_
            have hQr_sub : Q r ⊆ U := by
              intro z hz
              have hzE : z ∈ E i := hQ_union ▸ Set.mem_iUnion.mpr ⟨r, hz⟩
              exact hzE.1.2.1.1
            exact ((hQ_comp r).image_of_continuousOn (hf_sm.continuousOn.mono hQr_sub)).isClosed.measurableSet
          refine inducedAreaMeasure_le_of_chart_patch g ι₁ hsm₁ hsp₁ ι₂ hsm₂ hsp₂
            (IsManifold.chart_mem_maximalAtlas (x_pt i))
            (IsManifold.chart_mem_maximalAtlas (f (x_pt i)))
            (hW_open (x_pt i))
            (fun z hz => hz.1.2)
            (fun z hz => hz.2)
            (hf_sm.mono fun z hz => hz.1.1)
            (hE_meas i)
            (fun z hz => hz.1.2)
            hQ_meas_img
            Subset.rfl
            fun z hz => hjac z hz.1.1
    _ = inducedAreaMeasure g ι₁ K := by
          rw [← measure_biUnion_finset
            (fun i _ j _ hne => hE_disj hne)
            (fun i _ => hE_meas i)]
          congr 1
          simpa using hE_union

/-- Countable-patch area non-expansion: if `H ⊆ B₂` is covered by a countable union of images
`f k '' K k` of compact subsets `K k ⊆ U k` of open sets `U k ⊆ B₁` on which `f k : B₁ → B₂` is
smooth and `gramDet2`-nonincreasing, then
`inducedAreaMeasure g ι₂ H ≤ ∑' k : ℕ, inducedAreaMeasure g ι₁ (K k)`. -/
theorem inducedAreaMeasure_le_of_countable_patches
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M)
    {B₁ : Type*} [TopologicalSpace B₁] [T2Space B₁] [SecondCountableTopology B₁]
    [SigmaCompactSpace B₁] [MeasurableSpace B₁] [BorelSpace B₁]
    [ChartedSpace V₂ B₁] [IsManifold I₂ ∞ B₁]
    (ι₁ : B₁ → M) (hsm₁ : ContMDiff I₂ I₄ ∞ ι₁)
    (hsp₁ : ∀ (x : B₁) (u : TangentSpace I₂ x), u ≠ 0 →
      0 < g.form (ι₁ x) (mfderiv I₂ I₄ ι₁ x u) (mfderiv I₂ I₄ ι₁ x u))
    {B₂ : Type*} [TopologicalSpace B₂] [T2Space B₂] [SigmaCompactSpace B₂]
    [MeasurableSpace B₂] [BorelSpace B₂] [ChartedSpace V₂ B₂] [IsManifold I₂ ∞ B₂]
    (ι₂ : B₂ → M) (hsm₂ : ContMDiff I₂ I₄ ∞ ι₂)
    (hsp₂ : ∀ (x : B₂) (u : TangentSpace I₂ x), u ≠ 0 →
      0 < g.form (ι₂ x) (mfderiv I₂ I₄ ι₂ x u) (mfderiv I₂ I₄ ι₂ x u))
    {H : Set B₂} {U K : ℕ → Set B₁} {f : ℕ → B₁ → B₂}
    (hcov : H ⊆ ⋃ k : ℕ, f k '' K k)
    (hU : ∀ k : ℕ, IsOpen (U k))
    (hf : ∀ k : ℕ, ContMDiffOn I₂ I₂ ∞ (f k) (U k))
    (hK : ∀ k : ℕ, IsCompact (K k))
    (hKU : ∀ k : ℕ, K k ⊆ U k)
    (hjac : ∀ (k : ℕ), ∀ x ∈ K k, ∀ u₀ u₁ : TangentSpace I₂ x,
      gramDet2 g (ι₂ (f k x))
        (mfderiv I₂ I₄ ι₂ (f k x) (mfderiv I₂ I₂ (f k) x u₀))
        (mfderiv I₂ I₄ ι₂ (f k x) (mfderiv I₂ I₂ (f k) x u₁)) ≤
      gramDet2 g (ι₁ x) (mfderiv I₂ I₄ ι₁ x u₀) (mfderiv I₂ I₄ ι₁ x u₁)) :
    inducedAreaMeasure g ι₂ H ≤ ∑' k : ℕ, inducedAreaMeasure g ι₁ (K k) := by
  calc inducedAreaMeasure g ι₂ H
      ≤ inducedAreaMeasure g ι₂ (⋃ k : ℕ, f k '' K k) := measure_mono hcov
    _ ≤ ∑' k : ℕ, inducedAreaMeasure g ι₂ (f k '' K k) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, inducedAreaMeasure g ι₁ (K k) :=
        ENNReal.tsum_le_tsum fun k =>
          inducedAreaMeasure_image_compact_le g ι₁ hsm₁ hsp₁ ι₂ hsm₂ hsp₂
            (hU k) (hf k) (hK k) (hKU k) (hjac k)

/-! ### 4. Null-Sheet Cut Regularity, Differential Decomposition, and `gramDet2` Invariance -/

/-- Basepoint-independent comparison helper for `gramDet2` via model fibers `V₄`. -/
lemma gramDet2_congr {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) {p₁ p₂ : M} (hp : p₁ = p₂)
    {X₁ X₂ : TangentSpace I₄ p₁} {Y₁ Y₂ : TangentSpace I₄ p₂}
    (h₁ : id (α := V₄) X₁ = id (α := V₄) Y₁)
    (h₂ : id (α := V₄) X₂ = id (α := V₄) Y₂) :
    gramDet2 g p₁ X₁ X₂ = gramDet2 g p₂ Y₁ Y₂ := by
  subst hp
  change X₁ = Y₁ at h₁
  change X₂ = Y₂ at h₂
  rw [h₁, h₂]

namespace AchronalIncomingNullSheet

section SheetGeometry

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
  {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
  {D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _)}
  {S_set : Set M} {B₀ : Type*} [TopologicalSpace B₀] [T2Space B₀]
  [SecondCountableTopology B₀] [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
  [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀]

theorem end_mem_U (N : AchronalIncomingNullSheet g T D S_set B₀) (y : B₀) :
    (y, N.τ_end y) ∈ N.U_sheet :=
  N.domain_sub ⟨N.nonneg_τ y, le_rfl⟩

theorem smooth_endCut (N : AchronalIncomingNullSheet g T D S_set B₀) :
    ContMDiff I₂ I₄ ∞ N.endCut := by
  intro y
  have hq : (y, N.τ_end y) ∈ N.U_sheet := N.end_mem_U y
  have hΦ : ContMDiffAt (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) I₄ ∞ N.Φ (y, N.τ_end y) :=
    N.smooth_Φ.contMDiffAt (N.isOpen_U.mem_nhds hq)
  exact hΦ.comp y (contMDiffAt_id.prodMk (N.smooth_τ y))

theorem isEmbedding_endCut (N : AchronalIncomingNullSheet g T D S_set B₀) :
    Topology.IsEmbedding N.endCut := by
  let σ : B₀ → N.U_sheet := fun y => ⟨(y, N.τ_end y), N.end_mem_U y⟩
  have hσ_cont : Continuous σ :=
    (continuous_id.prodMk N.smooth_τ.continuous).subtype_mk _
  have hσ_left : Function.LeftInverse (fun q : N.U_sheet => q.1.1) σ := fun _ => rfl
  have hσ_emb : Topology.IsEmbedding σ :=
    hσ_left.isEmbedding (continuous_fst.comp continuous_subtype_val) hσ_cont
  exact N.isEmbedding_Φ.comp hσ_emb

/-- Differential of `x' ↦ N.Φ (y_map x', τ_map x')` decomposed into its constant-`τ` transverse
part plus its null generator component. -/
theorem mfderiv_sheet_comp (N : AchronalIncomingNullSheet g T D S_set B₀)
    {X : Type*} [TopologicalSpace X] [ChartedSpace V₂ X] [IsManifold I₂ ∞ X]
    {y_map : X → B₀} {τ_map : X → ℝ} {x : X}
    (hy : MDifferentiableAt I₂ I₂ y_map x)
    (hτ : MDifferentiableAt I₂ 𝓘(ℝ, ℝ) τ_map x)
    (hq : (y_map x, τ_map x) ∈ N.U_sheet)
    (w : TangentSpace I₂ x) :
    mfderiv I₂ I₄ (fun x' => N.Φ (y_map x', τ_map x')) x w =
      mfderiv I₂ I₄ (fun y' => N.Φ (y', τ_map x)) (y_map x) (mfderiv I₂ I₂ y_map x w) +
        (id (α := ℝ) (mfderiv I₂ 𝓘(ℝ, ℝ) τ_map x w)) •
          curveVelocity (I := I₄) (fun τ => N.Φ (y_map x, τ)) (τ_map x) := by
  let q : B₀ × ℝ := (y_map x, τ_map x)
  have hΦ : MDifferentiableAt (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) I₄ N.Φ q :=
    (N.smooth_Φ.contMDiffAt (N.isOpen_U.mem_nhds hq)).mdifferentiableAt (by simp)
  have hc_full := mfderiv_comp_apply (I := I₂) (I' := ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) (I'' := I₄)
    (g := N.Φ) (f := fun x' => (y_map x', τ_map x')) x hΦ (hy.prodMk hτ) w
  have hd_full : id (α := V₂ × ℝ)
      (mfderiv I₂ (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ))
        (fun x' => (y_map x', τ_map x')) x w) =
      (id (α := V₂) (mfderiv I₂ I₂ y_map x w), id (α := ℝ) (mfderiv I₂ 𝓘(ℝ, ℝ) τ_map x w)) := by
    rw [mfderiv_prodMk hy hτ]; rfl
  have hc_y := mfderiv_comp_apply (I := I₂) (I' := ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) (I'' := I₄)
    (g := N.Φ) (f := fun y' : B₀ => (y', q.2)) q.1 hΦ
    ((show MDifferentiableAt I₂ I₂ (fun y' : B₀ => y') q.1 from mdifferentiableAt_id).prodMk
      mdifferentiableAt_const) (mfderiv I₂ I₂ y_map x w)
  have hd_y : id (α := V₂ × ℝ)
      (mfderiv I₂ (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ))
        (fun y' : B₀ => (y', q.2)) q.1 (mfderiv I₂ I₂ y_map x w)) =
      (id (α := V₂) (mfderiv I₂ I₂ y_map x w), (0 : ℝ)) := by
    have h_p := mfderiv_prodMk
      (show MDifferentiableAt I₂ I₂ (fun y' : B₀ => y') q.1 from mdifferentiableAt_id)
      (show MDifferentiableAt I₂ 𝓘(ℝ, ℝ) (fun _ : B₀ => q.2) q.1 from mdifferentiableAt_const)
    have h_y1 : mfderiv I₂ I₂ (fun y' : B₀ => y') q.1 (mfderiv I₂ I₂ y_map x w) =
        mfderiv I₂ I₂ y_map x w := by
      change mfderiv I₂ I₂ id q.1 _ = _; rw [mfderiv_id]; rfl
    have h_y2 : mfderiv I₂ 𝓘(ℝ, ℝ) (fun _ : B₀ => q.2) q.1 (mfderiv I₂ I₂ y_map x w) = 0 := by
      rw [mfderiv_const]; rfl
    have h_app := congrArg (fun L => L (mfderiv I₂ I₂ y_map x w)) h_p
    change _ = (mfderiv I₂ I₂ (fun y' : B₀ => y') q.1 (mfderiv I₂ I₂ y_map x w),
      mfderiv I₂ 𝓘(ℝ, ℝ) (fun _ : B₀ => q.2) q.1 (mfderiv I₂ I₂ y_map x w)) at h_app
    rw [h_y1, h_y2] at h_app
    exact congrArg (id (α := V₂ × ℝ)) h_app
  let one_τ : TangentSpace 𝓘(ℝ, ℝ) q.2 := (1 : ℝ)
  have hc_τ := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) (I'' := I₄)
    (g := N.Φ) (f := fun τ : ℝ => (q.1, τ)) q.2 hΦ
    (mdifferentiableAt_const.prodMk
      (show MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => τ) q.2 from mdifferentiableAt_id))
    one_τ
  have hd_τ : id (α := V₂ × ℝ)
      (mfderiv 𝓘(ℝ, ℝ) (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ))
        (fun τ : ℝ => (q.1, τ)) q.2 one_τ) =
      ((0 : V₂), (1 : ℝ)) := by
    have h_p := mfderiv_prodMk
      (show MDifferentiableAt 𝓘(ℝ, ℝ) I₂ (fun _ : ℝ => q.1) q.2 from mdifferentiableAt_const)
      (show MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => τ) q.2 from mdifferentiableAt_id)
    have h_t1 : mfderiv 𝓘(ℝ, ℝ) I₂ (fun _ : ℝ => q.1) q.2 one_τ = 0 := by
      rw [mfderiv_const]; rfl
    have h_t2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => τ) q.2 one_τ = one_τ := by
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id q.2 one_τ = one_τ; rw [mfderiv_id]; rfl
    have h_app := congrArg (fun L => L one_τ) h_p
    change _ = (mfderiv 𝓘(ℝ, ℝ) I₂ (fun _ : ℝ => q.1) q.2 one_τ,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => τ) q.2 one_τ) at h_app
    rw [h_t1, h_t2] at h_app
    exact congrArg (id (α := V₂ × ℝ)) h_app
  let A_vec := mfderiv I₂ (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ))
    (fun x' => (y_map x', τ_map x')) x w
  let B_vec := mfderiv I₂ (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ))
    (fun y' : B₀ => (y', q.2)) q.1 (mfderiv I₂ I₂ y_map x w)
  let C_vec := mfderiv 𝓘(ℝ, ℝ) (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ))
    (fun τ : ℝ => (q.1, τ)) q.2 one_τ
  have hsplit : A_vec = B_vec + (id (α := ℝ) (mfderiv I₂ 𝓘(ℝ, ℝ) τ_map x w)) • C_vec := by
    change id (α := V₂ × ℝ) A_vec =
      id (α := V₂ × ℝ) B_vec + (id (α := ℝ) (mfderiv I₂ 𝓘(ℝ, ℝ) τ_map x w)) • id (α := V₂ × ℝ) C_vec
    rw [hd_full, hd_y, hd_τ]
    ext <;> simp
  change mfderiv I₂ I₄ (N.Φ ∘ fun x' => (y_map x', τ_map x')) x w = _
  rw [hc_full]
  change mfderiv (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) I₄ N.Φ q A_vec = _
  rw [hsplit, map_add, map_smul, ← hc_y, ← hc_τ]
  rfl

/-- Null degeneracy identity along `N`: for any differentiable map `(y_map, τ_map) : X → N.U_sheet`,
the pullback metric pairing of `x' ↦ N.Φ (y_map x', τ_map x')` drops `dτ_map` completely and agrees
with the constant-`τ` slice metric pairing applied to `dy_map`. -/
theorem form_mfderiv_sheet_comp (N : AchronalIncomingNullSheet g T D S_set B₀)
    {X : Type*} [TopologicalSpace X] [ChartedSpace V₂ X] [IsManifold I₂ ∞ X]
    {y_map : X → B₀} {τ_map : X → ℝ} {x : X}
    (hy : MDifferentiableAt I₂ I₂ y_map x)
    (hτ : MDifferentiableAt I₂ 𝓘(ℝ, ℝ) τ_map x)
    (hq : (y_map x, τ_map x) ∈ N.U_sheet)
    (w₁ w₂ : TangentSpace I₂ x) :
    g.form (N.Φ (y_map x, τ_map x))
      (mfderiv I₂ I₄ (fun x' => N.Φ (y_map x', τ_map x')) x w₁)
      (mfderiv I₂ I₄ (fun x' => N.Φ (y_map x', τ_map x')) x w₂) =
    g.form (N.Φ (y_map x, τ_map x))
      (mfderiv I₂ I₄ (fun y' => N.Φ (y', τ_map x)) (y_map x) (mfderiv I₂ I₂ y_map x w₁))
      (mfderiv I₂ I₄ (fun y' => N.Φ (y', τ_map x)) (y_map x) (mfderiv I₂ I₂ y_map x w₂)) := by
  rw [N.mfderiv_sheet_comp hy hτ hq w₁, N.mfderiv_sheet_comp hy hτ hq w₂]
  let K := curveVelocity (I := I₄) (fun τ => N.Φ (y_map x, τ)) (τ_map x)
  let W₁ := mfderiv I₂ I₄ (fun y' => N.Φ (y', τ_map x)) (y_map x) (mfderiv I₂ I₂ y_map x w₁)
  let W₂ := mfderiv I₂ I₄ (fun y' => N.Φ (y', τ_map x)) (y_map x) (mfderiv I₂ I₂ y_map x w₂)
  have hKK : g.form (N.Φ (y_map x, τ_map x)) K K = 0 := (N.future_null_vel _ hq).2.2
  have hW₁K : g.form (N.Φ (y_map x, τ_map x)) W₁ K = 0 :=
    N.orthogonal_cuts _ hq (mfderiv I₂ I₂ y_map x w₁)
  have hKW₂ : g.form (N.Φ (y_map x, τ_map x)) K W₂ = 0 := by
    rw [g.symmetric]; exact N.orthogonal_cuts _ hq (mfderiv I₂ I₂ y_map x w₂)
  let a₁ : ℝ := id (α := ℝ) (mfderiv I₂ 𝓘(ℝ, ℝ) τ_map x w₁)
  let a₂ : ℝ := id (α := ℝ) (mfderiv I₂ 𝓘(ℝ, ℝ) τ_map x w₂)
  change g.form (N.Φ (y_map x, τ_map x)) (W₁ + a₁ • K) (W₂ + a₂ • K) =
    g.form (N.Φ (y_map x, τ_map x)) W₁ W₂
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hKK, hW₁K, hKW₂,
    mul_zero, add_zero]

theorem gramDet2_sheet_comp (N : AchronalIncomingNullSheet g T D S_set B₀)
    {X : Type*} [TopologicalSpace X] [ChartedSpace V₂ X] [IsManifold I₂ ∞ X]
    {y_map : X → B₀} {τ_map : X → ℝ} {x : X}
    (hy : MDifferentiableAt I₂ I₂ y_map x)
    (hτ : MDifferentiableAt I₂ 𝓘(ℝ, ℝ) τ_map x)
    (hq : (y_map x, τ_map x) ∈ N.U_sheet)
    (w₁ w₂ : TangentSpace I₂ x) :
    gramDet2 g (N.Φ (y_map x, τ_map x))
      (mfderiv I₂ I₄ (fun x' => N.Φ (y_map x', τ_map x')) x w₁)
      (mfderiv I₂ I₄ (fun x' => N.Φ (y_map x', τ_map x')) x w₂) =
    gramDet2 g (N.Φ (y_map x, τ_map x))
      (mfderiv I₂ I₄ (fun y' => N.Φ (y', τ_map x)) (y_map x) (mfderiv I₂ I₂ y_map x w₁))
      (mfderiv I₂ I₄ (fun y' => N.Φ (y', τ_map x)) (y_map x) (mfderiv I₂ I₂ y_map x w₂)) := by
  unfold gramDet2
  rw [N.form_mfderiv_sheet_comp hy hτ hq w₁ w₁,
    N.form_mfderiv_sheet_comp hy hτ hq w₂ w₂,
    N.form_mfderiv_sheet_comp hy hτ hq w₁ w₂]

theorem spacelike_endCut (N : AchronalIncomingNullSheet g T D S_set B₀) :
    ∀ (y : B₀) (u : TangentSpace I₂ y), u ≠ 0 →
      0 < g.form (N.endCut y) (mfderiv I₂ I₄ N.endCut y u) (mfderiv I₂ I₄ N.endCut y u) := by
  intro y u hu
  have hτ : MDifferentiableAt I₂ 𝓘(ℝ, ℝ) N.τ_end y :=
    (N.smooth_τ y).mdifferentiableAt (by simp)
  have hid : MDifferentiableAt I₂ I₂ (fun y' : B₀ => y') y := mdifferentiableAt_id
  have heq := N.form_mfderiv_sheet_comp hid hτ (N.end_mem_U y) u u
  have hid_u : mfderiv I₂ I₂ (fun y' : B₀ => y') y u = u := by
    change mfderiv I₂ I₂ id y u = u
    rw [mfderiv_id]; rfl
  change g.form (N.endCut y) (mfderiv I₂ I₄ N.endCut y u) (mfderiv I₂ I₄ N.endCut y u) = _ at heq
  rw [heq, hid_u]
  exact N.spacelike_cuts (y, N.τ_end y) (N.end_mem_U y) u hu

theorem gramDet2_endCut_eq (N : AchronalIncomingNullSheet g T D S_set B₀)
    (y : B₀) (u₀ u₁ : TangentSpace I₂ y) :
    gramDet2 g (N.endCut y)
      (mfderiv I₂ I₄ N.endCut y u₀)
      (mfderiv I₂ I₄ N.endCut y u₁) =
    gramDet2 g (N.Φ (y, N.τ_end y))
      (mfderiv I₂ I₄ (fun y' => N.Φ (y', N.τ_end y)) y u₀)
      (mfderiv I₂ I₄ (fun y' => N.Φ (y', N.τ_end y)) y u₁) := by
  have hτ : MDifferentiableAt I₂ 𝓘(ℝ, ℝ) N.τ_end y :=
    (N.smooth_τ y).mdifferentiableAt (by simp)
  have hid : MDifferentiableAt I₂ I₂ (fun y' : B₀ => y') y := mdifferentiableAt_id
  have heq := N.gramDet2_sheet_comp hid hτ (N.end_mem_U y) u₀ u₁
  have hid₀ : mfderiv I₂ I₂ (fun y' : B₀ => y') y u₀ = u₀ := by
    change mfderiv I₂ I₂ id y u₀ = u₀; rw [mfderiv_id]; rfl
  have hid₁ : mfderiv I₂ I₂ (fun y' : B₀ => y') y u₁ = u₁ := by
    change mfderiv I₂ I₂ id y u₁ = u₁; rw [mfderiv_id]; rfl
  change gramDet2 g (N.endCut y)
    (mfderiv I₂ I₄ N.endCut y u₀) (mfderiv I₂ I₄ N.endCut y u₁) = _ at heq
  rw [heq, hid₀, hid₁]

end SheetGeometry

end AchronalIncomingNullSheet

/-! ### 5. Smooth Injective Open-Set Reparametrization into an Embedded Spacelike `2`-Surface -/

/-- If `ι : B → M` is a smooth spacelike topological embedding and `ψ : V₂ → M` is smooth and
injective on an open set `U_ang ⊆ V₂` with `ψ '' U_ang ⊆ Set.range ι`, then for every compact
`K ⊆ U_ang` and subset `H ⊆ B` such that `∀ ϑ ∈ K, ψ ϑ ∈ ι '' H`, the coordinate `2`-area integral
of `ψ` over `K` bounds `inducedAreaMeasure g ι H` from below. -/
theorem lintegral_compact_le_inducedAreaMeasure_of_sub_range
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M)
    {B : Type*} [TopologicalSpace B] [T2Space B] [SigmaCompactSpace B]
    [MeasurableSpace B] [BorelSpace B] [ChartedSpace V₂ B] [IsManifold I₂ ∞ B]
    (ι : B → M) (hsm : ContMDiff I₂ I₄ ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hsp : ∀ (x : B) (u : TangentSpace I₂ x), u ≠ 0 →
      0 < g.form (ι x) (mfderiv I₂ I₄ ι x u) (mfderiv I₂ I₄ ι x u))
    {U_ang K : Set V₂} {H : Set B} {ψ : V₂ → M}
    (hU_ang : IsOpen U_ang)
    (hψ_sm : ContMDiffOn I₂ I₄ ∞ ψ U_ang)
    (hψ_inj : Set.InjOn ψ U_ang)
    (hψ_range : ψ '' U_ang ⊆ Set.range ι)
    (hK : IsCompact K) (hKU : K ⊆ U_ang)
    (hKH : ∀ ϑ ∈ K, ψ ϑ ∈ ι '' H) :
    ∫⁻ ϑ in K,
      ENNReal.ofReal (Real.sqrt (gramDet2 g (ψ ϑ)
        (mfderiv I₂ I₄ ψ ϑ (axes2 0))
        (mfderiv I₂ I₄ ψ ϑ (axes2 1)))) ∂volume ≤
      inducedAreaMeasure g ι H := by
  classical
  by_cases hKne : K.Nonempty
  · obtain ⟨ϑ_base, hϑ_base⟩ := hKne
    let y_def : B := (hψ_range ⟨ϑ_base, hKU hϑ_base, rfl⟩).choose
    let f : V₂ → B := fun ϑ =>
      if h : ϑ ∈ U_ang then (hψ_range ⟨ϑ, h, rfl⟩).choose else y_def
    have hf_eq : ∀ {ϑ : V₂}, ϑ ∈ U_ang → ι (f ϑ) = ψ ϑ := by
      intro ϑ hϑ
      simp only [f, hϑ, ↓reduceDIte]
      exact (hψ_range ⟨ϑ, hϑ, rfl⟩).choose_spec
    have hf_inj : Set.InjOn f U_ang := by
      intro ϑ₁ h₁ ϑ₂ h₂ heq
      apply hψ_inj h₁ h₂
      rw [← hf_eq h₁, ← hf_eq h₂, heq]
    have hf_cont : ContinuousOn f U_ang := by
      rw [hemb.continuousOn_iff]
      exact hψ_sm.continuousOn.congr fun ϑ hϑ => hf_eq hϑ
    have hf_sm : ContMDiffOn I₂ I₂ ∞ f U_ang := by
      intro ϑ₀ hϑ₀
      suffices h_at : ContMDiffAt I₂ I₂ ∞ f ϑ₀ from h_at.contMDiffWithinAt
      let y₀ : B := f ϑ₀
      let e_B := chartAt V₂ y₀
      have he_B : e_B ∈ IsManifold.maximalAtlas I₂ ∞ B := IsManifold.chart_mem_maximalAtlas y₀
      have hy₀_src : y₀ ∈ e_B.source := mem_chart_source V₂ y₀
      let z₀ : V₂ := e_B y₀
      have hz₀_tgt : z₀ ∈ e_B.target := e_B.map_source hy₀_src
      let p₀ : M := ι y₀
      have hp₀ : p₀ = ψ ϑ₀ := hf_eq hϑ₀
      let e_M := chartAt V₄ p₀
      have he_M : e_M ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas p₀
      have hp₀_src : p₀ ∈ e_M.source := mem_chart_source V₄ p₀
      let ι_loc : V₂ → V₄ := fun z => e_M (ι (e_B.symm z))
      have hz₀_symm : e_B.symm z₀ = y₀ := e_B.left_inv hy₀_src
      have hι_loc_sm : ContMDiffAt I₂ I₄ ∞ ι_loc z₀ := by
        have h1 : ContMDiffAt I₂ I₂ ∞ e_B.symm z₀ :=
          contMDiffAt_symm_of_mem_maximalAtlas he_B hz₀_tgt
        have h2 : ContMDiffAt I₂ I₄ ∞ ι (e_B.symm z₀) := hsm.contMDiffAt
        have h3 : ContMDiffAt I₄ I₄ ∞ e_M (ι (e_B.symm z₀)) :=
          contMDiffAt_of_mem_maximalAtlas he_M (by rw [hz₀_symm]; exact hp₀_src)
        exact (h3.comp (e_B.symm z₀) h2).comp z₀ h1
      have hι_cd : ContDiffAt ℝ ∞ ι_loc z₀ := hι_loc_sm.contDiffAt
      let L : V₂ →L[ℝ] V₄ := fderiv ℝ ι_loc z₀
      have hL_inj : Function.Injective L := by
        intro v₁ v₂ hv
        have hsub : L (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
        let v := v₁ - v₂
        have hL_mf : L v =
            mfderiv I₄ I₄ e_M p₀ (mfderiv I₂ I₄ ι y₀ (mfderiv I₂ I₂ e_B.symm z₀ v)) := by
          have h1 : MDifferentiableAt I₂ I₂ e_B.symm z₀ :=
            (contMDiffAt_symm_of_mem_maximalAtlas he_B hz₀_tgt).mdifferentiableAt (by simp)
          have h2 : MDifferentiableAt I₂ I₄ ι (e_B.symm z₀) :=
            hsm.contMDiffAt.mdifferentiableAt (by simp)
          have h3 : MDifferentiableAt I₄ I₄ e_M (ι (e_B.symm z₀)) :=
            (contMDiffAt_of_mem_maximalAtlas he_M (by rw [hz₀_symm]; exact hp₀_src)).mdifferentiableAt (by simp)
          have hc1 := mfderiv_comp_apply (I := I₂) (I' := I₄) (I'' := I₄)
            (g := (e_M : M → V₄)) (f := ι ∘ (e_B.symm : V₂ → B)) z₀ h3 (h2.comp z₀ h1) v
          have hc2 := mfderiv_comp_apply (I := I₂) (I' := I₂) (I'' := I₄)
            (g := ι) (f := (e_B.symm : V₂ → B)) z₀ h2 h1 v
          rw [mfderiv_eq_fderiv] at hc1
          change L v = _ at hc1
          rw [hc1, hc2]
          dsimp only [Function.comp]
          rw [hz₀_symm]
        have h0_M : mfderiv I₂ I₄ ι y₀ (mfderiv I₂ I₂ e_B.symm z₀ v) = 0 := by
          apply (AtlasChart.deriv_invertible e_M he_M hp₀_src).injective
          rw [← hL_mf, hsub, map_zero]
        have h0_B : mfderiv I₂ I₂ e_B.symm z₀ v = 0 := by
          by_contra hne
          have hpos := hsp y₀ _ hne
          rw [h0_M] at hpos
          simp at hpos
        have h0_v : v = 0 := by
          rw [← AtlasChart.field_eq_inverse_derivative e_B he_B hz₀_tgt v] at h0_B
          have hp_fld := AtlasChart.push_field e_B he_B v hy₀_src
          rw [hz₀_symm] at h0_B
          rw [h0_B, map_zero] at hp_fld
          exact hp_fld.symm
        exact sub_eq_zero.mp h0_v
      let A : V₂ →L[ℝ] V₂ := L.adjoint.comp L
      have hA_inj : Function.Injective A := by
        intro v₁ v₂ hv
        have hsub : A (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
        let v := v₁ - v₂
        have hn : ‖L v‖ ^ 2 = @inner ℝ V₂ _ (A v) v := by
          have h := ContinuousLinearMap.adjoint_inner_left L v (L v)
          change @inner ℝ V₂ _ (A v) v = @inner ℝ V₄ _ (L v) (L v) at h
          rw [h, real_inner_self_eq_norm_sq]
        have hLv : L v = 0 := by
          rw [hsub, inner_zero_left] at hn
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
        exact sub_eq_zero.mp (hL_inj (by rw [hLv, map_zero]))
      let A_equiv : V₂ ≃L[ℝ] V₂ :=
        (LinearEquiv.ofInjectiveEndo A.toLinearMap hA_inj).toContinuousLinearEquiv
      have hA_coe : (A_equiv : V₂ →L[ℝ] V₂) = A := by ext w; rfl
      let Φ_proj : V₂ → V₂ := fun z => L.adjoint (ι_loc z)
      have hΦ_cd : ContDiffAt ℝ ∞ Φ_proj z₀ :=
        L.adjoint.contDiff.contDiffAt.comp z₀ hι_cd
      have hΦ_fd : HasFDerivAt Φ_proj (A_equiv : V₂ →L[ℝ] V₂) z₀ := by
        rw [hA_coe]
        exact L.adjoint.hasFDerivAt.comp z₀ (hι_cd.differentiableAt (by simp)).hasFDerivAt
      have hinv_cd : ContDiffAt ℝ ∞ (hΦ_cd.localInverse hΦ_fd (by simp)) (Φ_proj z₀) :=
        hΦ_cd.to_localInverse hΦ_fd (by simp)
      have hleft : ∀ᶠ z in 𝓝 z₀, hΦ_cd.localInverse hΦ_fd (by simp) (Φ_proj z) = z :=
        (hΦ_cd.hasStrictFDerivAt' hΦ_fd (by simp)).eventually_left_inverse
      have hf_cat : ContinuousAt f ϑ₀ := hf_cont.continuousAt (hU_ang.mem_nhds hϑ₀)
      have heB_cat : ContinuousAt (fun ϑ => e_B (f ϑ)) ϑ₀ :=
        (e_B.continuousAt hy₀_src).comp hf_cat
      have hleft_ϑ : ∀ᶠ ϑ in 𝓝 ϑ₀,
          hΦ_cd.localInverse hΦ_fd (by simp) (Φ_proj (e_B (f ϑ))) = e_B (f ϑ) :=
        heB_cat.tendsto hleft
      have hev_eq : (fun ϑ => e_B.symm
          (hΦ_cd.localInverse hΦ_fd (by simp) (L.adjoint (e_M (ψ ϑ))))) =ᶠ[𝓝 ϑ₀] f := by
        filter_upwards [hleft_ϑ, hU_ang.mem_nhds hϑ₀,
          hf_cat.preimage_mem_nhds (e_B.open_source.mem_nhds hy₀_src)] with ϑ h_inv hϑU hf_src
        have hΦ_eq : Φ_proj (e_B (f ϑ)) = L.adjoint (e_M (ψ ϑ)) := by
          dsimp only [Φ_proj, ι_loc]
          rw [e_B.left_inv hf_src, hf_eq hϑU]
        rw [← hΦ_eq, h_inv, e_B.left_inv hf_src]
      have hΦ_z0 : Φ_proj z₀ = L.adjoint (e_M (ψ ϑ₀)) := by
        dsimp only [Φ_proj, ι_loc]
        rw [hz₀_symm, hf_eq hϑ₀]
      have h_psi : ContMDiffAt I₂ I₄ ∞ ψ ϑ₀ :=
        hψ_sm.contMDiffAt (hU_ang.mem_nhds hϑ₀)
      have h_eM : ContMDiffAt I₄ I₄ ∞ e_M (ψ ϑ₀) :=
        contMDiffAt_of_mem_maximalAtlas he_M (hp₀ ▸ hp₀_src)
      have h_adj : ContMDiffAt I₄ I₂ ∞ L.adjoint (e_M (ψ ϑ₀)) :=
        L.adjoint.contDiff.contDiffAt.contMDiffAt
      have h_linv : ContMDiffAt I₂ I₂ ∞ (hΦ_cd.localInverse hΦ_fd (by simp))
          (L.adjoint (e_M (ψ ϑ₀))) :=
        (hΦ_z0 ▸ hinv_cd).contMDiffAt
      have h_linv_val : hΦ_cd.localInverse hΦ_fd (by simp) (L.adjoint (e_M (ψ ϑ₀))) = z₀ := by
        rw [← hΦ_z0]
        exact hΦ_cd.localInverse_apply_image hΦ_fd (by simp)
      have h_eBsymm : ContMDiffAt I₂ I₂ ∞ e_B.symm
          (hΦ_cd.localInverse hΦ_fd (by simp) (L.adjoint (e_M (ψ ϑ₀)))) :=
        h_linv_val.symm ▸ contMDiffAt_symm_of_mem_maximalAtlas he_B hz₀_tgt
      have h_comp : ContMDiffAt I₂ I₂ ∞
          (fun ϑ => e_B.symm (hΦ_cd.localInverse hΦ_fd (by simp) (L.adjoint (e_M (ψ ϑ))))) ϑ₀ :=
        h_eBsymm.comp ϑ₀ (h_linv.comp ϑ₀ (h_adj.comp ϑ₀ (h_eM.comp ϑ₀ h_psi)))
      exact h_comp.congr_of_eventuallyEq hev_eq.symm
    -- Cover `K` by finitely many chart preimages `W ϑ = U_ang ∩ f ⁻¹' (chartAt V₂ (f ϑ)).source`
    let W : V₂ → Set V₂ := fun ϑ => U_ang ∩ {ϑ' : V₂ | f ϑ' ∈ (chartAt V₂ (f ϑ)).source}
    have hW_open : ∀ ϑ : V₂, IsOpen (W ϑ) := fun ϑ =>
      hf_cont.isOpen_inter_preimage hU_ang (chartAt V₂ (f ϑ)).open_source
    have hW_mem : ∀ ϑ ∈ K, ϑ ∈ W ϑ := fun ϑ hϑ =>
      ⟨hKU hϑ, mem_chart_source V₂ (f ϑ)⟩
    obtain ⟨t, ht_cover⟩ := hK.elim_finite_subcover W hW_open fun ϑ hϑ =>
      Set.mem_iUnion.mpr ⟨ϑ, hW_mem ϑ hϑ⟩
    let m := t.card
    let eqv : Fin m ≃ t := (Finset.equivFin t).symm
    let ϑ_pt : Fin m → V₂ := fun i => (eqv i).1
    let E : Fin m → Set V₂ := fun i =>
      (K ∩ W (ϑ_pt i)) \ ⋃ j : {j : Fin m // j < i}, W (ϑ_pt j.1)
    have hE_meas : ∀ i : Fin m, MeasurableSet (E i) := by
      intro i
      refine (hK.isClosed.measurableSet.inter (hW_open (ϑ_pt i)).measurableSet).diff ?_
      exact MeasurableSet.iUnion fun j => (hW_open (ϑ_pt j.1)).measurableSet
    have hE_disj : Pairwise (Function.onFun Disjoint E) := by
      intro i₁ i₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · intro z hz₁ hz₂
        exact hz₂.2 (Set.mem_iUnion.mpr ⟨⟨i₁, hlt⟩, hz₁.1.2⟩)
      · exact False.elim (hne rfl)
      · intro z hz₁ hz₂
        exact hz₁.2 (Set.mem_iUnion.mpr ⟨⟨i₂, hgt⟩, hz₂.1.2⟩)
    have hE_union : (⋃ i : Fin m, E i) = K := by
      ext z; constructor
      · intro hz; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz; exact hi.1.1
      · intro hzK
        have hcov := ht_cover hzK
        rw [Set.mem_iUnion₂] at hcov
        obtain ⟨p, hp_t, hzp⟩ := hcov
        let S_hit : Finset (Fin m) := Finset.univ.filter fun i => z ∈ W (ϑ_pt i)
        have hS_ne : S_hit.Nonempty := by
          refine ⟨eqv.symm ⟨p, hp_t⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          dsimp [ϑ_pt]; rw [Equiv.apply_symm_apply]; exact hzp
        let i₀ := S_hit.min' hS_ne
        have hi₀_W : z ∈ W (ϑ_pt i₀) := (Finset.mem_filter.mp (Finset.min'_mem S_hit hS_ne)).2
        refine Set.mem_iUnion.mpr ⟨i₀, ⟨⟨hzK, hi₀_W⟩, ?_⟩⟩
        intro hprev
        obtain ⟨⟨j, hj_lt⟩, hzj⟩ := Set.mem_iUnion.mp hprev
        exact not_le_of_gt hj_lt
          (Finset.min'_le S_hit j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzj⟩))
    have hfE_meas : ∀ i : Fin m, MeasurableSet (f '' E i) := by
      intro i
      let e := chartAt V₂ (f (ϑ_pt i))
      let F : V₂ → V₂ := fun ϑ => e (f ϑ)
      have hEi_W : E i ⊆ W (ϑ_pt i) := fun ϑ hϑ => hϑ.1.2
      have hF_diff : ∀ ϑ ∈ W (ϑ_pt i), DifferentiableAt ℝ F ϑ := by
        intro ϑ hϑ
        have h1 : ContMDiffAt I₂ I₂ ∞ f ϑ :=
          hf_sm.contMDiffAt (hU_ang.mem_nhds hϑ.1)
        have h2 : ContMDiffAt I₂ I₂ ∞ e (f ϑ) :=
          contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hϑ.2
        exact (h2.comp ϑ h1).contDiffAt.differentiableAt (by simp)
      have hF_within : ∀ ϑ ∈ E i, HasFDerivWithinAt F (fderiv ℝ F ϑ) (E i) ϑ :=
        fun ϑ hϑ => (hF_diff ϑ (hEi_W hϑ)).hasFDerivAt.hasFDerivWithinAt
      have hF_inj : Set.InjOn F (E i) := by
        intro ϑ₁ h₁ ϑ₂ h₂ heq
        apply hf_inj (hEi_W h₁).1 (hEi_W h₂).1
        exact e.injOn (hEi_W h₁).2 (hEi_W h₂).2 heq
      have hFE_meas : MeasurableSet (F '' E i) :=
        measurable_image_of_fderivWithin (hE_meas i) hF_within hF_inj
      have himg_eq : f '' E i = Subtype.val '' ((e.source.domRestrict e) ⁻¹' (F '' E i)) := by
        ext y; constructor
        · rintro ⟨ϑ, hϑ, rfl⟩
          exact ⟨⟨f ϑ, (hEi_W hϑ).2⟩, ⟨ϑ, hϑ, rfl⟩, rfl⟩
        · rintro ⟨⟨y', hy'_src⟩, ⟨ϑ, hϑ, heq⟩, rfl⟩
          have hy_eq : f ϑ = y' := e.injOn (hEi_W hϑ).2 hy'_src heq
          exact ⟨ϑ, hϑ, hy_eq⟩
      rw [himg_eq]
      exact (MeasurableEmbedding.subtype_coe e.open_source.measurableSet).measurableSet_image.mpr
        (e.continuousOn.domRestrict.measurable hFE_meas)
    have hfE_disj : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        ∀ j ∈ (Finset.univ : Finset (Fin m)), i ≠ j → Disjoint (f '' E i) (f '' E j) := by
      intro i _ j _ hne
      rw [Set.disjoint_left]
      rintro _ ⟨ϑ₁, h₁, rfl⟩ ⟨ϑ₂, h₂, heq⟩
      have h12 : ϑ₁ = ϑ₂ := hf_inj h₁.1.2.1 h₂.1.2.1 heq.symm
      subst h12
      exact Set.disjoint_left.mp (hE_disj hne) h₁ h₂
    have hfK_sub : (⋃ i ∈ (Finset.univ : Finset (Fin m)), f '' E i) ⊆ H := by
      rintro y hy
      simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion] at hy
      obtain ⟨i, ϑ, hϑE, rfl⟩ := hy
      obtain ⟨y', hy'H, hy'_eq⟩ := hKH ϑ hϑE.1.1
      rw [← hf_eq hϑE.1.2.1] at hy'_eq
      exact hemb.injective hy'_eq ▸ hy'H
    let dens : V₂ → ℝ≥0∞ := fun ϑ =>
      ENNReal.ofReal (Real.sqrt (gramDet2 g (ψ ϑ)
        (mfderiv I₂ I₄ ψ ϑ (axes2 0))
        (mfderiv I₂ I₄ ψ ϑ (axes2 1))))
    have hpatch_eq : ∀ i : Fin m,
        ∫⁻ ϑ in E i, dens ϑ ∂volume = inducedAreaMeasure g ι (f '' E i) := by
      intro i
      let e := chartAt V₂ (f (ϑ_pt i))
      have he : e ∈ IsManifold.maximalAtlas I₂ ∞ B := IsManifold.chart_mem_maximalAtlas _
      let F : V₂ → V₂ := fun ϑ => e (f ϑ)
      have hEi_W : E i ⊆ W (ϑ_pt i) := fun ϑ hϑ => hϑ.1.2
      have hfEi_src : f '' E i ⊆ e.source := by
        rintro _ ⟨ϑ, hϑ, rfl⟩; exact (hEi_W hϑ).2
      rw [inducedAreaMeasure_subset_chart g ι hsm hsp he (hfE_meas i) hfEi_src]
      have he_fE : e '' (f '' E i) = F '' E i := Set.image_image e f (E i)
      rw [he_fE]
      have hF_diff : ∀ ϑ ∈ W (ϑ_pt i), DifferentiableAt ℝ F ϑ := by
        intro ϑ hϑ
        have h1 : ContMDiffAt I₂ I₂ ∞ f ϑ := hf_sm.contMDiffAt (hU_ang.mem_nhds hϑ.1)
        have h2 : ContMDiffAt I₂ I₂ ∞ e (f ϑ) := contMDiffAt_of_mem_maximalAtlas he hϑ.2
        exact (h2.comp ϑ h1).contDiffAt.differentiableAt (by simp)
      have hF_within : ∀ ϑ ∈ E i, HasFDerivWithinAt F (fderiv ℝ F ϑ) (E i) ϑ :=
        fun ϑ hϑ => (hF_diff ϑ (hEi_W hϑ)).hasFDerivAt.hasFDerivWithinAt
      have hF_inj : Set.InjOn F (E i) := by
        intro ϑ₁ h₁ ϑ₂ h₂ heq
        exact hf_inj (hEi_W h₁).1 (hEi_W h₂).1 (e.injOn (hEi_W h₁).2 (hEi_W h₂).2 heq)
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hE_meas i) hF_within hF_inj]
      refine setLIntegral_congr_fun (hE_meas i) fun ϑ hϑ => ?_
      have hϑW := hEi_W hϑ
      dsimp only [dens]
      rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      congr 1
      let J := fderiv ℝ F ϑ
      have hF_t : F ϑ ∈ e.target := e.map_source hϑW.2
      have hsymm_F : e.symm (F ϑ) = f ϑ := e.left_inv hϑW.2
      have hpush : ∀ a : Fin 2,
          id (α := V₄) (mfderiv I₂ I₄ ψ ϑ (axes2 a)) =
            id (α := V₄) ((J (axes2 a)) 0 • mfderiv I₂ I₄ ι (f ϑ) (AtlasChart.field e (axes2 0) (f ϑ)) +
            (J (axes2 a)) 1 • mfderiv I₂ I₄ ι (f ϑ) (AtlasChart.field e (axes2 1) (f ϑ))) := by
        intro a
        have hf_md : MDifferentiableAt I₂ I₂ f ϑ :=
          (hf_sm.contMDiffAt (hU_ang.mem_nhds hϑW.1)).mdifferentiableAt (by simp)
        have he_md : MDifferentiableAt I₂ I₂ e (f ϑ) :=
          (contMDiffAt_of_mem_maximalAtlas he hϑW.2).mdifferentiableAt (by simp)
        have hJ_eq : J (axes2 a) = mfderiv I₂ I₂ e (f ϑ) (mfderiv I₂ I₂ f ϑ (axes2 a)) := by
          have hc := mfderiv_comp_apply (I := I₂) (I' := I₂) (I'' := I₂)
            (g := (e : B → V₂)) (f := f) ϑ he_md hf_md (axes2 a)
          rw [mfderiv_eq_fderiv] at hc
          exact hc
        have hdf_eq : mfderiv I₂ I₂ f ϑ (axes2 a) =
            (J (axes2 a)) 0 • AtlasChart.field e (axes2 0) (f ϑ) +
            (J (axes2 a)) 1 • AtlasChart.field e (axes2 1) (f ϑ) := by
          apply (AtlasChart.deriv_invertible e he hϑW.2).injective
          rw [← hJ_eq, map_add, map_smul, map_smul,
            AtlasChart.push_field e he (axes2 0) hϑW.2,
            AtlasChart.push_field e he (axes2 1) hϑW.2]
          exact v2_expand_axes2 (J (axes2 a))
        have hψ_ev : ψ =ᶠ[𝓝 ϑ] (ι ∘ f) := by
          filter_upwards [hU_ang.mem_nhds hϑW.1] with ϑ' hϑ'
          exact (hf_eq hϑ').symm
        let u_ϑ : TangentSpace I₂ ϑ := axes2 a
        have hcast := congrArg (fun L_map => id (α := V₄) (L_map u_ϑ))
          (hψ_ev.mfderiv_eq (I := I₂) (I' := I₄))
        have hcast_id : id (α := V₄)
            (((tangentSpaceCast I₄ ((ι ∘ f) ϑ) (ψ ϑ)).toContinuousLinearMap.comp
              (mfderiv I₂ I₄ (ι ∘ f) ϑ)) u_ϑ) =
            id (α := V₄) (mfderiv I₂ I₄ (ι ∘ f) ϑ u_ϑ) := rfl
        rw [hcast_id] at hcast
        have hcomp_ιf := mfderiv_comp_apply ϑ (hsm.contMDiffAt.mdifferentiableAt (by simp)) hf_md u_ϑ
        change id (α := V₄) (mfderiv I₂ I₄ ψ ϑ u_ϑ) = _
        rw [hcast, hcomp_ιf]
        change id (α := V₄) (mfderiv I₂ I₄ ι (f ϑ) (mfderiv I₂ I₂ f ϑ (axes2 a))) = _
        rw [hdf_eq, map_add, map_smul, map_smul]
      have hgram_ψ : gramDet2 g (ψ ϑ) (mfderiv I₂ I₄ ψ ϑ (axes2 0)) (mfderiv I₂ I₄ ψ ϑ (axes2 1)) =
          J.det ^ 2 * (inducedChartGram g ι e (F ϑ)).det := by
        have hg_eq := gramDet2_congr g (hf_eq hϑW.1).symm (hpush 0) (hpush 1)
        rw [hg_eq, gramDet2_linear_comb, ← clm_det_fin2 J,
          inducedChartGram_det_eq_gramDet2, hsymm_F]
      have hF_ext : F ϑ ∈ (e.extend I₂).target := (mem_extend_I2_target e).mpr hF_t
      have hpos : 0 ≤ (inducedChartGram g ι e (F ϑ)).det := by
        rw [← chartGram_pullback_eq g ι hsm hsp he hF_t]
        exact (chartGram_posDef_of_positive (pullbackRiemannianMetric g ι hsm hsp)
          hsp he hF_ext).det_pos.le
      unfold inducedChartAreaDensity
      rw [hgram_ψ, abs_of_nonneg hpos, ← Real.sqrt_sq (abs_nonneg J.det),
        ← Real.sqrt_mul (sq_nonneg |J.det|), sq_abs]
    calc ∫⁻ ϑ in K, dens ϑ ∂volume
        = ∫⁻ ϑ in ⋃ i : Fin m, E i, dens ϑ ∂volume := by rw [hE_union]
      _ = ∑' i : Fin m, ∫⁻ ϑ in E i, dens ϑ ∂volume :=
          lintegral_iUnion hE_meas hE_disj dens
      _ = ∑ i ∈ (Finset.univ : Finset (Fin m)), inducedAreaMeasure g ι (f '' E i) := by
          rw [tsum_fintype]
          exact Finset.sum_congr rfl fun i _ => hpatch_eq i
      _ = inducedAreaMeasure g ι (⋃ i ∈ (Finset.univ : Finset (Fin m)), f '' E i) :=
          (measure_biUnion_finset hfE_disj fun i _ => hfE_meas i).symm
      _ ≤ inducedAreaMeasure g ι H := measure_mono hfK_sub
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
    simp

end TruthMines.Results.TrappedSurfaceVisibility
