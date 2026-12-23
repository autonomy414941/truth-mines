module

public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.Measures
public import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TruthMines.Core.Geometry.Lorentzian.ChartFrame

/-!
# Global Riemannian and Lorentzian manifold divergence and boundary-flux theorems

This module assembles the local half-space and Euclidean divergence theorems, the intrinsic
volume measure `metricVolumeMeasure`, the intrinsic boundary measure `boundaryMeasure`, and the
chart-independent divergence `metricDivergence` into the global divergence / Stokes boundary-flux
theorems on compact Hausdorff smooth manifolds with boundary (`𝓡∂ (m + 1)`) and without boundary
(`𝓘(ℝ, EuclideanSpace ℝ (Fin n))`):

1. `global_divergence_theorem`: for any pseudo-Riemannian metric with non-null boundary,
   `∫ x, metricDivergence g X x ∂(metricVolumeMeasure g) =
    ∫ x, boundarySign g x * g.form x (X x) (outwardUnitNormal g x) ∂(boundaryMeasure g)`.
2. `riemannian_divergence_theorem`: the positive-definite specialization with `boundarySign = 1`.
3. `lorentzian_divergence_theorem`: the Lorentzian specialization with signed flux `ε = g(ν, ν) ∈ {±1}`.
4. `global_divergence_eq_zero_of_boundary_empty` and `boundaryless_divergence_eq_zero`:
   closed-manifold corollaries.
5. Levi-Civita connection bridge (`covDivergence`, `metricVolumeMeasure_boundary_eq_zero`,
   `metricDivergence_eq_covDivergence`, `global_divergence_theorem_of_leviCivita`,
   `boundaryless_divergence_eq_zero_of_leviCivita`) connecting `metricDivergence` to
   `g.Compatible` / `cov.torsion = 0` from `LeviCivitaChart.lean` via `g.koszul` and Jacobi's
   formula (`hasFDerivWithinAt_sqrt_abs_det`).
6. Non-vacuity witnesses on `Set.Icc (0 : ℝ) 1` for both Riemannian (`dx²`, `boundarySign = 1`)
   and Lorentzian (`-dt²`, `boundarySign = -1`) metrics with nonzero integral `1`.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Bundle
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

section SharedHelpers

variable {n : ℕ} {H M : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "Euc" => EuclideanSpace ℝ (Fin n)

omit [ChartedSpace H M] [IsManifold I ∞ M] in
private lemma continuousOn_extend_symm' (e : OpenPartialHomeomorph M H) :
    ContinuousOn (e.extend I).symm (e.extend I).target :=
  e.continuousOn_symm.comp I.continuous_invFun.continuousOn
    (fun _ hy => ((mem_extend_target_iff (I := I) e).mp hy).2)

omit [ChartedSpace H M] [IsManifold I ∞ M] in
private lemma extend_target_mem_nhdsWithin_range (e : OpenPartialHomeomorph M H)
    {y : Euc} (hy : y ∈ (e.extend I).target) :
    (e.extend I).target ∈ 𝓝[range I] y := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨I.symm ⁻¹' e.target,
    (e.open_target.preimage I.continuous_invFun).mem_nhds ((mem_extend_target_iff (I := I) e).mp hy).2,
    ?_⟩
  rw [e.extend_target, inter_comm]

omit [IsManifold I ∞ M] in
private lemma contMDiffWithinAt_extend_symm_range' {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {y₀ : Euc} (hy₀ : y₀ ∈ (e.extend I).target) :
    ContMDiffWithinAt 𝓘(ℝ, Euc) I ∞ (e.extend I).symm (range I) y₀ := by
  have h1 : ContMDiffWithinAt 𝓘(ℝ, Euc) I ∞ (e.extend I).symm (e.extend I).target y₀ :=
    (contMDiffOn_extend_symm he) y₀ (e.extend_target' (I := I) ▸ hy₀)
      |> fun h => h.congr_set (by rw [← e.extend_target' (I := I)])
  exact h1.congr_set (extend_target_eventuallyEq_range (I := I) e hy₀)

private lemma chartDivergence_finsetSum_smul {ι : Type*}
    (g : PseudoRiemannianMetric I M)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I ∞ M)
    {ρ : ι → M → ℝ} {s : Finset ι}
    (hρ : ∀ i ∈ s, ContMDiff I 𝓘(ℝ, ℝ) 1 (ρ i))
    (hfin : ∀ x : M, ∑ i ∈ s, ρ i x = 1)
    {X : PseudoRiemannianMetric.TangentField I M}
    (hX : ContMDiff I I.tangent 1 (T% X))
    {p : M} (hp : p ∈ e.source) :
    ∑ i ∈ s, chartDivergence g e (fun q => ρ i q • X q) p = chartDivergence g e X p := by
  have hy_t : e.extend I p ∈ (e.extend I).target :=
    (e.extend I).map_source ((e.extend_source (I := I)).symm ▸ hp)
  have hy : e.extend I p ∈ range I := mem_range_self _
  have hleft : (e.extend I).symm (e.extend I p) = p :=
    (e.extend I).left_inv ((e.extend_source (I := I)).symm ▸ hp)
  have hdiff : ∀ i ∈ s,
      DifferentiableWithinAt ℝ (ρ i ∘ (e.extend I).symm) (range I) (e.extend I p) := by
    intro i hi
    have hρp : ContMDiffAt I 𝓘(ℝ, ℝ) 1 (ρ i) ((e.extend I).symm (e.extend I p)) :=
      hleft.symm ▸ hρ i hi p
    have hcd : ContDiffWithinAt ℝ 1 (ρ i ∘ (e.extend I).symm) (range I) (e.extend I p) :=
      contMDiffWithinAt_iff_contDiffWithinAt.mp
        (hρp.comp_contMDiffWithinAt (e.extend I p)
          ((contMDiffWithinAt_extend_symm_range' he hy_t).of_le (by simp)))
    exact hcd.differentiableWithinAt one_ne_zero
  calc
    ∑ i ∈ s, chartDivergence g e (fun q => ρ i q • X q) p
      = ∑ i ∈ s, (ρ i p * chartDivergence g e X p +
          fderivWithin ℝ (ρ i ∘ (e.extend I).symm) (range I) (e.extend I p)
            (chartVecCoord e X (e.extend I p))) :=
        Finset.sum_congr rfl fun i hi => chartDivergence_smul g he (hρ i hi) hX hp
    _ = (∑ i ∈ s, ρ i p) * chartDivergence g e X p +
          (∑ i ∈ s, fderivWithin ℝ (ρ i ∘ (e.extend I).symm) (range I) (e.extend I p))
            (chartVecCoord e X (e.extend I p)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_apply]
    _ = chartDivergence g e X p +
          fderivWithin ℝ (fun y => ∑ i ∈ s, ρ i ((e.extend I).symm y)) (range I) (e.extend I p)
            (chartVecCoord e X (e.extend I p)) := by
        rw [hfin p, one_mul,
          ← fderivWithin_fun_sum (I.uniqueDiffOn _ hy) (fun i hi => hdiff i hi)]
        rfl
    _ = chartDivergence g e X p := by
        have hconst : (fun y => ∑ i ∈ s, ρ i ((e.extend I).symm y)) = fun _ : Euc => (1 : ℝ) := by
          funext y; exact hfin _
        rw [hconst, fderivWithin_const_apply, zero_apply, add_zero]

private lemma metricDivergence_smul_eq_zero_of_notMem_tsupport
    (g : PseudoRiemannianMetric I M) (φ : M → ℝ)
    (X : PseudoRiemannianMetric.TangentField I M) {p : M} (hp : p ∉ tsupport φ) :
    metricDivergence g (fun q => φ q • X q) p = 0 := by
  unfold metricDivergence chartDivergence
  let e := chartAt H p
  have hps : p ∈ e.source := mem_chart_source H p
  have hy_t : e.extend I p ∈ (e.extend I).target :=
    (e.extend I).map_source ((e.extend_source (I := I)).symm ▸ hps)
  have hleft : (e.extend I).symm (e.extend I p) = p :=
    (e.extend I).left_inv ((e.extend_source (I := I)).symm ▸ hps)
  have hmem_tgt : (e.extend I).symm ⁻¹' (tsupport φ)ᶜ ∈ 𝓝[range I] (e.extend I p) := by
    have hnb : (e.extend I).symm ⁻¹' (tsupport φ)ᶜ ∈ 𝓝[(e.extend I).target] (e.extend I p) :=
      ((continuousOn_extend_symm' (I := I) e).continuousWithinAt hy_t).preimage_mem_nhdsWithin
        ((isClosed_tsupport φ).isOpen_compl.mem_nhds (by
          change (e.extend I).symm (e.extend I p) ∉ tsupport φ
          rwa [hleft]))
    have hnhds_eq : 𝓝[(e.extend I).target] (e.extend I p) = 𝓝[range I] (e.extend I p) :=
      le_antisymm (nhdsWithin_mono _ e.extend_target_subset_range)
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (extend_target_mem_nhdsWithin_range e hy_t)))
    rwa [hnhds_eq] at hnb
  suffices hsum : ∑ i : Fin n, fderivWithin ℝ
      (fun y => chartVolumeDensity g e y * chartVecCoord e (fun q => φ q • X q) y i)
      (range I) (e.extend I p) (EuclideanSpace.single i 1) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hev : (fun y => chartVolumeDensity g e y * chartVecCoord e (fun q => φ q • X q) y i)
      =ᶠ[𝓝[range I] (e.extend I p)] (fun _ => (0 : ℝ)) := by
    filter_upwards [hmem_tgt] with y hy
    have h0 : φ ((e.extend I).symm y) = 0 := image_eq_zero_of_notMem_tsupport hy
    have hcv : chartVecCoord e (fun q => φ q • X q) y = 0 := by
      unfold chartVecCoord
      exact (congrArg (mfderiv I 𝓘(ℝ, Euc) (e.extend I) ((e.extend I).symm y))
        (by dsimp only; rw [h0, zero_smul])).trans (map_zero _)
    rw [hcv, PiLp.zero_apply, mul_zero]
  have hval : chartVolumeDensity g e (e.extend I p) *
      chartVecCoord e (fun q => φ q • X q) (e.extend I p) i = 0 := by
    have h0 : φ ((e.extend I).symm (e.extend I p)) = 0 := by
      rw [hleft]; exact image_eq_zero_of_notMem_tsupport hp
    have hcv : chartVecCoord e (fun q => φ q • X q) (e.extend I p) = 0 := by
      unfold chartVecCoord
      exact (congrArg (mfderiv I 𝓘(ℝ, Euc) (e.extend I) ((e.extend I).symm (e.extend I p)))
        (by dsimp only; rw [h0, zero_smul])).trans (map_zero _)
    rw [hcv, PiLp.zero_apply, mul_zero]
  rw [hev.fderivWithin_eq hval, fderivWithin_const_apply, zero_apply]

end SharedHelpers

section BoundarylessGlobal

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

local notation "Euc" => EuclideanSpace ℝ (Fin n)
local notation "I₀" => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

omit [MeasurableSpace M] [BorelSpace M] in
/-- Single-chart divergence theorem on a boundaryless manifold: for a `C¹` vector field compactly
supported in one chart `e`, the volume integral of its coordinate divergence vanishes. -/
theorem chart_divergence_integral_eq_zero_boundaryless
    (g : PseudoRiemannianMetric I₀ M)
    {e : OpenPartialHomeomorph M Euc} (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {X : PseudoRiemannianMetric.TangentField I₀ M}
    (hX : ContMDiff I₀ (𝓘(ℝ, Euc)).tangent 1 (T% X))
    (hsupp : HasCompactSupport X) (hsub : tsupport X ⊆ e.source) :
    ∫ y in (e.extend I₀).target,
      chartVolumeDensity g e y * chartDivergence g e X ((e.extend I₀).symm y) ∂volume = 0 := by
  classical
  let F : Euc → Euc := fun y =>
    if y ∈ (e.extend I₀).target then chartVolumeDensity g e y • chartVecCoord e X y else 0
  have hF_mem : ∀ y, y ∈ (e.extend I₀).target →
      F y = chartVolumeDensity g e y • chartVecCoord e X y := fun y hy => ite_eq_left hy
  have hF_nmem : ∀ y, y ∉ (e.extend I₀).target → F y = 0 := fun y hy => ite_eq_right hy
  have hK_comp : IsCompact ((e.extend I₀) '' tsupport X) :=
    hsupp.image_of_continuousOn ((e.contMDiffOn_extend (I := I₀) he).continuousOn.mono hsub)
  have hK_sub : (e.extend I₀) '' tsupport X ⊆ (e.extend I₀).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (e.extend I₀).map_source ((e.extend_source (I := I₀)).symm ▸ hsub hx)
  have hF_zero_out : ∀ y, y ∉ (e.extend I₀) '' tsupport X → F y = 0 := by
    intro y hy
    by_cases hyt : y ∈ (e.extend I₀).target
    · have hx_nt : (e.extend I₀).symm y ∉ tsupport X := fun hx =>
        hy ⟨(e.extend I₀).symm y, hx, (e.extend I₀).right_inv hyt⟩
      have hX0 : X ((e.extend I₀).symm y) = 0 := image_eq_zero_of_notMem_tsupport hx_nt
      have hcv : chartVecCoord e X y = 0 := by
        unfold chartVecCoord; rw [hX0, map_zero]; rfl
      rw [hF_mem y hyt, hcv, smul_zero]
    · exact hF_nmem y hyt
  have hF_comp : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact hK_comp fun y hy => by
      by_contra hn; exact hy (hF_zero_out y hn)
  have hopen_t : IsOpen (e.extend I₀).target := by
    have : (e.extend I₀).target = e.target := by
      ext y; simp
    rw [this]; exact e.open_target
  have hF_c1 : ContDiff ℝ 1 F := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyt : y ∈ (e.extend I₀).target
    · have hcd : ContDiffOn ℝ 1 (fun z => chartVolumeDensity g e z • chartVecCoord e X z)
          (e.extend I₀).target :=
        ((chartVolumeDensity_contDiffOn g he).of_le (by simp)).smul (chartVecCoord_contDiffOn he hX)
      have hev : F =ᶠ[𝓝 y] (fun z => chartVolumeDensity g e z • chartVecCoord e X z) := by
        filter_upwards [hopen_t.mem_nhds hyt] with z hz
        exact hF_mem z hz
      exact (hcd.contDiffAt (hopen_t.mem_nhds hyt)).congr_of_eventuallyEq hev
    · have hny : y ∉ (e.extend I₀) '' tsupport X := fun hm => hyt (hK_sub hm)
      have hev : F =ᶠ[𝓝 y] fun _ => (0 : Euc) := by
        filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hny] with z hz
        exact hF_zero_out z hz
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hdiv0 := integral_divergence_eq_zero_of_hasCompactSupport F hF_c1 hF_comp
  rw [← hdiv0, ← integral_indicator hopen_t.measurableSet]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hyt : y ∈ (e.extend I₀).target
  · rw [Set.indicator_of_mem hyt]
    unfold chartDivergence
    rw [(e.extend I₀).right_inv hyt, ← mul_assoc,
      mul_inv_cancel₀ (chartVolumeDensity_pos g he hyt).ne', one_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hev : (fun z => F z i) =ᶠ[𝓝 y]
        (fun z => chartVolumeDensity g e z * chartVecCoord e X z i) := by
      filter_upwards [hopen_t.mem_nhds hyt] with z hz
      rw [hF_mem z hz, PiLp.smul_apply, smul_eq_mul]
    rw [show range (I₀ : Euc → Euc) = univ by simp, fderivWithin_univ, hev.fderiv_eq]
  · rw [Set.indicator_of_notMem hyt]
    have hny : y ∉ (e.extend I₀) '' tsupport X := fun hm => hyt (hK_sub hm)
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have hev : (fun z => F z i) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hny] with z hz
      rw [hF_zero_out z hz, PiLp.zero_apply]
    rw [hev.fderiv_eq, fderiv_const_apply, zero_apply]

/-- **Global divergence theorem on a closed (boundaryless) manifold**: on any compact Hausdorff
smooth manifold without boundary equipped with a pseudo-Riemannian metric `g`, the volume integral
of `metricDivergence g X` vanishes for every `C¹` vector field `X`. -/
theorem boundaryless_divergence_eq_zero [CompactSpace M] [T2Space M]
    (g : PseudoRiemannianMetric I₀ M)
    {X : PseudoRiemannianMetric.TangentField I₀ M}
    (hX : ContMDiff I₀ (𝓘(ℝ, Euc)).tangent 1 (T% X)) :
    ∫ x, metricDivergence g X x ∂(metricVolumeMeasure g) = 0 := by
  have hadm : AdmissibleModel I₀ M := admissibleModel_boundaryless
  obtain ⟨ρ, s, hsub, hfin⟩ := exists_finite_chart_partition (I := I₀) (M := M)
  have : IsFiniteMeasure (metricVolumeMeasure g) := isFiniteMeasure_metricVolumeMeasure g
  have hX_i : ∀ i ∈ s, ContMDiff I₀ (𝓘(ℝ, Euc)).tangent 1 (T% (fun q => ρ i q • X q)) := fun i _ =>
    ((ρ i).contMDiff.of_le (by simp)).smul_section hX
  have hsum_eq : ∀ x : M,
      metricDivergence g X x = ∑ i ∈ s, metricDivergence g (fun q => ρ i q • X q) x := by
    intro x
    rw [metricDivergence_eq_chartDivergence hadm g (IsManifold.chart_mem_maximalAtlas x) hX
      (mem_chart_source Euc x)]
    rw [← chartDivergence_finsetSum_smul g (IsManifold.chart_mem_maximalAtlas x)
      (fun i _ => (ρ i).contMDiff.of_le (by simp)) hfin hX (mem_chart_source Euc x)]
    exact Finset.sum_congr rfl fun i hi =>
      (metricDivergence_eq_chartDivergence hadm g (IsManifold.chart_mem_maximalAtlas x)
        (hX_i i hi) (mem_chart_source Euc x)).symm
  simp_rw [hsum_eq]
  rw [integral_finsetSum s fun i hi =>
    (metricDivergence_continuous hadm g (hX_i i hi)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hzero_out : ∀ x, x ∉ tsupport (ρ i) →
      metricDivergence g (fun q => ρ i q • X q) x = 0 :=
    fun x hx => metricDivergence_smul_eq_zero_of_notMem_tsupport g (ρ i) X hx
  have htsupp_div : tsupport (metricDivergence g (fun q => ρ i q • X q)) ⊆ (chartAt Euc i).source :=
    (closure_mono fun x hx => by
      by_contra hn; exact hx (hzero_out x hn)).trans
      ((isClosed_tsupport (ρ i)).closure_eq.symm ▸ hsub i)
  rw [metricVolumeMeasure_integral_eq_chartIntegral hadm g (IsManifold.chart_mem_maximalAtlas i)
    (metricDivergence_continuous hadm g (hX_i i hi)) htsupp_div]
  have hcongr : ∫ y in ((chartAt Euc i).extend I₀).target,
      chartVolumeDensity g (chartAt Euc i) y *
        metricDivergence g (fun q => ρ i q • X q) (((chartAt Euc i).extend I₀).symm y) ∂volume =
      ∫ y in ((chartAt Euc i).extend I₀).target,
        chartVolumeDensity g (chartAt Euc i) y *
          chartDivergence g (chartAt Euc i) (fun q => ρ i q • X q)
            (((chartAt Euc i).extend I₀).symm y) ∂volume := by
    refine setIntegral_congr_fun (measurableSet_extend_target (chartAt Euc i)) fun y hy => ?_
    congr 1
    exact metricDivergence_eq_chartDivergence hadm g (IsManifold.chart_mem_maximalAtlas i)
      (hX_i i hi)
      (((chartAt Euc i).extend_source (I := I₀)) ▸ ((chartAt Euc i).extend I₀).map_target hy)
  rw [hcongr]
  have htsupp_X : tsupport (fun q => ρ i q • X q) ⊆ (chartAt Euc i).source :=
    (closure_mono fun x hx => by
      by_contra hn
      exact hx (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hn, zero_smul]; rfl)).trans
      ((isClosed_tsupport (ρ i)).closure_eq.symm ▸ hsub i)
  exact chart_divergence_integral_eq_zero_boundaryless g (IsManifold.chart_mem_maximalAtlas i)
    (hX_i i hi) (HasCompactSupport.of_compactSpace _) htsupp_X

end BoundarylessGlobal

section HalfSpaceGlobal

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

local notation "EucH" => EuclideanSpace ℝ (Fin (m + 1))
local notation "EucB" => EuclideanSpace ℝ (Fin m)
local notation "H∂" => EuclideanHalfSpace (m + 1)
local notation "I∂" => modelWithCornersEuclideanHalfSpace (m + 1)

omit [ChartedSpace H∂ M] [IsManifold (𝓡∂ (m + 1)) ∞ M] [MeasurableSpace M] [BorelSpace M] in
private lemma mem_extend_target_nhdsWithin_halfSpace (e : OpenPartialHomeomorph M H∂)
    {y : EucH} (hy : y ∈ (e.extend I∂).target) :
    (e.extend I∂).target ∈ 𝓝[halfSpaceSet m] y := by
  rw [← range_modelWithCornersEuclideanHalfSpace m]
  exact extend_target_mem_nhdsWithin_range e hy

omit [MeasurableSpace M] [BorelSpace M] in
/-- Single-chart divergence and boundary-flux theorem on a half-space manifold: for a `C¹` vector
field compactly supported in a single chart `e`, the coordinate divergence integral equals the
signed outward boundary-flux integral over `boundaryDom e`. -/
theorem chart_divergence_integral_eq_boundary_flux
    (g : PseudoRiemannianMetric I∂ M) (hnn : HasNonNullBoundary g)
    {e : OpenPartialHomeomorph M H∂} (he : e ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {X : PseudoRiemannianMetric.TangentField I∂ M}
    (hX : ContMDiff I∂ (𝓡∂ (m + 1)).tangent 1 (T% X))
    (hsupp : HasCompactSupport X) (hsub : tsupport X ⊆ e.source) :
    ∫ y in (e.extend I∂).target,
        chartVolumeDensity g e y * chartDivergence g e X ((e.extend I∂).symm y) ∂volume =
      ∫ y' in boundaryDom e,
        boundaryVolumeDensity g e y' *
          (boundarySign g ((e.extend I∂).symm (halfSpaceEmbedding m y')) *
            g.form ((e.extend I∂).symm (halfSpaceEmbedding m y'))
              (X ((e.extend I∂).symm (halfSpaceEmbedding m y')))
              (outwardUnitNormal g ((e.extend I∂).symm (halfSpaceEmbedding m y')))) ∂volume := by
  classical
  let F : EucH → EucH := fun y =>
    if y ∈ (e.extend I∂).target then chartVolumeDensity g e y • chartVecCoord e X y else 0
  have hF_mem : ∀ y, y ∈ (e.extend I∂).target →
      F y = chartVolumeDensity g e y • chartVecCoord e X y := fun y hy => ite_eq_left hy
  have hF_nmem : ∀ y, y ∉ (e.extend I∂).target → F y = 0 := fun y hy => ite_eq_right hy
  have hK_comp : IsCompact ((e.extend I∂) '' tsupport X) :=
    hsupp.image_of_continuousOn ((e.contMDiffOn_extend (I := I∂) he).continuousOn.mono hsub)
  have hK_sub : (e.extend I∂) '' tsupport X ⊆ (e.extend I∂).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (e.extend I∂).map_source ((e.extend_source (I := I∂)).symm ▸ hsub hx)
  have hF_zero_out : ∀ y, y ∉ (e.extend I∂) '' tsupport X → F y = 0 := by
    intro y hy
    by_cases hyt : y ∈ (e.extend I∂).target
    · have hx_nt : (e.extend I∂).symm y ∉ tsupport X := fun hx =>
        hy ⟨(e.extend I∂).symm y, hx, (e.extend I∂).right_inv hyt⟩
      have hX0 : X ((e.extend I∂).symm y) = 0 := image_eq_zero_of_notMem_tsupport hx_nt
      have hcv : chartVecCoord e X y = 0 := by
        unfold chartVecCoord; rw [hX0, map_zero]; rfl
      rw [hF_mem y hyt, hcv, smul_zero]
    · exact hF_nmem y hyt
  have hF_c1 : ContDiffOn ℝ 1 F (halfSpaceSet m) := by
    intro y _
    by_cases hyt : y ∈ (e.extend I∂).target
    · have hnb := mem_extend_target_nhdsWithin_halfSpace e hyt
      have hcd : ContDiffWithinAt ℝ 1 (fun z => chartVolumeDensity g e z • chartVecCoord e X z)
          (e.extend I∂).target y :=
        (((chartVolumeDensity_contDiffOn g he).of_le (by simp)).smul
          (chartVecCoord_contDiffOn he hX)) y hyt
      have hcd_hs : ContDiffWithinAt ℝ 1 (fun z => chartVolumeDensity g e z • chartVecCoord e X z)
          (halfSpaceSet m) y :=
        hcd.mono_of_mem_nhdsWithin hnb
      exact hcd_hs.congr_of_eventuallyEq
        (by filter_upwards [hnb] with z hz; exact hF_mem z hz)
        (hF_mem y hyt)
    · have hny : y ∉ (e.extend I∂) '' tsupport X := fun hm => hyt (hK_sub hm)
      have hnb : ((e.extend I∂) '' tsupport X)ᶜ ∈ 𝓝[halfSpaceSet m] y :=
        nhdsWithin_le_nhds (hK_comp.isClosed.isOpen_compl.mem_nhds hny)
      exact contDiffWithinAt_const.congr_of_eventuallyEq
        (by filter_upwards [hnb] with z hz; exact hF_zero_out z hz)
        (hF_zero_out y hny)
  have hdiv := integral_halfSpace_divergence_of_hasCompactSupport F hF_c1
    ⟨(e.extend I∂) '' tsupport X, hK_comp, fun y _ hy => hF_zero_out y hy⟩
  have htarget_sub : (e.extend I∂).target ⊆ halfSpaceSet m := by
    rw [← range_modelWithCornersEuclideanHalfSpace m, e.extend_target]
    exact inter_subset_right
  have hlhs : ∫ y in halfSpaceSet m,
      ∑ i : Fin (m + 1), fderivWithin ℝ (fun z => F z i) (halfSpaceSet m) y
        (EuclideanSpace.single i 1) ∂volume =
      ∫ y in (e.extend I∂).target,
        chartVolumeDensity g e y * chartDivergence g e X ((e.extend I∂).symm y) ∂volume := by
    rw [← integral_indicator (measurableSet_extend_target e),
      ← integral_indicator (isClosed_halfSpaceSet m).measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hyt : y ∈ (e.extend I∂).target
    · rw [Set.indicator_of_mem (htarget_sub hyt), Set.indicator_of_mem hyt]
      unfold chartDivergence
      rw [(e.extend I∂).right_inv hyt, ← mul_assoc,
        mul_inv_cancel₀ (chartVolumeDensity_pos g he hyt).ne', one_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hnb := mem_extend_target_nhdsWithin_halfSpace e hyt
      have hev : (fun z => F z i) =ᶠ[𝓝[halfSpaceSet m] y]
          (fun z => chartVolumeDensity g e z * chartVecCoord e X z i) := by
        filter_upwards [hnb] with z hz
        rw [hF_mem z hz, PiLp.smul_apply, smul_eq_mul]
      rw [range_modelWithCornersEuclideanHalfSpace m,
        hev.fderivWithin_eq (by rw [hF_mem y hyt, PiLp.smul_apply, smul_eq_mul])]
    · rw [Set.indicator_of_notMem hyt]
      by_cases hyh : y ∈ halfSpaceSet m
      · rw [Set.indicator_of_mem hyh]
        have hny : y ∉ (e.extend I∂) '' tsupport X := fun hm => hyt (hK_sub hm)
        refine Finset.sum_eq_zero fun i _ => ?_
        have hev : (fun z => F z i) =ᶠ[𝓝[halfSpaceSet m] y] fun _ => (0 : ℝ) := by
          filter_upwards [nhdsWithin_le_nhds (hK_comp.isClosed.isOpen_compl.mem_nhds hny)] with z hz
          rw [hF_zero_out z hz, PiLp.zero_apply]
        rw [hev.fderivWithin_eq (by rw [hF_zero_out y hny, PiLp.zero_apply]),
          fderivWithin_const_apply, zero_apply]
      · rw [Set.indicator_of_notMem hyh]
  have hrhs : -∫ y' : EucB, F (halfSpaceEmbedding m y') 0 ∂volume =
      ∫ y' in boundaryDom e,
        boundaryVolumeDensity g e y' *
          (boundarySign g ((e.extend I∂).symm (halfSpaceEmbedding m y')) *
            g.form ((e.extend I∂).symm (halfSpaceEmbedding m y'))
              (X ((e.extend I∂).symm (halfSpaceEmbedding m y')))
              (outwardUnitNormal g ((e.extend I∂).symm (halfSpaceEmbedding m y')))) ∂volume := by
    rw [← integral_neg, ← integral_indicator (isOpen_boundaryDom e).measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y' => ?_)
    by_cases hy' : y' ∈ boundaryDom e
    · rw [Set.indicator_of_mem hy']
      have hbd_id := boundary_flux_chart_identity g hnn he X hy'
      dsimp only
      rw [hF_mem _ hy', PiLp.smul_apply, smul_eq_mul,
        mul_comm (boundaryVolumeDensity g e y'), hbd_id]
      ring
    · rw [Set.indicator_of_notMem hy']
      dsimp only
      rw [hF_nmem _ hy', PiLp.zero_apply, neg_zero]
  rw [← hlhs, hdiv, hrhs]

omit [MeasurableSpace M] [BorelSpace M] in
private lemma boundaryFlux_continuousOn
    (g : PseudoRiemannianMetric I∂ M) (hnn : HasNonNullBoundary g)
    {X : PseudoRiemannianMetric.TangentField I∂ M}
    (hX : ContMDiff I∂ (𝓡∂ (m + 1)).tangent 1 (T% X)) :
    ContinuousOn (fun p => boundarySign g p * g.form p (X p) (outwardUnitNormal g p))
      ((𝓡∂ (m + 1)).boundary M) := by
  intro p hp
  let e := chartAt H∂ p
  have he : e ∈ IsManifold.maximalAtlas I∂ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hps : p ∈ e.source := mem_chart_source H∂ p
  let proj : EucH → EucB := fun y => WithLp.toLp 2 fun i : Fin m => y i.succ
  have hproj_cont : Continuous proj :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
      (continuous_pi fun i => PiLp.continuous_apply 2 _ i.succ)
  have he_cont : ContinuousOn (e.extend I∂) e.source :=
    (e.contMDiffOn_extend (I := I∂) he).continuousOn
  have he_maps : ∀ q ∈ e.source, e.extend I∂ q ∈ (e.extend I∂).target := fun q hq =>
    (e.extend I∂).map_source ((e.extend_source (I := I∂)).symm ▸ hq)
  have hproj_eq : ∀ q ∈ e.source ∩ (𝓡∂ (m + 1)).boundary M,
      halfSpaceEmbedding m (proj (e.extend I∂ q)) = e.extend I∂ q := by
    intro q ⟨hqs, hqb⟩
    ext i
    refine Fin.cases ?_ ?_ i
    · rw [halfSpaceEmbedding_zero]
      exact ((isBoundaryPoint_iff_extend_zero he hqs).mp hqb).symm
    · intro j; exact halfSpaceEmbedding_succ m (proj (e.extend I∂ q)) j
  have hproj_mem : ∀ q ∈ e.source ∩ (𝓡∂ (m + 1)).boundary M,
      proj (e.extend I∂ q) ∈ boundaryDom e := by
    intro q hq
    change halfSpaceEmbedding m (proj (e.extend I∂ q)) ∈ (e.extend I∂).target
    rw [hproj_eq q hq]
    exact he_maps q hq.1
  have hden_pos : ∀ q ∈ e.source ∩ (𝓡∂ (m + 1)).boundary M,
      0 < boundaryVolumeDensity g e (proj (e.extend I∂ q)) := by
    intro q hq
    unfold boundaryVolumeDensity
    exact Real.sqrt_pos.mpr (abs_pos.mpr ((hasNonNullBoundary_iff_det_ne_zero g).mp hnn e he
      (proj (e.extend I∂ q)) (hproj_mem q hq)))
  have heq_on : ∀ q ∈ e.source ∩ (𝓡∂ (m + 1)).boundary M,
      boundarySign g q * g.form q (X q) (outwardUnitNormal g q) =
        -(chartVecCoord e X (e.extend I∂ q) 0 * chartVolumeDensity g e (e.extend I∂ q)) /
          boundaryVolumeDensity g e (proj (e.extend I∂ q)) := by
    intro q hq
    have hbd_id := boundary_flux_chart_identity g hnn he X (hproj_mem q hq)
    rw [hproj_eq q hq, (e.extend I∂).left_inv ((e.extend_source (I := I∂)).symm ▸ hq.1)] at hbd_id
    exact eq_div_of_mul_eq (hden_pos q hq).ne' hbd_id
  have hnum_cont : ContinuousOn
      (fun q => -(chartVecCoord e X (e.extend I∂ q) 0 * chartVolumeDensity g e (e.extend I∂ q)))
      (e.source ∩ (𝓡∂ (m + 1)).boundary M) := by
    have hXc : ContinuousOn (fun q => chartVecCoord e X (e.extend I∂ q) 0) e.source :=
      (PiLp.continuous_apply 2 _ 0).comp_continuousOn
        ((chartVecCoord_contDiffOn he hX).continuousOn.comp he_cont he_maps)
    have hρc : ContinuousOn (fun q => chartVolumeDensity g e (e.extend I∂ q)) e.source :=
      (chartVolumeDensity_contDiffOn g he).continuousOn.comp he_cont he_maps
    exact ((hXc.mul hρc).neg).mono inter_subset_left
  have hden_cont : ContinuousOn (fun q => boundaryVolumeDensity g e (proj (e.extend I∂ q)))
      (e.source ∩ (𝓡∂ (m + 1)).boundary M) :=
    (boundaryVolumeDensity_continuousOn g he).comp
      (hproj_cont.comp_continuousOn (he_cont.mono inter_subset_left)) hproj_mem
  have hquot_cont : ContinuousOn
      (fun q => -(chartVecCoord e X (e.extend I∂ q) 0 * chartVolumeDensity g e (e.extend I∂ q)) /
        boundaryVolumeDensity g e (proj (e.extend I∂ q)))
      (e.source ∩ (𝓡∂ (m + 1)).boundary M) :=
    hnum_cont.div hden_cont fun q hq => (hden_pos q hq).ne'
  have hcw : ContinuousWithinAt
      (fun q => -(chartVecCoord e X (e.extend I∂ q) 0 * chartVolumeDensity g e (e.extend I∂ q)) /
        boundaryVolumeDensity g e (proj (e.extend I∂ q)))
      ((𝓡∂ (m + 1)).boundary M) p :=
    (hquot_cont p ⟨hps, hp⟩).mono_of_mem_nhdsWithin
      (inter_mem (nhdsWithin_le_nhds (e.open_source.mem_nhds hps)) self_mem_nhdsWithin)
  exact hcw.congr_of_eventuallyEq (by
    filter_upwards [inter_mem (nhdsWithin_le_nhds (e.open_source.mem_nhds hps)) self_mem_nhdsWithin]
      with q hq
    exact heq_on q hq) (heq_on p ⟨hps, hp⟩)

private lemma boundaryChartMeasure_compl_boundary
    (g : PseudoRiemannianMetric I∂ M) {e : OpenPartialHomeomorph M H∂}
    (he : e ∈ IsManifold.maximalAtlas I∂ ∞ M) :
    boundaryChartMeasure g e ((𝓡∂ (m + 1)).boundary M)ᶜ = 0 := by
  have hopen : MeasurableSet ((𝓡∂ (m + 1)).boundary M)ᶜ :=
    ((𝓡∂ (m + 1)).isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)).isOpen_compl.measurableSet
  rw [← setLIntegral_one ((𝓡∂ (m + 1)).boundary M)ᶜ, ← lintegral_indicator hopen]
  rw [boundaryChartMeasure_lintegral g he (measurable_const.indicator hopen)]
  unfold boundaryChartLIntegral
  have h0 : ∀ y' ∈ boundaryDom e,
      ENNReal.ofReal (boundaryVolumeDensity g e y') *
        ((𝓡∂ (m + 1)).boundary M)ᶜ.indicator (fun _ => (1 : ℝ≥0∞))
          ((e.extend I∂).symm (halfSpaceEmbedding m y')) = 0 := by
    intro y' hy'
    have hps : (e.extend I∂).symm (halfSpaceEmbedding m y') ∈ e.source :=
      (e.extend_source (I := I∂)) ▸ (e.extend I∂).map_target hy'
    have hbd : I∂.IsBoundaryPoint ((e.extend I∂).symm (halfSpaceEmbedding m y')) := by
      rw [isBoundaryPoint_iff_extend_zero he hps, (e.extend I∂).right_inv hy']
      exact halfSpaceEmbedding_zero m y'
    rw [Set.indicator_of_notMem (not_not.mpr hbd), mul_zero]
  rw [lintegral_congr_ae ((ae_restrict_iff' (isOpen_boundaryDom e).measurableSet).mpr
    (Filter.Eventually.of_forall h0)), lintegral_zero]

private lemma measurable_indicator_of_continuousOn_closed {s : Set M} (hs : IsClosed s)
    {f : M → ℝ} (hf : ContinuousOn f s) :
    Measurable (s.indicator f) := by
  classical
  intro t ht
  have heq : s.indicator f ⁻¹' t =
      (Subtype.val : s → M) '' ((f ∘ Subtype.val) ⁻¹' t) ∪ (if (0 : ℝ) ∈ t then sᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ s
    · simp [hx]
    · by_cases h0 : (0 : ℝ) ∈ t <;> simp [hx, h0]
  rw [heq]
  have h1 : MeasurableSet ((Subtype.val : s → M) '' ((f ∘ Subtype.val) ⁻¹' t)) :=
    (MeasurableEmbedding.subtype_coe hs.measurableSet).measurableSet_image.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hf).measurable ht)
  have h2 : MeasurableSet (if (0 : ℝ) ∈ t then sᶜ else ∅) := by
    split_ifs <;> [exact hs.measurableSet.compl; exact MeasurableSet.empty]
  exact h1.union h2

private lemma boundaryMeasure_integral_eq_sum_chartIntegral_on_boundary
    [CompactSpace M] [T2Space M]
    (g : PseudoRiemannianMetric I∂ M)
    {ι : Type*} {e : ι → OpenPartialHomeomorph M H∂}
    {ρ : SmoothPartitionOfUnity ι I∂ M univ} {s : Finset ι}
    (he : ∀ i ∈ s, e i ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (hsub : ∀ i, tsupport (ρ i) ⊆ (e i).source)
    (hfin : ∀ x : M, ∑ i ∈ s, ρ i x = 1)
    {f : M → ℝ} (hf_cont : ContinuousOn f ((𝓡∂ (m + 1)).boundary M)) :
    ∫ x, f x ∂(boundaryMeasure g) =
      ∑ i ∈ s, ∫ y' in boundaryDom (e i),
        boundaryVolumeDensity g (e i) y' *
          (ρ i (((e i).extend I∂).symm (halfSpaceEmbedding m y')) *
            f (((e i).extend I∂).symm (halfSpaceEmbedding m y'))) ∂volume := by
  have hs_closed : IsClosed ((𝓡∂ (m + 1)).boundary M) :=
    (𝓡∂ (m + 1)).isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)
  let f₀ : M → ℝ := ((𝓡∂ (m + 1)).boundary M).indicator f
  have hf₀_meas : Measurable f₀ := measurable_indicator_of_continuousOn_closed hs_closed hf_cont
  have hf₀_ae : f =ᵐ[boundaryMeasure g] f₀ := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx => ?_) (boundaryMeasure_compl_boundary g)
    intro hmem; exact hx (Set.indicator_of_mem hmem f).symm
  rw [integral_congr_ae hf₀_ae, boundaryMeasure_eq_of_partition g he hsub hfin]
  unfold boundaryMeasureFrom
  have hcomp_bd : IsCompact ((𝓡∂ (m + 1)).boundary M) := hs_closed.isCompact
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ (𝓡∂ (m + 1)).boundary M, ‖f x‖ ≤ C := by
    rcases ((𝓡∂ (m + 1)).boundary M).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, fun x hx => (hemp ▸ hx).elim⟩
    · obtain ⟨x₀, hx₀, hmax⟩ := hcomp_bd.exists_isMaxOn hne hf_cont.norm
      exact ⟨‖f x₀‖, norm_nonneg _, fun x hx => hmax hx⟩
  obtain ⟨C, hC_nn, hC⟩ := hbound
  have hf₀_bound : ∀ x : M, ‖f₀ x‖ ≤ C := fun x => by
    by_cases hx : x ∈ (𝓡∂ (m + 1)).boundary M
    · simpa [f₀, hx] using hC x hx
    · rw [show f₀ x = 0 from Set.indicator_of_notMem hx f, norm_zero]; exact hC_nn
  have hint_term : ∀ i ∈ s,
      Integrable f₀ ((boundaryChartMeasure g (e i)).withDensity
        (fun x => ENNReal.ofReal (ρ i x))) := by
    intro i hi
    have hρ_m : Measurable (fun x => ENNReal.ofReal (ρ i x)) :=
      (ENNReal.continuous_ofReal.comp (ρ i).contMDiff.continuous).measurable
    rw [integrable_withDensity_iff_integrable_smul₀' hρ_m.aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hdom := boundaryChartMeasure_integrable_of_hasCompactSupport g (he i hi)
      ((ρ i).contMDiff.continuous.mul continuous_const)
      (HasCompactSupport.of_compactSpace (fun x => ρ i x * C))
      ((tsupport_mul_subset_left (f := fun x => ρ i x) (g := fun _ => C)).trans (hsub i))
    refine hdom.mono' (((ρ i).contMDiff.continuous.measurable.mul hf₀_meas).aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun x => by
        simp [smul_eq_mul, ENNReal.toReal_ofReal (ρ.nonneg i x)]))
      (Filter.Eventually.of_forall fun x => ?_)
    have hρ_nn : 0 ≤ ρ i x := ρ.nonneg i x
    rw [ENNReal.toReal_ofReal hρ_nn, smul_eq_mul, norm_mul, Real.norm_of_nonneg hρ_nn]
    exact mul_le_mul_of_nonneg_left (hf₀_bound x) hρ_nn
  rw [Measure.sum_fintype, integral_finsetSum_measure (fun i _ => hint_term i.1 i.2),
    ← Finset.sum_attach s]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd_meas : MeasurableSet (boundaryDom (e i.1)) := (isOpen_boundaryDom (e i.1)).measurableSet
  have hcont_map : ContinuousOn (fun y' => ((e i.1).extend I∂).symm (halfSpaceEmbedding m y'))
      (boundaryDom (e i.1)) :=
    (continuousOn_extend_symm' (I := I∂) (e i.1)).comp
      ((halfSpaceEmbedding m).continuous).continuousOn (fun _ hy' => hy')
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
  have hfn : (fun x => (ENNReal.ofReal (ρ i.1 x)).toReal • f₀ x) = fun x => ρ i.1 x * f₀ x := by
    funext x; simp [smul_eq_mul, ENNReal.toReal_ofReal (ρ.nonneg i.1 x)]
  rw [hfn, boundaryChartMeasure,
    integral_map (f := fun x => ρ i.1 x * f₀ x) hmap_aem
      ((ρ i.1).contMDiff.continuous.measurable.mul hf₀_meas).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hdens_aem
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun hd_meas fun y' hy' => ?_
  have hps : ((e i.1).extend I∂).symm (halfSpaceEmbedding m y') ∈ (e i.1).source :=
    ((e i.1).extend_source (I := I∂)) ▸ ((e i.1).extend I∂).map_target hy'
  have hbd : I∂.IsBoundaryPoint (((e i.1).extend I∂).symm (halfSpaceEmbedding m y')) := by
    rw [isBoundaryPoint_iff_extend_zero (he i.1 i.2) hps, ((e i.1).extend I∂).right_inv hy']
    exact halfSpaceEmbedding_zero m y'
  rw [smul_eq_mul, ENNReal.toReal_ofReal (by unfold boundaryVolumeDensity; exact Real.sqrt_nonneg _)]
  have hbd_mem : ((e i.1).extend I∂).symm (halfSpaceEmbedding m y') ∈ (𝓡∂ (m + 1)).boundary M := hbd
  change boundaryVolumeDensity g (e i.1) y' *
    (ρ i.1 (((e i.1).extend I∂).symm (halfSpaceEmbedding m y')) *
      ((𝓡∂ (m + 1)).boundary M).indicator f (((e i.1).extend I∂).symm (halfSpaceEmbedding m y'))) = _
  rw [Set.indicator_of_mem hbd_mem]

/-- **Global pseudo-Riemannian manifold divergence and boundary-flux theorem**: on a compact
Hausdorff smooth manifold with boundary (`𝓡∂ (m + 1)`) equipped with a pseudo-Riemannian metric
`g` whose boundary is non-null, the volume integral of `metricDivergence g X` equals the signed
outward boundary flux integral for every `C¹` vector field `X`. -/
theorem global_divergence_theorem [CompactSpace M] [T2Space M]
    (g : PseudoRiemannianMetric I∂ M) (hnn : HasNonNullBoundary g)
    {X : PseudoRiemannianMetric.TangentField I∂ M}
    (hX : ContMDiff I∂ (𝓡∂ (m + 1)).tangent 1 (T% X)) :
    ∫ x, metricDivergence g X x ∂(metricVolumeMeasure g) =
      ∫ x, boundarySign g x * g.form x (X x) (outwardUnitNormal g x) ∂(boundaryMeasure g) := by
  have hadm : AdmissibleModel I∂ M := admissibleModel_halfSpace
  obtain ⟨ρ, s, hsub, hfin⟩ := exists_finite_chart_partition (I := I∂) (M := M)
  have : IsFiniteMeasure (metricVolumeMeasure g) := isFiniteMeasure_metricVolumeMeasure g
  have hX_i : ∀ i ∈ s, ContMDiff I∂ (𝓡∂ (m + 1)).tangent 1 (T% (fun q => ρ i q • X q)) := fun i _ =>
    ((ρ i).contMDiff.of_le (by simp)).smul_section hX
  have hsum_eq : ∀ x : M,
      metricDivergence g X x = ∑ i ∈ s, metricDivergence g (fun q => ρ i q • X q) x := by
    intro x
    rw [metricDivergence_eq_chartDivergence hadm g (IsManifold.chart_mem_maximalAtlas x) hX
      (mem_chart_source H∂ x)]
    rw [← chartDivergence_finsetSum_smul g (IsManifold.chart_mem_maximalAtlas x)
      (fun i _ => (ρ i).contMDiff.of_le (by simp)) hfin hX (mem_chart_source H∂ x)]
    exact Finset.sum_congr rfl fun i hi =>
      (metricDivergence_eq_chartDivergence hadm g (IsManifold.chart_mem_maximalAtlas x)
        (hX_i i hi) (mem_chart_source H∂ x)).symm
  calc
    ∫ x, metricDivergence g X x ∂(metricVolumeMeasure g)
      = ∑ i ∈ s, ∫ x, metricDivergence g (fun q => ρ i q • X q) x ∂(metricVolumeMeasure g) := by
        simp_rw [hsum_eq]
        exact integral_finsetSum s fun i hi =>
          (metricDivergence_continuous hadm g (hX_i i hi)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
    _ = ∑ i ∈ s, ∫ y' in boundaryDom (chartAt H∂ i),
          boundaryVolumeDensity g (chartAt H∂ i) y' *
            (ρ i (((chartAt H∂ i).extend I∂).symm (halfSpaceEmbedding m y')) *
              (boundarySign g (((chartAt H∂ i).extend I∂).symm (halfSpaceEmbedding m y')) *
                g.form (((chartAt H∂ i).extend I∂).symm (halfSpaceEmbedding m y'))
                  (X (((chartAt H∂ i).extend I∂).symm (halfSpaceEmbedding m y')))
                  (outwardUnitNormal g
                    (((chartAt H∂ i).extend I∂).symm (halfSpaceEmbedding m y'))))) ∂volume := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hzero_out : ∀ x, x ∉ tsupport (ρ i) →
            metricDivergence g (fun q => ρ i q • X q) x = 0 :=
          fun x hx => metricDivergence_smul_eq_zero_of_notMem_tsupport g (ρ i) X hx
        have htsupp_div : tsupport (metricDivergence g (fun q => ρ i q • X q)) ⊆
            (chartAt H∂ i).source :=
          (closure_mono fun x hx => by by_contra hn; exact hx (hzero_out x hn)).trans
            ((isClosed_tsupport (ρ i)).closure_eq.symm ▸ hsub i)
        rw [metricVolumeMeasure_integral_eq_chartIntegral hadm g (IsManifold.chart_mem_maximalAtlas i)
          (metricDivergence_continuous hadm g (hX_i i hi)) htsupp_div]
        have hcongr : ∫ y in ((chartAt H∂ i).extend I∂).target,
            chartVolumeDensity g (chartAt H∂ i) y *
              metricDivergence g (fun q => ρ i q • X q) (((chartAt H∂ i).extend I∂).symm y)
              ∂volume =
            ∫ y in ((chartAt H∂ i).extend I∂).target,
              chartVolumeDensity g (chartAt H∂ i) y *
                chartDivergence g (chartAt H∂ i) (fun q => ρ i q • X q)
                  (((chartAt H∂ i).extend I∂).symm y) ∂volume := by
          refine setIntegral_congr_fun (measurableSet_extend_target (chartAt H∂ i)) fun y hy => ?_
          congr 1
          exact metricDivergence_eq_chartDivergence hadm g (IsManifold.chart_mem_maximalAtlas i)
            (hX_i i hi)
            (((chartAt H∂ i).extend_source (I := I∂)) ▸ ((chartAt H∂ i).extend I∂).map_target hy)
        rw [hcongr]
        have htsupp_X : tsupport (fun q => ρ i q • X q) ⊆ (chartAt H∂ i).source :=
          (closure_mono fun x hx => by
            by_contra hn
            exact hx (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hn, zero_smul]; rfl)).trans
            ((isClosed_tsupport (ρ i)).closure_eq.symm ▸ hsub i)
        rw [chart_divergence_integral_eq_boundary_flux g hnn (IsManifold.chart_mem_maximalAtlas i)
          (hX_i i hi) (HasCompactSupport.of_compactSpace _) htsupp_X]
        refine setIntegral_congr_fun (isOpen_boundaryDom _).measurableSet fun y' _ => ?_
        rw [map_smul, smul_apply, smul_eq_mul]
        ring
    _ = ∫ x, boundarySign g x * g.form x (X x) (outwardUnitNormal g x) ∂(boundaryMeasure g) :=
        (boundaryMeasure_integral_eq_sum_chartIntegral_on_boundary g
          (fun i _ => IsManifold.chart_mem_maximalAtlas i) hsub hfin
          (boundaryFlux_continuousOn g hnn hX)).symm

/-- **Global Riemannian divergence theorem** on a compact Hausdorff smooth manifold with boundary:
`∫_M div_g(X) dV_g = ∫_{∂M} g(X, ν) dS_g`. -/
theorem riemannian_divergence_theorem [CompactSpace M] [T2Space M]
    (g : PseudoRiemannianMetric I∂ M) (hR : IsRiemannian g)
    {X : PseudoRiemannianMetric.TangentField I∂ M}
    (hX : ContMDiff I∂ (𝓡∂ (m + 1)).tangent 1 (T% X)) :
    ∫ x, metricDivergence g X x ∂(metricVolumeMeasure g) =
      ∫ x, g.form x (X x) (outwardUnitNormal g x) ∂(boundaryMeasure g) := by
  rw [global_divergence_theorem g (hasNonNullBoundary_of_isRiemannian g hR) hX]
  refine integral_congr_ae ?_
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx => ?_) (boundaryMeasure_compl_boundary g)
  intro hbd
  exact hx (by rw [boundarySign_eq_one_of_isRiemannian g hR hbd, one_mul])

/-- **Global Lorentzian divergence theorem** on a compact Hausdorff smooth manifold with non-null
boundary: `∫_M div_g(X) dV_g = ∫_{∂M} ε g(X, ν) dS_g`, where `ε = g(ν, ν) ∈ {±1}`. -/
theorem lorentzian_divergence_theorem [CompactSpace M] [T2Space M]
    (g : LorentzianMetric I∂ M) (hnn : HasNonNullBoundary g.toPseudoRiemannianMetric)
    {X : PseudoRiemannianMetric.TangentField I∂ M}
    (hX : ContMDiff I∂ (𝓡∂ (m + 1)).tangent 1 (T% X)) :
    ∫ x, metricDivergence g.toPseudoRiemannianMetric X x
        ∂(metricVolumeMeasure g.toPseudoRiemannianMetric) =
      ∫ x, boundarySign g.toPseudoRiemannianMetric x *
          g.form x (X x) (outwardUnitNormal g.toPseudoRiemannianMetric x)
        ∂(boundaryMeasure g.toPseudoRiemannianMetric) :=
  global_divergence_theorem g.toPseudoRiemannianMetric hnn hX

/-- **Boundaryless half-space corollary**: if a compact Hausdorff manifold modeled on `𝓡∂ (m + 1)`
has empty boundary, the volume integral of `metricDivergence g X` vanishes. -/
theorem global_divergence_eq_zero_of_boundary_empty [CompactSpace M] [T2Space M]
    (g : PseudoRiemannianMetric I∂ M) (hempty : (𝓡∂ (m + 1)).boundary M = ∅)
    {X : PseudoRiemannianMetric.TangentField I∂ M}
    (hX : ContMDiff I∂ (𝓡∂ (m + 1)).tangent 1 (T% X)) :
    ∫ x, metricDivergence g X x ∂(metricVolumeMeasure g) = 0 := by
  have hnn : HasNonNullBoundary g := fun p hp => by
    have hp' : p ∈ (𝓡∂ (m + 1)).boundary M := hp
    rw [hempty] at hp'; exact hp'.elim
  rw [global_divergence_theorem g hnn hX, boundaryMeasure_eq_zero_of_boundary_empty g hempty,
    integral_zero_measure]

/-- `metricVolumeMeasure g` assigns zero measure to the manifold boundary `(𝓡∂ (m + 1)).boundary M`. -/
theorem metricVolumeMeasure_boundary_eq_zero [CompactSpace M] [T2Space M]
    (g : PseudoRiemannianMetric I∂ M) :
    metricVolumeMeasure g ((𝓡∂ (m + 1)).boundary M) = 0 := by
  let h := exists_finite_chart_partition (I := I∂) (M := M)
  let ρ := h.choose
  let s := h.choose_spec.choose
  change metricVolumeMeasureFrom g (fun x => chartAt H∂ x) ρ s ((𝓡∂ (m + 1)).boundary M) = 0
  unfold metricVolumeMeasureFrom
  have hbd_meas : MeasurableSet ((𝓡∂ (m + 1)).boundary M) :=
    ((𝓡∂ (m + 1)).isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)).measurableSet
  rw [Measure.sum_apply_of_countable _ _, tsum_fintype]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [withDensity_apply _ hbd_meas, ← lintegral_indicator hbd_meas]
  have hmeas : Measurable (((𝓡∂ (m + 1)).boundary M).indicator
      (fun x => ENNReal.ofReal (ρ i.1 x))) :=
    (ENNReal.continuous_ofReal.comp (ρ i.1).contMDiff.continuous).measurable.indicator hbd_meas
  rw [chartMeasure_lintegral g (IsManifold.chart_mem_maximalAtlas i.1) hmeas]
  unfold chartLIntegral
  have hsub_fr : ((chartAt H∂ i.1).extend I∂).target ∩
      ((chartAt H∂ i.1).extend I∂).symm ⁻¹' ((𝓡∂ (m + 1)).boundary M) ⊆ frontier (range I∂) := by
    intro y ⟨hyt, hyb⟩
    have hps : ((chartAt H∂ i.1).extend I∂).symm y ∈ (chartAt H∂ i.1).source :=
      ((chartAt H∂ i.1).extend_source (I := I∂)) ▸ ((chartAt H∂ i.1).extend I∂).map_target hyt
    have hy0 : y 0 = 0 := by
      have h0 := (isBoundaryPoint_iff_extend_zero (IsManifold.chart_mem_maximalAtlas i.1) hps).mp hyb
      rwa [((chartAt H∂ i.1).extend I∂).right_inv hyt] at h0
    simpa [frontier_range_modelWithCornersEuclideanHalfSpace] using hy0.symm
  have hae_zero : ∀ᵐ y ∂(volume.restrict ((chartAt H∂ i.1).extend I∂).target),
      ENNReal.ofReal (chartVolumeDensity g (chartAt H∂ i.1) y) *
        ((𝓡∂ (m + 1)).boundary M).indicator (fun x => ENNReal.ofReal (ρ i.1 x))
          (((chartAt H∂ i.1).extend I∂).symm y) = 0 := by
    rw [ae_restrict_iff' (measurableSet_extend_target (chartAt H∂ i.1))]
    have hcompl : ∀ᵐ y ∂volume, y ∉ frontier (range I∂) := by
      rw [ae_iff]; simpa using volume_frontier_range_halfSpace m
    filter_upwards [hcompl] with y hynf hyt
    have hnb : ((chartAt H∂ i.1).extend I∂).symm y ∉ (𝓡∂ (m + 1)).boundary M := fun hb =>
      hynf (hsub_fr ⟨hyt, hb⟩)
    rw [Set.indicator_of_notMem hnb, mul_zero]
  rw [lintegral_congr_ae hae_zero, lintegral_zero]

end HalfSpaceGlobal

section LeviCivitaBridge

variable {n : ℕ} {H M : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "Euc" => EuclideanSpace ℝ (Fin n)

/-- Intrinsic covariant divergence `div_cov(X) = tr(v ↦ ∇_v X)` of a vector field with respect to
a Mathlib `CovariantDerivative` on the tangent bundle. -/
def covDivergence
    (cov : CovariantDerivative I Euc (TangentSpace I : M → Type _))
    (X : PseudoRiemannianMetric.TangentField I M) (p : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I p) (cov X p).toLinearMap

private lemma mdifferentiableAt_add_section
    {σ₁ σ₂ : PseudoRiemannianMetric.TangentField I M} {p : M}
    (h₁ : MDiffAt (T% σ₁) p) (h₂ : MDiffAt (T% σ₂) p) :
    MDiffAt (T% (σ₁ + σ₂)) p := by
  rw [mdifferentiableAt_section] at h₁ h₂ ⊢
  refine (h₁.add h₂).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt Euc (TangentSpace I) p).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt Euc (TangentSpace I) p)] with q hq
  exact ((trivializationAt Euc (TangentSpace I) p).linear ℝ hq).map_add (σ₁ q) (σ₂ q)

private lemma mdifferentiableAt_sum_section {ι : Type*}
    {s : Finset ι} {σ : ι → PseudoRiemannianMetric.TangentField I M} {p : M}
    (hσ : ∀ i ∈ s, MDiffAt (T% (σ i)) p) :
    MDiffAt (T% (fun q => ∑ i ∈ s, σ i q)) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (Bundle.mdifferentiableAt_zeroSection (IB := I) (F := Euc) (E := TangentSpace I) (x := p)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [Bundle.zeroSection])
  | @insert a t hat ih =>
    have ha : MDiffAt (T% (σ a)) p := hσ a (Finset.mem_insert_self a t)
    have ht : MDiffAt (T% (fun q => ∑ i ∈ t, σ i q)) p :=
      ih fun i hi => hσ i (Finset.mem_insert_of_mem hi)
    exact (mdifferentiableAt_add_section ha ht).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [Finset.sum_insert hat])

private lemma cov_finset_sum {ι : Type*}
    (cov : CovariantDerivative I Euc (TangentSpace I : M → Type _))
    {s : Finset ι} {σ : ι → PseudoRiemannianMetric.TangentField I M} {p : M}
    (hσ : ∀ i ∈ s, MDiffAt (T% (σ i)) p) :
    cov (fun q => ∑ i ∈ s, σ i q) p = ∑ i ∈ s, cov (σ i) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun q : M => ∑ i ∈ (∅ : Finset ι), σ i q) = 0 := by funext q; simp
    rw [h0, Finset.sum_empty]
    exact congrFun cov.zero p
  | @insert a t hat ih =>
    have ha : MDiffAt (T% (σ a)) p := hσ a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, MDiffAt (T% (σ i)) p := fun i hi => hσ i (Finset.mem_insert_of_mem hi)
    have hsum_d := mdifferentiableAt_sum_section (I := I) ht
    have hfn : (fun q => ∑ i ∈ insert a t, σ i q) =
        (σ a) + (fun q => ∑ i ∈ t, σ i q) := by
      funext q; simp [Finset.sum_insert hat]
    rw [hfn, cov.isCovariantDerivativeOnUniv.add ha hsum_d, ih ht, Finset.sum_insert hat]

omit [IsManifold I ∞ M] in
private lemma isInvertible_mfderiv_extend_of_mem_maximalAtlas
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I ∞ M)
    {p : M} (hp : p ∈ e.source) :
    (mfderiv I 𝓘(ℝ, Euc) (e.extend I) p).IsInvertible := by
  refine ⟨chartCoordEquiv he hp, ?_⟩
  ext v
  rfl

/-- At every interior point `p ∈ I.interior M`, the coordinate divergence `metricDivergence g X p`
agrees unconditionally with the intrinsic covariant divergence `covDivergence cov X p` of any
metric-compatible torsion-free connection `cov` (Levi-Civita connection from `LeviCivitaChart.lean`),
via Koszul's six-term identity and Jacobi's determinant derivative formula. -/
theorem metricDivergence_eq_covDivergence (hadm : AdmissibleModel I M) [T2Space M]
    (g : PseudoRiemannianMetric I M)
    (cov : CovariantDerivative I Euc (TangentSpace I : M → Type _))
    (hc : g.Compatible cov) (ht : cov.torsion = 0)
    {X : PseudoRiemannianMetric.TangentField I M}
    (hX : ContMDiff I I.tangent 1 (T% X))
    {p : M} (hp_int : I.IsInteriorPoint p) :
    metricDivergence g X p = covDivergence cov X p := by
  let e := chartAt H p
  have he : e ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source H p
  rw [metricDivergence_eq_chartDivergence hadm g he hX hp]
  let U : Set M := e.source ∩ I.interior M
  have hU_open : IsOpen U := e.open_source.inter (I.isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0))
  have hpU : p ∈ U := ⟨hp, hp_int⟩
  have htgt_nhds : ∀ q ∈ U, (e.extend I).target ∈ 𝓝 (e.extend I q) := by
    intro q ⟨hqs, hqi⟩
    have h1 : (chartAt H q).extend I q ∈ interior ((chartAt H q).extend I).target :=
      ModelWithCorners.isInteriorPoint_iff.mp hqi
    have hmem_ri : (chartAt H q).extend I q ∈ interior (range I) := by
      refine interior_mono ?_ h1
      rw [(chartAt H q).extend_target]; exact inter_subset_right
    have hov : (chartAt H q).extend I q ∈ chartOverlap I (chartAt H q) e :=
      ⟨((chartAt H q).extend I).map_source
        (((chartAt H q).extend_source (I := I)).symm ▸ mem_chart_source H q),
       by rw [Set.mem_preimage, (e.extend_source (I := I))]
          rw [((chartAt H q).extend I).left_inv
            (((chartAt H q).extend_source (I := I)).symm ▸ mem_chart_source H q)]
          exact hqs⟩
    have hmem_e : e.extend I q ∈ interior (range I) := by
      have htr := (hadm.transition_interior_iff (IsManifold.chart_mem_maximalAtlas q) he
        ((chartAt H q).extend I q) hov).mpr hmem_ri
      have hval : chartTransition I (chartAt H q) e ((chartAt H q).extend I q) = e.extend I q := by
        unfold chartTransition
        change e.extend I (((chartAt H q).extend I).symm ((chartAt H q).extend I q)) = e.extend I q
        rw [((chartAt H q).extend I).left_inv
          (((chartAt H q).extend_source (I := I)).symm ▸ mem_chart_source H q)]
      rwa [hval] at htr
    have hq_t : e.extend I q ∈ (e.extend I).target :=
      (e.extend I).map_source ((e.extend_source (I := I)).symm ▸ hqs)
    have heq : (e.extend I).target =ᶠ[𝓝 (e.extend I q)] range I :=
      extend_target_eventuallyEq_range (I := I) e hq_t
    have hr_nhds : range I ∈ 𝓝 (e.extend I q) :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hmem_e) interior_subset
    filter_upwards [heq, hr_nhds] with z hze hzr
    exact hze.symm ▸ hzr
  have hrange_nhds : ∀ q ∈ U, range I ∈ 𝓝 (e.extend I q) := fun q hq =>
    Filter.mem_of_superset (htgt_nhds q hq)
      (by rw [e.extend_target]; exact inter_subset_right)
  -- Local coordinate frame fields `E_fld i = (e.extend I)* (e_i)`.
  let E_fld : Fin n → PseudoRiemannianMetric.TangentField I M := fun i =>
    VectorField.mpullback I 𝓘(ℝ, Euc) (e.extend I) (Function.const Euc (EuclideanSpace.single i 1))
  have hc_smooth : ∀ k : Fin n,
      ContMDiffAt 𝓘(ℝ, Euc) (𝓘(ℝ, Euc)).tangent ∞
        (fun z : Euc => TotalSpace.mk' Euc (E := TangentSpace 𝓘(ℝ, Euc)) z
          (EuclideanSpace.single k (1 : ℝ))) (e.extend I p) := fun k =>
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  have hE_md : ∀ i : Fin n, ∀ q ∈ U, MDiffAt (T% (E_fld i)) q := by
    intro i q hq
    have hconst : ContMDiffAt 𝓘(ℝ, Euc) (𝓘(ℝ, Euc)).tangent ∞
        (fun z : Euc => TotalSpace.mk' Euc (E := TangentSpace 𝓘(ℝ, Euc)) z
          (EuclideanSpace.single i (1 : ℝ))) (e.extend I q) :=
      contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
    have he_cmd : ContMDiffAt I 𝓘(ℝ, Euc) ∞ (e.extend I) q :=
      (e.contMDiffOn_extend (I := I) he).contMDiffAt (e.open_source.mem_nhds hq.1)
    have hsm := hconst.mpullback_vectorField_preimage he_cmd
      (isInvertible_mfderiv_extend_of_mem_maximalAtlas he hq.1) (by simp)
    exact hsm.mdifferentiableAt (by simp)
  have hE_push : ∀ i : Fin n, ∀ q ∈ U,
      mfderiv I 𝓘(ℝ, Euc) (e.extend I) q (E_fld i q) = EuclideanSpace.single i 1 := fun i q hq =>
    (isInvertible_mfderiv_extend_of_mem_maximalAtlas he hq.1).self_apply_inverse _
  have hE_basis : ∀ (i : Fin n) (q : M) (hq : q ∈ U),
      E_fld i q = chartBasis he hq.1 i := by
    intro i q hq
    apply (chartCoordEquiv he hq.1).injective
    have h1 : chartCoordEquiv he hq.1 (E_fld i q) =
        mfderiv I 𝓘(ℝ, Euc) (e.extend I) q (E_fld i q) := rfl
    have h2 : chartCoordEquiv he hq.1 (chartBasis he hq.1 i) = EuclideanSpace.single i 1 := by
      change (chartCoordEquiv he hq.1) ((chartCoordEquiv he hq.1).symm
        ((EuclideanSpace.basisFun (Fin n) ℝ) i)) = _
      rw [(chartCoordEquiv he hq.1).apply_symm_apply, EuclideanSpace.basisFun_apply]
    rw [h1, hE_push i q hq, h2]
  have hE_bracket : ∀ i j : Fin n,
      VectorField.mlieBracket I (E_fld i) (E_fld j) p = 0 := by
    intro i j
    have : IsManifold I (minSmoothness ℝ 2) M := by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (inferInstance : IsManifold I 2 M)
    have he_cmd : ContMDiffAt I 𝓘(ℝ, Euc) ∞ (e.extend I) p :=
      (e.contMDiffOn_extend (I := I) he).contMDiffAt (e.open_source.mem_nhds hp)
    have hnat := VectorField.mpullback_mlieBracket (I := I) (I' := 𝓘(ℝ, Euc))
      (f := e.extend I) (n := ∞)
      (V := Function.const Euc (EuclideanSpace.single i 1))
      (W := Function.const Euc (EuclideanSpace.single j 1))
      ((hc_smooth i).mdifferentiableAt (by simp))
      ((hc_smooth j).mdifferentiableAt (by simp)) he_cmd (by simp)
    have hbr0' : VectorField.mlieBracket 𝓘(ℝ, Euc)
        (Function.const Euc (EuclideanSpace.single i (1 : ℝ)))
        (Function.const Euc (EuclideanSpace.single j (1 : ℝ))) = 0 :=
      ChartFrame.constVector_bracket (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ))
    rw [hbr0'] at hnat
    rw [← hnat]
    exact map_zero _
  have hp_t : e.extend I p ∈ (e.extend I).target :=
    (e.extend I).map_source ((e.extend_source (I := I)).symm ▸ hp)
  have hleft_p : (e.extend I).symm (e.extend I p) = p :=
    (e.extend I).left_inv ((e.extend_source (I := I)).symm ▸ hp)
  -- Rate identity for scalar functions along `E_fld i`.
  have hrate : ∀ (f : M → ℝ) (i : Fin n),
      mfderiv I 𝓘(ℝ, ℝ) f p (E_fld i p) =
        fderivWithin ℝ (f ∘ (e.extend I).symm) (range I) (e.extend I p)
          (EuclideanSpace.single i 1) := by
    intro f i
    have he_inv : MDiffAt (e.extend I).symm (e.extend I p) :=
      ((contMDiffWithinAt_extend_symm_range' he hp_t).contMDiffAt
        (hrange_nhds p hpU)).mdifferentiableAt (by simp)
    have he_md : MDiffAt (e.extend I) p :=
      ((e.contMDiffOn_extend (I := I) he).contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt
        (by simp)
    have hcomp : f =ᶠ[𝓝 p] ((f ∘ (e.extend I).symm) ∘ (e.extend I)) := by
      filter_upwards [e.open_source.mem_nhds hp] with q hq
      change f q = f ((e.extend I).symm (e.extend I q))
      rw [(e.extend I).left_inv ((e.extend_source (I := I)).symm ▸ hq)]
    by_cases hf : MDiffAt f p
    · have hF_md : MDiffAt (f ∘ (e.extend I).symm) (e.extend I p) :=
        ((hf.congr_of_eventuallyEq hcomp.symm).comp_of_eq (e.extend I p) he_inv hleft_p)
          |> fun h => by
            -- Wait: simpler direct composition `hf ∘ (e.extend I).symm`
            exact (hleft_p.symm ▸ hf).comp (e.extend I p) he_inv
      rw [hcomp.mfderiv_eq, mfderiv_comp p hF_md he_md]
      dsimp only [ContinuousLinearMap.comp_apply, tangentSpaceCast]
      change mfderiv 𝓘(ℝ, Euc) 𝓘(ℝ, ℝ) (f ∘ (e.extend I).symm) (e.extend I p)
        (mfderiv I 𝓘(ℝ, Euc) (e.extend I) p (E_fld i p)) = _
      rw [hE_push i p hpU, mfderiv_eq_fderiv,
        (fderivWithin_of_mem_nhds (hrange_nhds p hpU)).symm]
      rfl
    · have hF_nmd : ¬DifferentiableWithinAt ℝ (f ∘ (e.extend I).symm) (range I) (e.extend I p) := by
        intro hd
        apply hf
        have hFd : MDiffAt (f ∘ (e.extend I).symm) (e.extend I p) :=
          mdifferentiableAt_iff_differentiableAt.mpr (hd.differentiableAt (hrange_nhds p hpU))
        exact (hFd.comp p he_md).congr_of_eventuallyEq hcomp
      rw [mfderiv_zero_of_not_mdifferentiableAt hf, zero_apply,
        fderivWithin_zero_of_not_differentiableWithinAt hF_nmd, zero_apply]
      rfl
  -- Pairings of `E_fld` equal `chartGram`.
  let G : Euc → Matrix (Fin n) (Fin n) ℝ := chartGram g e
  have hG_symm : (G (e.extend I p)).IsSymm := chartGram_isSymm g e _
  have hG_unit : IsUnit (G (e.extend I p)).det := chartGram_isUnit g he hp_t
  have hbasis_gram : ∀ (q : M) (hq : q ∈ e.source) (j k : Fin n),
      g.form q (chartBasis he hq j) (chartBasis he hq k) = G (e.extend I q) j k := by
    intro q hq j k
    have hqt : e.extend I q ∈ (e.extend I).target :=
      (e.extend I).map_source ((e.extend_source (I := I)).symm ▸ hq)
    have hql : (e.extend I).symm (e.extend I q) = q :=
      (e.extend I).left_inv ((e.extend_source (I := I)).symm ▸ hq)
    have hge := chartGram_eq_gram g he hqt
    have hij := congrFun (congrFun hge j) k
    change (chartGram g e (e.extend I q)) j k = _ at hij
    rw [show G (e.extend I q) j k = chartGram g e (e.extend I q) j k from rfl, hij]
    have : ∀ (q' : M) (hq' : q' ∈ e.source), q' = q →
        g.form q (chartBasis he hq j) (chartBasis he hq k) =
          ChartMetricGram.gram g q' (chartBasis he hq') j k := by
      rintro _ _ rfl; rfl
    exact this _ _ hql
  have hpair_eq : ∀ j k : Fin n, ∀ q ∈ U,
      g.pairField (E_fld j) (E_fld k) q = G (e.extend I q) j k := by
    intro j k q hq
    unfold PseudoRiemannianMetric.pairField
    rw [hE_basis j q hq, hE_basis k q hq, hbasis_gram q hq.1 j k]
  have hrate_G : ∀ i j k : Fin n,
      g.metricRate (E_fld i) (E_fld j) (E_fld k) p =
        fderivWithin ℝ (fun y => G y j k) (range I) (e.extend I p) (EuclideanSpace.single i 1) := by
    intro i j k
    unfold PseudoRiemannianMetric.metricRate
    have hev : g.pairField (E_fld j) (E_fld k) =ᶠ[𝓝 p] (fun q => G (e.extend I q) j k) := by
      filter_upwards [hU_open.mem_nhds hpU] with q hq
      exact hpair_eq j k q hq
    rw [hev.mfderiv_eq]
    dsimp only [ContinuousLinearMap.comp_apply, tangentSpaceCast]
    change mfderiv I 𝓘(ℝ, ℝ) (fun q => G (e.extend I q) j k) p (E_fld i p) = _
    rw [hrate (fun q => G (e.extend I q) j k) i]
    have hev2 : ((fun q => G (e.extend I q) j k) ∘ (e.extend I).symm) =ᶠ[𝓝[range I] (e.extend I p)]
        (fun y => G y j k) := by
      filter_upwards [extend_target_mem_nhdsWithin_range e hp_t] with y hy
      change G (e.extend I ((e.extend I).symm y)) j k = G y j k
      rw [(e.extend I).right_inv hy]
    have hval2 : G (e.extend I ((e.extend I).symm (e.extend I p))) j k = G (e.extend I p) j k := by
      rw [hleft_p]
    rw [hev2.fderivWithin_eq hval2]
  -- Christoffel symbols `Γ i j k = b.repr (cov (E_fld j) p (E_fld i p)) k`.
  let b := chartBasis he hp
  let Γ : Fin n → Fin n → Fin n → ℝ := fun i j k => b.repr (cov (E_fld j) p (E_fld i p)) k
  have hG_inv_mul : G (e.extend I p) * (G (e.extend I p))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hG_unit
  have hG_inv_symm : ((G (e.extend I p))⁻¹).IsSymm :=
    (Matrix.transpose_nonsing_inv _).trans (by rw [hG_symm.eq])
  have hkoszul_coord : ∀ i j l : Fin n,
      2 * ∑ k : Fin n, Γ i j k * G (e.extend I p) k l =
        fderivWithin ℝ (fun y => G y j l) (range I) (e.extend I p) (EuclideanSpace.single i 1) +
        fderivWithin ℝ (fun y => G y l i) (range I) (e.extend I p) (EuclideanSpace.single j 1) -
        fderivWithin ℝ (fun y => G y i j) (range I) (e.extend I p) (EuclideanSpace.single l 1) := by
    intro i j l
    have hk := g.koszul cov hc ht p (E_fld i) (E_fld j) (E_fld l)
      (hE_md i p hpU) (hE_md j p hpU) (hE_md l p hpU)
    rw [hE_bracket j l, hE_bracket i l, hE_bracket i j] at hk
    simp only [map_zero, zero_apply, sub_zero, add_zero] at hk
    rw [hrate_G, hrate_G, hrate_G] at hk
    rw [← hk]
    congr 1
    have hrep : cov (E_fld j) p (E_fld i p) = ∑ k : Fin n, Γ i j k • b k :=
      (b.sum_repr (cov (E_fld j) p (E_fld i p))).symm
    rw [hrep, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_apply, smul_eq_mul, hE_basis l p hpU, hbasis_gram p hp k l]
  have htrace_Γ : ∀ j : Fin n,
      ∑ i : Fin n, Γ i j i =
        (2 : ℝ)⁻¹ * ∑ i : Fin n, ∑ l : Fin n, (G (e.extend I p))⁻¹ i l *
          fderivWithin ℝ (fun y => G y l i) (range I) (e.extend I p) (EuclideanSpace.single j 1) := by
    intro j
    have hsum_eq :
        2 * ∑ i : Fin n, Γ i j i =
          ∑ i : Fin n, ∑ l : Fin n, (G (e.extend I p))⁻¹ i l *
            fderivWithin ℝ (fun y => G y l i) (range I) (e.extend I p) (EuclideanSpace.single j 1) := by
      have hLHS :
          ∑ i : Fin n, ∑ l : Fin n, (G (e.extend I p))⁻¹ l i *
            (2 * ∑ k : Fin n, Γ i j k * G (e.extend I p) k l) =
          2 * ∑ i : Fin n, Γ i j i := by
        calc
          ∑ i : Fin n, ∑ l : Fin n, (G (e.extend I p))⁻¹ l i *
              (2 * ∑ k : Fin n, Γ i j k * G (e.extend I p) k l)
            = 2 * ∑ i : Fin n, ∑ k : Fin n, Γ i j k *
                (∑ l : Fin n, G (e.extend I p) k l * (G (e.extend I p))⁻¹ l i) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp_rw [mul_left_comm _ (2 : ℝ), ← Finset.mul_sum]
              congr 1
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
          _ = 2 * ∑ i : Fin n, ∑ k : Fin n, Γ i j k * (1 : Matrix (Fin n) (Fin n) ℝ) k i := by
              congr 1
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
              congr 1
              exact congrFun (congrFun hG_inv_mul k) i
          _ = 2 * ∑ i : Fin n, Γ i j i := by
              congr 1
              refine Finset.sum_congr rfl fun i _ => by simp [Matrix.one_apply]
      rw [← hLHS]
      simp_rw [hkoszul_coord, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hcancel :
          ∑ i : Fin n, ∑ l : Fin n, (G (e.extend I p))⁻¹ l i *
            fderivWithin ℝ (fun y => G y j l) (range I) (e.extend I p) (EuclideanSpace.single i 1) =
          ∑ i : Fin n, ∑ l : Fin n, (G (e.extend I p))⁻¹ l i *
            fderivWithin ℝ (fun y => G y i j) (range I) (e.extend I p) (EuclideanSpace.single l 1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        have h1 : (G (e.extend I p))⁻¹ i l = (G (e.extend I p))⁻¹ l i :=
          congrFun (congrFun hG_inv_symm.eq l) i
        have h2 : (fun y => G y j i) = (fun y => G y i j) := by
          funext y; exact congrFun (congrFun (chartGram_isSymm g e y).eq i) j
        rw [h1, h2]
      rw [hcancel, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      have hsym := congrFun (congrFun hG_inv_symm.eq i) l
      simp only [Matrix.transpose_apply] at hsym
      rw [hsym]
    linarith
  -- Compute `∂_j (chartVolumeDensity g e)` via Jacobi's formula from `Algebra.lean`.
  have hG_fd : ∀ a c : Fin n,
      HasFDerivWithinAt (fun y => G y a c)
        (fderivWithin ℝ (fun y => G y a c) (range I) (e.extend I p)) (range I) (e.extend I p) := by
    intro a c
    have hcd : ContDiffWithinAt ℝ ∞ (fun y => G y a c) (e.extend I).target (e.extend I p) :=
      chartGram_contDiffOn g he a c _ hp_t
    have hcd_r : ContDiffWithinAt ℝ ∞ (fun y => G y a c) (range I) (e.extend I p) :=
      hcd.mono_of_mem_nhdsWithin (extend_target_mem_nhdsWithin_range e hp_t)
    exact (hcd_r.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hρ_fd : HasFDerivWithinAt (chartVolumeDensity g e)
      (((2 : ℝ)⁻¹ * chartVolumeDensity g e (e.extend I p)) •
        ∑ i : Fin n, ∑ l : Fin n, (G (e.extend I p))⁻¹ i l •
          fderivWithin ℝ (fun y => G y l i) (range I) (e.extend I p))
      (range I) (e.extend I p) :=
    hasFDerivWithinAt_sqrt_abs_det (G := G) (s := range I) (y := e.extend I p) hG_fd hG_unit
  have hρ_deriv : ∀ j : Fin n,
      fderivWithin ℝ (chartVolumeDensity g e) (range I) (e.extend I p) (EuclideanSpace.single j 1) =
        chartVolumeDensity g e (e.extend I p) * ∑ i : Fin n, Γ i j i := by
    intro j
    rw [hρ_fd.fderivWithin (I.uniqueDiffOn _ (mem_range_self _)),
      smul_apply, sum_apply, smul_eq_mul]
    simp_rw [sum_apply, smul_apply, smul_eq_mul]
    rw [htrace_Γ j]
    ring
  -- Expand `cov X p` in the local frame `E_fld`.
  let Xc : Fin n → M → ℝ := fun j q => chartVecCoord e X (e.extend I q) j
  have hXc_md : ∀ j : Fin n, MDiffAt (Xc j) p := by
    intro j
    have hcd : ContDiffWithinAt ℝ 1 (fun y => chartVecCoord e X y j) (e.extend I).target
        (e.extend I p) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffWithinAt
        (chartVecCoord_contDiffOn he hX _ hp_t)
    have hcd_r := hcd.mono_of_mem_nhdsWithin (extend_target_mem_nhdsWithin_range e hp_t)
    have hcmd : MDiffAt (fun y => chartVecCoord e X y j) (e.extend I p) :=
      mdifferentiableAt_iff_differentiableAt.mpr
        ((hcd_r.differentiableWithinAt one_ne_zero).differentiableAt (hrange_nhds p hpU))
    exact MDifferentiableAt.comp p hcmd (((e.contMDiffOn_extend (I := I) he).contMDiffAt
      (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp))
  have hX_eq_sum : ∀ q ∈ U, X q = ∑ j : Fin n, Xc j q • E_fld j q := by
    intro q hq
    apply (chartCoordEquiv he hq.1).injective
    rw [map_sum]
    ext i
    have h1 : chartCoordEquiv he hq.1 (X q) = chartVecCoord e X (e.extend I q) := by
      unfold chartVecCoord
      rw [(e.extend I).left_inv ((e.extend_source (I := I)).symm ▸ hq.1)]; rfl
    rw [h1]
    simp only [map_smul, show ∀ j, chartCoordEquiv he hq.1 (E_fld j q) = EuclideanSpace.single j 1 from
        fun j => hE_push j q hq]
    simp [Xc, EuclideanSpace.single, Pi.single_apply]
  have hcov_X : ∀ i : Fin n,
      cov X p (b i) =
        ∑ j : Fin n,
          (fderivWithin ℝ (fun y => chartVecCoord e X y j) (range I) (e.extend I p)
              (EuclideanSpace.single i 1) • b j +
            Xc j p • cov (E_fld j) p (E_fld i p)) := by
    intro i
    have hcongr := (cov.isCovariantDerivativeOnUniv.mono (subset_univ U)).congr_of_eqOn
      (σ := X) (σ' := fun q => ∑ j : Fin n, Xc j q • E_fld j q)
      (s := U)
      (hX.mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_sum_section (I := I) fun j _ => (hXc_md j).smul_section (hE_md j p hpU))
      (hU_open.mem_nhds hpU) hX_eq_sum
    rw [hcongr]
    change (cov (fun q => ∑ j ∈ Finset.univ, (Xc j • E_fld j) q) p) (b i) = _
    rw [cov_finset_sum cov (σ := fun j => Xc j • E_fld j) (fun j _ => (hXc_md j).smul_section (hE_md j p hpU)),
      sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cov.isCovariantDerivativeOnUniv.leibniz (hE_md j p hpU) (hXc_md j),
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ← hE_basis i p hpU, ← hE_basis j p hpU, add_comm]
    congr 1
    congr 1
    rw [show (d% (Xc j) p) (E_fld i p) = mfderiv I 𝓘(ℝ, ℝ) (Xc j) p (E_fld i p) from rfl, hrate]
    have hev2 : (Xc j ∘ (e.extend I).symm) =ᶠ[𝓝[range I] (e.extend I p)]
        (fun y => chartVecCoord e X y j) := by
      filter_upwards [extend_target_mem_nhdsWithin_range e hp_t] with y hy
      change chartVecCoord e X (e.extend I ((e.extend I).symm y)) j = chartVecCoord e X y j
      rw [(e.extend I).right_inv hy]
    have hval2 : chartVecCoord e X (e.extend I ((e.extend I).symm (e.extend I p))) j =
        chartVecCoord e X (e.extend I p) j := by
      rw [hleft_p]
    rw [hev2.fderivWithin_eq hval2]
  -- Compute trace of `cov X p` in basis `b`.
  have hcov_div : covDivergence cov X p =
      ∑ i : Fin n, fderivWithin ℝ (fun y => chartVecCoord e X y i) (range I) (e.extend I p)
        (EuclideanSpace.single i 1) +
      ∑ j : Fin n, chartVecCoord e X (e.extend I p) j * ∑ i : Fin n, Γ i j i := by
    unfold covDivergence
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
    simp only [Matrix.diag, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
    simp_rw [hcov_X, map_sum, map_add, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_add,
      Finsupp.coe_smul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by simp [b.repr_self, Finsupp.single_apply]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
  -- Match `chartDivergence g e X p` via the product rule.
  rw [hcov_div]
  unfold chartDivergence
  have hprod : ∀ j : Fin n,
      fderivWithin ℝ (fun y => chartVolumeDensity g e y * chartVecCoord e X y j) (range I)
          (e.extend I p) (EuclideanSpace.single j 1) =
        chartVolumeDensity g e (e.extend I p) *
          fderivWithin ℝ (fun y => chartVecCoord e X y j) (range I) (e.extend I p)
            (EuclideanSpace.single j 1) +
        chartVecCoord e X (e.extend I p) j *
          fderivWithin ℝ (chartVolumeDensity g e) (range I) (e.extend I p)
            (EuclideanSpace.single j 1) := by
    intro j
    have hX_fd : DifferentiableWithinAt ℝ (fun y => chartVecCoord e X y j) (range I)
        (e.extend I p) := by
      have hcd : ContDiffWithinAt ℝ 1 (fun y => chartVecCoord e X y j) (e.extend I).target
          (e.extend I p) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffWithinAt
          (chartVecCoord_contDiffOn he hX _ hp_t)
      exact (hcd.mono_of_mem_nhdsWithin
        (extend_target_mem_nhdsWithin_range e hp_t)).differentiableWithinAt one_ne_zero
    have hmul := (hρ_fd.mul hX_fd.hasFDerivWithinAt).fderivWithin (I.uniqueDiffOn _ (mem_range_self _))
    change (fderivWithin ℝ (chartVolumeDensity g e * fun y => chartVecCoord e X y j) (range I) (e.extend I p)) (EuclideanSpace.single j 1) = _
    rw [hmul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hρ_fd.fderivWithin (I.uniqueDiffOn _ (mem_range_self _))]
  simp_rw [hprod, hρ_deriv, Finset.sum_add_distrib, mul_add]
  have hρ_pos := chartVolumeDensity_pos g he hp_t
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by
      rw [← mul_assoc, inv_mul_cancel₀ hρ_pos.ne', one_mul]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by
      have hne := hρ_pos.ne'
      field_simp [hne]

/-- **Global divergence theorem in terms of the Levi-Civita connection** on a compact Hausdorff
smooth manifold with non-null boundary. -/
theorem global_divergence_theorem_of_leviCivita {m : ℕ} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace (m + 1)) M'] [IsManifold (𝓡∂ (m + 1)) ∞ M']
    [MeasurableSpace M'] [BorelSpace M'] [CompactSpace M'] [T2Space M']
    (g : PseudoRiemannianMetric (𝓡∂ (m + 1)) M') (hnn : HasNonNullBoundary g)
    (cov : CovariantDerivative (𝓡∂ (m + 1)) (EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace (𝓡∂ (m + 1)) : M' → Type _))
    (hc : g.Compatible cov) (ht : cov.torsion = 0)
    {X : PseudoRiemannianMetric.TangentField (𝓡∂ (m + 1)) M'}
    (hX : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent 1 (T% X)) :
    ∫ x, covDivergence cov X x ∂(metricVolumeMeasure g) =
      ∫ x, boundarySign g x * g.form x (X x) (outwardUnitNormal g x) ∂(boundaryMeasure g) := by
  rw [← global_divergence_theorem g hnn hX]
  refine integral_congr_ae ?_
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx => ?_) (metricVolumeMeasure_boundary_eq_zero g)
  by_contra hnb
  have hpi : (𝓡∂ (m + 1)).IsInteriorPoint x := by
    change x ∈ (𝓡∂ (m + 1)).interior M'
    rw [← ModelWithCorners.compl_boundary]
    exact hnb
  exact hx (metricDivergence_eq_covDivergence admissibleModel_halfSpace g cov hc ht hX hpi).symm

/-- **Closed-manifold divergence theorem in terms of the Levi-Civita connection**. -/
theorem boundaryless_divergence_eq_zero_of_leviCivita {M' : Type*} [TopologicalSpace M']
    [ChartedSpace Euc M'] [IsManifold 𝓘(ℝ, Euc) ∞ M']
    [MeasurableSpace M'] [BorelSpace M'] [CompactSpace M'] [T2Space M']
    (g : PseudoRiemannianMetric 𝓘(ℝ, Euc) M')
    (cov : CovariantDerivative 𝓘(ℝ, Euc) Euc (TangentSpace 𝓘(ℝ, Euc) : M' → Type _))
    (hc : g.Compatible cov) (ht : cov.torsion = 0)
    {X : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Euc) M'}
    (hX : ContMDiff 𝓘(ℝ, Euc) (𝓘(ℝ, Euc)).tangent 1 (T% X)) :
    ∫ x, covDivergence cov X x ∂(metricVolumeMeasure g) = 0 := by
  rw [← boundaryless_divergence_eq_zero g hX]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hpi : (𝓘(ℝ, Euc)).IsInteriorPoint x := by
    rw [ModelWithCorners.isInteriorPoint_iff]
    have hopen : IsOpen (extChartAt 𝓘(ℝ, Euc) x).target := by
      rw [extChartAt_target]; simp [(chartAt Euc x).open_target]
    rw [hopen.interior_eq]
    exact mem_extChartAt_target x
  exact (metricDivergence_eq_covDivergence admissibleModel_boundaryless g cov hc ht hX hpi).symm

end LeviCivitaBridge

section NonVacuityWitnesses

local notation "Icc01" => Set.Icc (0 : ℝ) 1
local notation "Euc1" => EuclideanSpace ℝ (Fin (0 + 1))
local notation "I₁" => modelWithCornersEuclideanHalfSpace (0 + 1)

private instance instFactZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩

local instance instIccChartedSpace01 : ChartedSpace (EuclideanHalfSpace (0 + 1)) Icc01 :=
  instIccChartedSpace 0 1

local instance instIsManifoldIcc01 : IsManifold (𝓡∂ (0 + 1)) ∞ Icc01 :=
  instIsManifoldIcc 0 1

local instance instUniqueFin01 : Unique (Fin (0 + 1)) :=
  inferInstanceAs (Unique (Fin 1))

private def iccBilin (σ : ℝ) : Euc1 →L[ℝ] Euc1 →L[ℝ] ℝ :=
  σ • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (0 + 1))).smulRight
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (0 + 1)))

private lemma iccBilin_apply (σ : ℝ) (u v : Euc1) :
    iccBilin σ u v = σ * (u 0 * v 0) := by
  simp [iccBilin, smul_eq_mul]

private lemma icc_halfSpace_symm_zero {y : Euc1} (hy0 : 0 ≤ y 0) :
    (((I₁).symm y).val 0) = y 0 := by
  change max (y 0) 0 = y 0
  exact max_eq_left hy0

/-- Transition derivative from `IccLeftChart 0 1` to `IccRightChart 0 1` is `-id`. -/
private lemma icc_fderivWithin_left_to_right {q : Icc01}
    (hL : q ∈ (IccLeftChart 0 1).source) (hR : q ∈ (IccRightChart 0 1).source) :
    fderivWithin ℝ ((IccRightChart 0 1).extend I₁ ∘ ((IccLeftChart 0 1).extend I₁).symm)
      (range I₁) ((IccLeftChart 0 1).extend I₁ q) = -ContinuousLinearMap.id ℝ Euc1 := by
  have hlt : 0 < q.val := hR
  have hgt : q.val < 1 := hL
  have heq : ((IccRightChart 0 1).extend I₁ ∘ ((IccLeftChart 0 1).extend I₁).symm) =ᶠ[𝓝[range I₁]
      ((IccLeftChart 0 1).extend I₁ q)] (fun y : Euc1 => WithLp.toLp 2 (fun _ : Fin (0 + 1) => 1 - y 0)) := by
    have hnb : {y : Euc1 | 0 < y 0 ∧ y 0 < 1} ∈ 𝓝 ((IccLeftChart 0 1).extend I₁ q) :=
      ((isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ 0)).inter
        (isOpen_Iio.preimage (PiLp.continuous_apply 2 _ 0))).mem_nhds
        ⟨by simpa [IccLeftChart] using hlt, by simpa [IccLeftChart] using hgt⟩
    filter_upwards [nhdsWithin_le_nhds hnb] with y ⟨hy0, hy1⟩
    apply PiLp.ext; intro i; rw [Subsingleton.elim i 0]
    have hsym : (((I₁).symm y).val 0) = y 0 := icc_halfSpace_symm_zero hy0.le
    change 1 - min (((I₁).symm y).val 0 + 0) 1 = 1 - y 0
    rw [hsym, add_zero, min_eq_left hy1.le]
  let c1 : Euc1 := WithLp.toLp 2 (fun _ : Fin (0 + 1) => (1 : ℝ))
  have hfd : HasFDerivWithinAt (fun y : Euc1 => WithLp.toLp 2 (fun _ : Fin (0 + 1) => 1 - y 0))
      (-ContinuousLinearMap.id ℝ Euc1) (range I₁) ((IccLeftChart 0 1).extend I₁ q) := by
    have hfun : (fun y : Euc1 => WithLp.toLp 2 (fun _ : Fin (0 + 1) => 1 - y 0)) =
        (fun y : Euc1 => c1 - y) := by
      funext y; apply PiLp.ext; intro i; rw [Subsingleton.elim i 0]; rfl
    rw [hfun]
    simpa using (hasFDerivWithinAt_id ((IccLeftChart 0 1).extend I₁ q) (range I₁)).const_sub c1
  have hval : ((IccRightChart 0 1).extend I₁ (((IccLeftChart 0 1).extend I₁).symm
      ((IccLeftChart 0 1).extend I₁ q))) =
      WithLp.toLp 2 (fun _ : Fin (0 + 1) => 1 - ((IccLeftChart 0 1).extend I₁ q) 0) := by
    apply PiLp.ext; intro i; rw [Subsingleton.elim i 0]
    have hsym : (((I₁).symm ((IccLeftChart 0 1).extend I₁ q)).val 0) = q.val := by
      simpa [IccLeftChart] using icc_halfSpace_symm_zero (y := (IccLeftChart 0 1).extend I₁ q)
        (by change 0 ≤ q.val - 0; linarith [q.2.1])
    change 1 - min (((I₁).symm ((IccLeftChart 0 1).extend I₁ q)).val 0 + 0) 1 = 1 - (q.val - 0)
    rw [hsym, add_zero, sub_zero, min_eq_left hgt.le]
  rw [heq.fderivWithin_eq hval,
    hfd.fderivWithin ((modelWithCornersEuclideanHalfSpace (0 + 1)).uniqueDiffOn _ (mem_range_self _))]

/-- Transition derivative from `IccRightChart 0 1` to `IccLeftChart 0 1` is `-id`. -/
private lemma icc_fderivWithin_right_to_left {q : Icc01}
    (hL : q ∈ (IccLeftChart 0 1).source) (hR : q ∈ (IccRightChart 0 1).source) :
    fderivWithin ℝ ((IccLeftChart 0 1).extend I₁ ∘ ((IccRightChart 0 1).extend I₁).symm)
      (range I₁) ((IccRightChart 0 1).extend I₁ q) = -ContinuousLinearMap.id ℝ Euc1 := by
  have hlt : 0 < q.val := hR
  have hgt : q.val < 1 := hL
  have heq : ((IccLeftChart 0 1).extend I₁ ∘ ((IccRightChart 0 1).extend I₁).symm) =ᶠ[𝓝[range I₁]
      ((IccRightChart 0 1).extend I₁ q)] (fun y : Euc1 => WithLp.toLp 2 (fun _ : Fin (0 + 1) => 1 - y 0)) := by
    have hnb : {y : Euc1 | 0 < y 0 ∧ y 0 < 1} ∈ 𝓝 ((IccRightChart 0 1).extend I₁ q) :=
      ((isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ 0)).inter
        (isOpen_Iio.preimage (PiLp.continuous_apply 2 _ 0))).mem_nhds
        ⟨by change 0 < 1 - q.val; linarith, by change 1 - q.val < 1; linarith⟩
    filter_upwards [nhdsWithin_le_nhds hnb] with y ⟨hy0, hy1⟩
    apply PiLp.ext; intro i; rw [Subsingleton.elim i 0]
    have hsym : (((I₁).symm y).val 0) = y 0 := icc_halfSpace_symm_zero hy0.le
    change max (1 - ((I₁).symm y).val 0) 0 - 0 = 1 - y 0
    rw [hsym, sub_zero, max_eq_left (by linarith)]
  let c1 : Euc1 := WithLp.toLp 2 (fun _ : Fin (0 + 1) => (1 : ℝ))
  have hfd : HasFDerivWithinAt (fun y : Euc1 => WithLp.toLp 2 (fun _ : Fin (0 + 1) => 1 - y 0))
      (-ContinuousLinearMap.id ℝ Euc1) (range I₁) ((IccRightChart 0 1).extend I₁ q) := by
    have hfun : (fun y : Euc1 => WithLp.toLp 2 (fun _ : Fin (0 + 1) => 1 - y 0)) =
        (fun y : Euc1 => c1 - y) := by
      funext y; apply PiLp.ext; intro i; rw [Subsingleton.elim i 0]; rfl
    rw [hfun]
    simpa using (hasFDerivWithinAt_id ((IccRightChart 0 1).extend I₁ q) (range I₁)).const_sub c1
  have hval : ((IccLeftChart 0 1).extend I₁ (((IccRightChart 0 1).extend I₁).symm
      ((IccRightChart 0 1).extend I₁ q))) =
      WithLp.toLp 2 (fun _ : Fin (0 + 1) => 1 - ((IccRightChart 0 1).extend I₁ q) 0) := by
    apply PiLp.ext; intro i; rw [Subsingleton.elim i 0]
    have hsym : (((I₁).symm ((IccRightChart 0 1).extend I₁ q)).val 0) = 1 - q.val := by
      simpa [IccRightChart] using icc_halfSpace_symm_zero (y := (IccRightChart 0 1).extend I₁ q)
        (by change 0 ≤ 1 - q.val; linarith [q.2.2])
    change max (1 - ((I₁).symm ((IccRightChart 0 1).extend I₁ q)).val 0) 0 - 0 = 1 - (1 - q.val)
    rw [hsym, sub_zero, max_eq_left (by linarith)]
  rw [heq.fderivWithin_eq hval,
    hfd.fderivWithin ((modelWithCornersEuclideanHalfSpace (0 + 1)).uniqueDiffOn _ (mem_range_self _))]

private lemma icc_coordChange_eq_id_or_neg_id (p q : Icc01)
    (hp : q ∈ (chartAt (EuclideanHalfSpace (0 + 1)) p).source) :
    ((tangentBundleCore I₁ Icc01).coordChange (achart (EuclideanHalfSpace (0 + 1)) q)
        (achart (EuclideanHalfSpace (0 + 1)) p) q = ContinuousLinearMap.id ℝ Euc1) ∨
    ((tangentBundleCore I₁ Icc01).coordChange (achart (EuclideanHalfSpace (0 + 1)) q)
        (achart (EuclideanHalfSpace (0 + 1)) p) q = -ContinuousLinearMap.id ℝ Euc1) := by
  by_cases h1 : q.val < 1 <;> by_cases h2 : p.val < 1
  · left
    have hch : achart (EuclideanHalfSpace (0 + 1)) q = achart (EuclideanHalfSpace (0 + 1)) p := by
      ext1; simp [achart, chartAt, h1, h2]
    rw [hch]
    apply ContinuousLinearMap.ext; intro v
    have hq_mem : q ∈ (achart (EuclideanHalfSpace (0 + 1)) p).1.source := by
      simpa [achart, chartAt, h2, IccLeftChart] using h1
    exact (tangentBundleCore I₁ Icc01).coordChange_self _ q hq_mem v
  · right
    have hq_r : q ∈ (IccRightChart 0 1).source := by
      simpa [chartAt, h2] using hp
    have hL : (achart (EuclideanHalfSpace (0 + 1)) q).1 = IccLeftChart 0 1 := by
      simp [achart, chartAt, h1]
    have hR : (achart (EuclideanHalfSpace (0 + 1)) p).1 = IccRightChart 0 1 := by
      simp [achart, chartAt, h2]
    rw [tangentBundleCore_coordChange, hL, hR]
    exact icc_fderivWithin_left_to_right h1 hq_r
  · right
    have hp1 : q.val < 1 := by simpa [chartAt, h2, IccLeftChart] using hp
    exact absurd hp1 h1
  · left
    have hch : achart (EuclideanHalfSpace (0 + 1)) q = achart (EuclideanHalfSpace (0 + 1)) p := by
      ext1; simp [achart, chartAt, h1, h2]
    rw [hch]
    apply ContinuousLinearMap.ext; intro v
    have hq_mem : q ∈ (achart (EuclideanHalfSpace (0 + 1)) p).1.source := by
      have : (0 : ℝ) < q.val := by linarith [not_lt.mp h1]
      simpa [achart, chartAt, h2, IccRightChart] using this
    exact (tangentBundleCore I₁ Icc01).coordChange_self _ q hq_mem v

private lemma icc_coordChange_eq_id_or_neg_id' (p q : Icc01)
    (hp : q ∈ (chartAt (EuclideanHalfSpace (0 + 1)) p).source) :
    ((tangentBundleCore I₁ Icc01).coordChange (achart (EuclideanHalfSpace (0 + 1)) p)
        (achart (EuclideanHalfSpace (0 + 1)) q) q = ContinuousLinearMap.id ℝ Euc1) ∨
    ((tangentBundleCore I₁ Icc01).coordChange (achart (EuclideanHalfSpace (0 + 1)) p)
        (achart (EuclideanHalfSpace (0 + 1)) q) q = -ContinuousLinearMap.id ℝ Euc1) := by
  by_cases h1 : q.val < 1 <;> by_cases h2 : p.val < 1
  · left
    have hch : achart (EuclideanHalfSpace (0 + 1)) p = achart (EuclideanHalfSpace (0 + 1)) q := by
      ext1; simp [achart, chartAt, h1, h2]
    rw [hch]
    apply ContinuousLinearMap.ext; intro v
    have hq_mem : q ∈ (achart (EuclideanHalfSpace (0 + 1)) q).1.source := by
      rw [show (achart (EuclideanHalfSpace (0 + 1)) q).1 = IccLeftChart 0 1 by
        simp [achart, chartAt, h1]]
      exact h1
    exact (tangentBundleCore I₁ Icc01).coordChange_self _ q hq_mem v
  · right
    have hq_r : q ∈ (IccRightChart 0 1).source := by
      simpa [chartAt, h2] using hp
    have hL : (achart (EuclideanHalfSpace (0 + 1)) q).1 = IccLeftChart 0 1 := by
      simp [achart, chartAt, h1]
    have hR : (achart (EuclideanHalfSpace (0 + 1)) p).1 = IccRightChart 0 1 := by
      simp [achart, chartAt, h2]
    rw [tangentBundleCore_coordChange, hR, hL]
    exact icc_fderivWithin_right_to_left h1 hq_r
  · right
    have hp1 : q.val < 1 := by simpa [chartAt, h2, IccLeftChart] using hp
    exact absurd hp1 h1
  · left
    have hch : achart (EuclideanHalfSpace (0 + 1)) p = achart (EuclideanHalfSpace (0 + 1)) q := by
      ext1; simp [achart, chartAt, h1, h2]
    rw [hch]
    apply ContinuousLinearMap.ext; intro v
    have hq_mem : q ∈ (achart (EuclideanHalfSpace (0 + 1)) q).1.source := by
      have : (0 : ℝ) < q.val := by linarith [not_lt.mp h1]
      simpa [achart, chartAt, h1, IccRightChart] using this
    exact (tangentBundleCore I₁ Icc01).coordChange_self _ q hq_mem v

/-- Constant-coordinate pseudo-Riemannian metric `σ dt²` on `[0, 1]`. -/
private def iccMetric (σ : ℝ) (hσ : σ ≠ 0) : PseudoRiemannianMetric I₁ Icc01 where
  form _ := iccBilin σ
  smooth_form := by
    intro p
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    have hconst : ContMDiffAt I₁ 𝓘(ℝ, Euc1 →L[ℝ] Euc1 →L[ℝ] ℝ) ∞
        (fun _ : Icc01 => iccBilin σ) p := contMDiffAt_const
    refine hconst.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (EuclideanHalfSpace (0 + 1)) p).open_source.mem_nhds
      (mem_chart_source _ p)] with q hq
    ext u v
    have hbq : q ∈ (trivializationAt Euc1 (TangentSpace I₁) p).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet] using hq
    change (ContinuousLinearMap.inCoordinates Euc1 (TangentSpace I₁) (Euc1 →L[ℝ] ℝ)
      (fun x => TangentSpace I₁ x →L[ℝ] ℝ) p q p q (iccBilin σ)) u v = iccBilin σ u v
    have hbase : q ∈ (trivializationAt (Euc1 →L[ℝ] ℝ)
        (fun x => TangentSpace I₁ x →L[ℝ] ℝ) p).baseSet := by
      change q ∈ (trivializationAt Euc1 (TangentSpace I₁) p).baseSet ∩
        (trivializationAt ℝ (fun _ => ℝ) p).baseSet
      exact ⟨hbq, Set.mem_univ _⟩
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_apply, hbase,
      hom_trivializationAt_apply]
    simp only [ite_true, ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_apply]
    simp
    change (iccBilin σ
      ((trivializationAt Euc1 (TangentSpace I₁) p).symmL ℝ q u))
      ((trivializationAt Euc1 (TangentSpace I₁) p).symmL ℝ q v) = iccBilin σ u v
    rw [TangentBundle.symmL_trivializationAt_eq_core hq]
    rcases icc_coordChange_eq_id_or_neg_id' p q hq with hpos | hneg
    · rw [hpos]; rfl
    · rw [hneg]; change iccBilin σ (-u) (-v) = iccBilin σ u v; simp [iccBilin_apply]
  symmetric _ u v := by
    let u' : Euc1 := u
    let v' : Euc1 := v
    change iccBilin σ u' v' = iccBilin σ v' u'
    simp only [iccBilin_apply]; ring
  nondegenerate _ := by
    intro u v huv
    let u' : Euc1 := u
    let v' : Euc1 := v
    apply PiLp.ext
    intro i
    rw [Subsingleton.elim i 0]
    have h := congrArg (fun L : Euc1 →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) huv
    change iccBilin σ u' (EuclideanSpace.single 0 1) =
      iccBilin σ v' (EuclideanSpace.single 0 1) at h
    rw [iccBilin_apply, iccBilin_apply] at h
    simp only [EuclideanSpace.single, PiLp.single_apply, ite_true, mul_one] at h
    exact mul_left_cancel₀ hσ h

/-- Smooth vector field `X(t) = t ∂_t` on `[0, 1]`, expressed in the left chart as `y ↦ y` and
in the right chart as `y ↦ y - 1`. -/
private def iccVecField : PseudoRiemannianMetric.TangentField I₁ Icc01 := fun p =>
  if p.val < 1 then WithLp.toLp 2 (fun _ => p.val) else WithLp.toLp 2 (fun _ => -p.val)

private lemma iccVecField_smooth : ContMDiff I₁ (𝓡∂ (0 + 1)).tangent 1 (T% iccVecField) := by
  intro p
  rw [contMDiffAt_section]
  have he_ext : ContMDiffAt I₁ 𝓘(ℝ, Euc1) 1
      ((chartAt (EuclideanHalfSpace (0 + 1)) p).extend I₁) p :=
    (((chartAt (EuclideanHalfSpace (0 + 1)) p).contMDiffOn_extend (I := I₁) (n := ∞)
      (IsManifold.chart_mem_maximalAtlas p)).contMDiffAt
      ((chartAt (EuclideanHalfSpace (0 + 1)) p).open_source.mem_nhds
        (mem_chart_source _ p))).of_le (show (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by simp)
  by_cases hp : p.val < 1
  · have hch : chartAt (EuclideanHalfSpace (0 + 1)) p = IccLeftChart 0 1 := by
      simp [chartAt, hp]
    refine he_ext.congr_of_eventuallyEq ?_
    filter_upwards [(IccLeftChart 0 1).open_source.mem_nhds hp] with q hq
    have hq' : q.val < 1 := hq
    have hach : achart (EuclideanHalfSpace (0 + 1)) q = achart (EuclideanHalfSpace (0 + 1)) p := by
      ext1; simp [achart, chartAt, hp, hq']
    have hcc : (tangentBundleCore I₁ Icc01).coordChange (achart (EuclideanHalfSpace (0 + 1)) q)
        (achart (EuclideanHalfSpace (0 + 1)) p) q = ContinuousLinearMap.id ℝ Euc1 := by
      rw [hach]
      apply ContinuousLinearMap.ext; intro v
      have hq_mem : q ∈ (achart (EuclideanHalfSpace (0 + 1)) p).1.source := by
        rw [show (achart (EuclideanHalfSpace (0 + 1)) p).1 = IccLeftChart 0 1 by
          simp [achart, chartAt, hp]]
        exact hq'
      exact (tangentBundleCore I₁ Icc01).coordChange_self _ q hq_mem v
    change (trivializationAt Euc1 (TangentSpace I₁) p ⟨q, iccVecField q⟩).2 = _
    rw [show (trivializationAt Euc1 (TangentSpace I₁) p ⟨q, iccVecField q⟩).2 =
        (tangentBundleCore I₁ Icc01).coordChange (achart (EuclideanHalfSpace (0 + 1)) q)
          (achart (EuclideanHalfSpace (0 + 1)) p) q (iccVecField q) from rfl, hcc]
    apply PiLp.ext; intro i; rw [Subsingleton.elim i 0]
    simp [hch, iccVecField, hq', IccLeftChart]
  · have hch : chartAt (EuclideanHalfSpace (0 + 1)) p = IccRightChart 0 1 := by
      simp [chartAt, hp]
    let c1 : Euc1 := WithLp.toLp 2 (fun _ : Fin (0 + 1) => (1 : ℝ))
    have hsub_md : ContMDiffAt 𝓘(ℝ, Euc1) 𝓘(ℝ, Euc1) 1 (fun y : Euc1 => y - c1)
        ((chartAt (EuclideanHalfSpace (0 + 1)) p).extend I₁ p) :=
      (((contDiff_id (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).sub contDiff_const).contDiffAt.contMDiffAt).of_le
        (show (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by simp)
    refine (hsub_md.comp p he_ext).congr_of_eventuallyEq ?_
    filter_upwards [(IccRightChart 0 1).open_source.mem_nhds (by linarith [not_lt.mp hp] :
        (0 : ℝ) < p.val)] with q hq
    change (trivializationAt Euc1 (TangentSpace I₁) p ⟨q, iccVecField q⟩).2 = _
    rw [show (trivializationAt Euc1 (TangentSpace I₁) p ⟨q, iccVecField q⟩).2 =
        (tangentBundleCore I₁ Icc01).coordChange (achart (EuclideanHalfSpace (0 + 1)) q)
          (achart (EuclideanHalfSpace (0 + 1)) p) q (iccVecField q) from rfl]
    by_cases hq1 : q.val < 1
    · have hL : (achart (EuclideanHalfSpace (0 + 1)) q).1 = IccLeftChart 0 1 := by
        simp [achart, chartAt, hq1]
      have hR : (achart (EuclideanHalfSpace (0 + 1)) p).1 = IccRightChart 0 1 := by
        simp [achart, chartAt, hp]
      have hcc : (tangentBundleCore I₁ Icc01).coordChange (achart (EuclideanHalfSpace (0 + 1)) q)
          (achart (EuclideanHalfSpace (0 + 1)) p) q = -ContinuousLinearMap.id ℝ Euc1 := by
        rw [tangentBundleCore_coordChange, hL, hR]
        exact icc_fderivWithin_left_to_right hq1 hq
      rw [hcc]
      apply PiLp.ext; intro i; rw [Subsingleton.elim i 0]
      simp [hch, iccVecField, hq1, IccRightChart, c1]
    · have hach : achart (EuclideanHalfSpace (0 + 1)) q = achart (EuclideanHalfSpace (0 + 1)) p := by
        ext1; simp [achart, chartAt, hp, hq1]
      have hcc : (tangentBundleCore I₁ Icc01).coordChange (achart (EuclideanHalfSpace (0 + 1)) q)
          (achart (EuclideanHalfSpace (0 + 1)) p) q = ContinuousLinearMap.id ℝ Euc1 := by
        rw [hach]
        apply ContinuousLinearMap.ext; intro v
        have hq_mem : q ∈ (achart (EuclideanHalfSpace (0 + 1)) p).1.source := by
          rw [show (achart (EuclideanHalfSpace (0 + 1)) p).1 = IccRightChart 0 1 by
            simp [achart, chartAt, hp]]
          exact hq
        exact (tangentBundleCore I₁ Icc01).coordChange_self _ q hq_mem v
      rw [hcc]
      apply PiLp.ext; intro i; rw [Subsingleton.elim i 0]
      simp [hch, iccVecField, hq1, IccRightChart, c1]

private lemma icc_mfderiv_extend_symm (i : Icc01) {y : Euc1}
    (hy : y ∈ ((chartAt (EuclideanHalfSpace (0 + 1)) i).extend I₁).target) :
    mfderiv[range I₁] ((chartAt (EuclideanHalfSpace (0 + 1)) i).extend I₁).symm y =
      (tangentBundleCore I₁ Icc01).coordChange (achart (EuclideanHalfSpace (0 + 1)) i)
        (achart (EuclideanHalfSpace (0 + 1)) (((chartAt (EuclideanHalfSpace (0 + 1)) i).extend I₁).symm y))
        (((chartAt (EuclideanHalfSpace (0 + 1)) i).extend I₁).symm y) := by
  let e := chartAt (EuclideanHalfSpace (0 + 1)) i
  set p : Icc01 := (e.extend I₁).symm y
  have hright : e.extend I₁ p = y := (e.extend I₁).right_inv hy
  have hmd : MDifferentiableWithinAt 𝓘(ℝ, Euc1) I₁ (e.extend I₁).symm (range I₁) y :=
    (contMDiffWithinAt_extend_symm_range' (IsManifold.chart_mem_maximalAtlas i) hy).mdifferentiableWithinAt
      (by simp)
  rw [tangentBundleCore_coordChange, show (achart (EuclideanHalfSpace (0 + 1)) i).1 = e from rfl,
    hright, mfderivWithin, ite_eq_left hmd]
  apply ContinuousLinearMap.ext; intro v
  dsimp only [ContinuousLinearMap.comp_apply, tangentSpaceCastModel]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, modelWithCornersSelf_coe, Set.range_id, Set.preimage_id,
    Set.inter_univ, id_eq]
  rfl

private lemma icc_mfderiv_extend_apply (e : OpenPartialHomeomorph Icc01 (EuclideanHalfSpace (0 + 1)))
    (he : e ∈ IsManifold.maximalAtlas I₁ ∞ Icc01)
    {p : Icc01} (hp : p ∈ e.source) (v : TangentSpace I₁ p) :
    mfderiv I₁ 𝓘(ℝ, Euc1) (e.extend I₁) p v =
      fderivWithin ℝ (e.extend I₁ ∘ ((chartAt (EuclideanHalfSpace (0 + 1)) p).extend I₁).symm)
        (range I₁) ((chartAt (EuclideanHalfSpace (0 + 1)) p).extend I₁ p) v := by
  have hmd : MDifferentiableAt I₁ 𝓘(ℝ, Euc1) (e.extend I₁) p :=
    ((e.contMDiffOn_extend (I := I₁) he).contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt
      (by simp)
  rw [mfderiv, ite_eq_left hmd]
  rfl

private lemma iccMetric_density_chart (σ : ℝ) (hσ : σ ≠ 0) (i : Icc01)
    {y : Euc1} (hy : y ∈ ((chartAt (EuclideanHalfSpace (0 + 1)) i).extend I₁).target) :
    chartVolumeDensity (iccMetric σ hσ) (chartAt (EuclideanHalfSpace (0 + 1)) i) y =
      Real.sqrt |σ| := by
  let e := chartAt (EuclideanHalfSpace (0 + 1)) i
  set p : Icc01 := (e.extend I₁).symm y
  have hps : p ∈ e.source := (e.extend_source (I := I₁)) ▸ (e.extend I₁).map_target hy
  have hgram : chartGram (iccMetric σ hσ) e y = Matrix.of fun _ _ => σ := by
    ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    have hcc := icc_coordChange_eq_id_or_neg_id' i p hps
    have hmf := icc_mfderiv_extend_symm i hy
    change iccBilin σ (mfderiv[range I₁] (e.extend I₁).symm y (EuclideanSpace.single 0 1))
      (mfderiv[range I₁] (e.extend I₁).symm y (EuclideanSpace.single 0 1)) = σ
    rw [hmf]
    rcases hcc with hpos | hneg
    · rw [hpos]
      change iccBilin σ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = σ
      rw [iccBilin_apply]; simp [EuclideanSpace.single]
    · rw [hneg]
      change iccBilin σ (-EuclideanSpace.single 0 1) (-EuclideanSpace.single 0 1) = σ
      rw [iccBilin_apply]; simp [EuclideanSpace.single]
  unfold chartVolumeDensity
  rw [hgram]; simp [Matrix.det_unique]

private lemma iccMetric_div_eq_one (σ : ℝ) (hσ : σ ≠ 0) :
    ∀ p : Icc01, metricDivergence (iccMetric σ hσ) iccVecField p = 1 := by
  intro p
  unfold metricDivergence chartDivergence
  have hpos : 0 < Real.sqrt |σ| := Real.sqrt_pos.mpr (abs_pos.mpr hσ)
  have hp_src := mem_chart_source (EuclideanHalfSpace (0 + 1)) p
  have hp_t := ((chartAt (EuclideanHalfSpace (0 + 1)) p).extend I₁).map_source
    (((chartAt (EuclideanHalfSpace (0 + 1)) p).extend_source (I := I₁)).symm ▸ hp_src)
  rw [iccMetric_density_chart σ hσ p hp_t, Fin.sum_univ_one]
  by_cases hp : p.val < 1
  · have hch : chartAt (EuclideanHalfSpace (0 + 1)) p = IccLeftChart 0 1 := by
      simp [chartAt, hp]
    have hdens : ∀ y ∈ ((IccLeftChart 0 1).extend I₁).target,
        chartVolumeDensity (iccMetric σ hσ) (IccLeftChart 0 1) y = Real.sqrt |σ| := fun y hy => by
      simpa [hch] using iccMetric_density_chart σ hσ p (by simpa [hch] using hy)
    have hcv : ∀ y ∈ ((IccLeftChart 0 1).extend I₁).target,
        chartVecCoord (IccLeftChart 0 1) iccVecField y 0 = y 0 := by
      intro y hy
      have hsym : (((I₁).symm y).val 0) = y 0 := icc_halfSpace_symm_zero hy.1
      have hy1 : y 0 < 1 := by
        have h2 : (((I₁).symm y).val 0) < 1 := by simpa [IccLeftChart] using hy.2
        linarith
      set q : Icc01 := ((IccLeftChart 0 1).extend I₁).symm y
      have hq_val : q.val = y 0 := by
        change min (((I₁).symm y).val 0 + 0) 1 = y 0
        rw [hsym, add_zero, min_eq_left hy1.le]
      have hq_lt : q.val < 1 := by linarith
      have hq_ch : chartAt (EuclideanHalfSpace (0 + 1)) q = IccLeftChart 0 1 := by
        simp [chartAt, hq_lt]
      have hq_src : q ∈ (IccLeftChart 0 1).source := hq_lt
      unfold chartVecCoord
      rw [icc_mfderiv_extend_apply (IccLeftChart 0 1)
        (by rw [← hch]; exact IsManifold.chart_mem_maximalAtlas p) hq_src, hq_ch]
      have hq_t : ((IccLeftChart 0 1).extend I₁ q) ∈ ((IccLeftChart 0 1).extend I₁).target :=
        ((IccLeftChart 0 1).extend I₁).map_source
          (((IccLeftChart 0 1).extend_source (I := I₁)).symm ▸ hq_src)
      have hev_id : ((IccLeftChart 0 1).extend I₁ ∘ ((IccLeftChart 0 1).extend I₁).symm) =ᶠ[𝓝[range I₁]
          ((IccLeftChart 0 1).extend I₁ q)] id := by
        filter_upwards [extend_target_mem_nhdsWithin_range (IccLeftChart 0 1) hq_t] with z hz
        exact ((IccLeftChart 0 1).extend I₁).right_inv hz
      have hval_id : ((IccLeftChart 0 1).extend I₁ (((IccLeftChart 0 1).extend I₁).symm
          ((IccLeftChart 0 1).extend I₁ q))) = ((IccLeftChart 0 1).extend I₁ q) :=
        ((IccLeftChart 0 1).extend I₁).right_inv hq_t
      have hfd_id : fderivWithin ℝ id (range I₁) ((IccLeftChart 0 1).extend I₁ q) =
          ContinuousLinearMap.id ℝ Euc1 :=
        fderivWithin_id ((modelWithCornersEuclideanHalfSpace (0 + 1)).uniqueDiffOn _ (mem_range_self _))
      rw [hev_id.fderivWithin_eq hval_id, hfd_id]
      let vq : Euc1 := iccVecField q
      change vq 0 = y 0
      simp [vq, iccVecField, hq_val, hy1]
    rw [hch] at hp_t ⊢
    have hev : (fun y : Euc1 => chartVolumeDensity (iccMetric σ hσ) (IccLeftChart 0 1) y *
          chartVecCoord (IccLeftChart 0 1) iccVecField y 0) =ᶠ[𝓝[range I₁]
            ((IccLeftChart 0 1).extend I₁ p)]
        (fun y : Euc1 => Real.sqrt |σ| * y 0) := by
      filter_upwards [extend_target_mem_nhdsWithin_range (IccLeftChart 0 1) hp_t] with y hy
      rw [hdens y hy, hcv y hy]
    have hval : chartVolumeDensity (iccMetric σ hσ) (IccLeftChart 0 1)
          ((IccLeftChart 0 1).extend I₁ p) *
        chartVecCoord (IccLeftChart 0 1) iccVecField ((IccLeftChart 0 1).extend I₁ p) 0 =
        Real.sqrt |σ| * ((IccLeftChart 0 1).extend I₁ p) 0 := by
      rw [hdens _ hp_t, hcv _ hp_t]
    rw [hev.fderivWithin_eq hval]
    have hfd : HasFDerivWithinAt (fun y : Euc1 => Real.sqrt |σ| * y 0)
        (Real.sqrt |σ| • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (0 + 1)))
        (range I₁) ((IccLeftChart 0 1).extend I₁ p) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (0 + 1))).hasFDerivWithinAt).const_mul (Real.sqrt |σ|)
    rw [hfd.fderivWithin ((modelWithCornersEuclideanHalfSpace (0 + 1)).uniqueDiffOn _ (mem_range_self _))]
    simp [EuclideanSpace.single, inv_mul_cancel₀ hpos.ne']
  · have hch : chartAt (EuclideanHalfSpace (0 + 1)) p = IccRightChart 0 1 := by
      simp [chartAt, hp]
    have hdens : ∀ y ∈ ((IccRightChart 0 1).extend I₁).target,
        chartVolumeDensity (iccMetric σ hσ) (IccRightChart 0 1) y = Real.sqrt |σ| := fun y hy => by
      simpa [hch] using iccMetric_density_chart σ hσ p (by simpa [hch] using hy)
    have hcv : ∀ y ∈ ((IccRightChart 0 1).extend I₁).target,
        chartVecCoord (IccRightChart 0 1) iccVecField y 0 = y 0 - 1 := by
      intro y hy
      have hsym : (((I₁).symm y).val 0) = y 0 := icc_halfSpace_symm_zero hy.1
      have hy1 : y 0 < 1 := by
        have h2 : (((I₁).symm y).val 0) < 1 := by simpa [IccRightChart] using hy.2
        linarith
      set q : Icc01 := ((IccRightChart 0 1).extend I₁).symm y
      have hq_val : q.val = 1 - y 0 := by
        change max (1 - ((I₁).symm y).val 0) 0 = 1 - y 0
        rw [hsym, max_eq_left (by linarith)]
      have hq_pos : 0 < q.val := by linarith
      have hq_src : q ∈ (IccRightChart 0 1).source := hq_pos
      unfold chartVecCoord
      rw [icc_mfderiv_extend_apply (IccRightChart 0 1)
        (by rw [← hch]; exact IsManifold.chart_mem_maximalAtlas p) hq_src]
      by_cases hq_lt : q.val < 1
      · have hq_ch : chartAt (EuclideanHalfSpace (0 + 1)) q = IccLeftChart 0 1 := by
          simp [chartAt, hq_lt]
        rw [hq_ch, icc_fderivWithin_left_to_right hq_lt hq_src]
        let vq : Euc1 := iccVecField q
        change -vq 0 = y 0 - 1
        simp only [vq, iccVecField, hq_lt]
        change -q.val = y 0 - 1
        linarith
      · have hq_ch : chartAt (EuclideanHalfSpace (0 + 1)) q = IccRightChart 0 1 := by
          simp [chartAt, hq_lt]
        rw [hq_ch]
        have hq_t : ((IccRightChart 0 1).extend I₁ q) ∈ ((IccRightChart 0 1).extend I₁).target :=
          ((IccRightChart 0 1).extend I₁).map_source
            (((IccRightChart 0 1).extend_source (I := I₁)).symm ▸ hq_src)
        have hev_id : ((IccRightChart 0 1).extend I₁ ∘ ((IccRightChart 0 1).extend I₁).symm) =ᶠ[𝓝[range I₁]
            ((IccRightChart 0 1).extend I₁ q)] id := by
          filter_upwards [extend_target_mem_nhdsWithin_range (IccRightChart 0 1) hq_t] with z hz
          exact ((IccRightChart 0 1).extend I₁).right_inv hz
        have hval_id : ((IccRightChart 0 1).extend I₁ (((IccRightChart 0 1).extend I₁).symm
            ((IccRightChart 0 1).extend I₁ q))) = ((IccRightChart 0 1).extend I₁ q) :=
          ((IccRightChart 0 1).extend I₁).right_inv hq_t
        have hfd_id : fderivWithin ℝ id (range I₁) ((IccRightChart 0 1).extend I₁ q) =
            ContinuousLinearMap.id ℝ Euc1 :=
          fderivWithin_id ((modelWithCornersEuclideanHalfSpace (0 + 1)).uniqueDiffOn _ (mem_range_self _))
        rw [hev_id.fderivWithin_eq hval_id, hfd_id]
        let vq : Euc1 := iccVecField q
        change vq 0 = y 0 - 1
        simp only [vq, iccVecField, hq_lt]
        change -q.val = y 0 - 1
        linarith
    rw [hch] at hp_t ⊢
    have hev : (fun y : Euc1 => chartVolumeDensity (iccMetric σ hσ) (IccRightChart 0 1) y *
          chartVecCoord (IccRightChart 0 1) iccVecField y 0) =ᶠ[𝓝[range I₁]
            ((IccRightChart 0 1).extend I₁ p)]
        (fun y : Euc1 => Real.sqrt |σ| * (y 0 - 1)) := by
      filter_upwards [extend_target_mem_nhdsWithin_range (IccRightChart 0 1) hp_t] with y hy
      rw [hdens y hy, hcv y hy]
    have hval : chartVolumeDensity (iccMetric σ hσ) (IccRightChart 0 1)
          ((IccRightChart 0 1).extend I₁ p) *
        chartVecCoord (IccRightChart 0 1) iccVecField ((IccRightChart 0 1).extend I₁ p) 0 =
        Real.sqrt |σ| * (((IccRightChart 0 1).extend I₁ p) 0 - 1) := by
      rw [hdens _ hp_t, hcv _ hp_t]
    rw [hev.fderivWithin_eq hval]
    have hfd : HasFDerivWithinAt (fun y : Euc1 => Real.sqrt |σ| * (y 0 - 1))
        (Real.sqrt |σ| • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (0 + 1)))
        (range I₁) ((IccRightChart 0 1).extend I₁ p) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (0 + 1))).hasFDerivWithinAt).sub_const 1).const_mul
        (Real.sqrt |σ|)
    rw [hfd.fderivWithin ((modelWithCornersEuclideanHalfSpace (0 + 1)).uniqueDiffOn _ (mem_range_self _))]
    simp [EuclideanSpace.single, inv_mul_cancel₀ hpos.ne']

private lemma iccMetric_integral_one (σ : ℝ) (hσ : σ ≠ 0) (habs : |σ| = 1) :
    ∫ _, (1 : ℝ) ∂(metricVolumeMeasure (iccMetric σ hσ)) = 1 := by
  obtain ⟨ρ, s, hsub, hfin⟩ := exists_finite_chart_partition (I := I₁) (M := Icc01)
  rw [metricVolumeMeasure_integral_eq_sum_chartIntegral (I := I₁) (M := Icc01)
    admissibleModel_halfSpace (iccMetric σ hσ)
    (fun i _ => IsManifold.chart_mem_maximalAtlas i) hsub hfin
    (continuous_const (y := (1 : ℝ)))]
  have hsqrt1 : Real.sqrt |σ| = 1 := by rw [habs, Real.sqrt_one]
  let clamp : ℝ → Icc01 := fun t => ⟨min (max t 0) 1, by
    constructor
    · exact le_min (le_max_right t 0) (by norm_num)
    · exact min_le_right _ 1⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk ((continuous_id.max continuous_const).min continuous_const) _
  let e1 : Euc1 ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin (0 + 1) → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin (0 + 1)) ℝ)
  have hmp : MeasurePreserving e1 volume volume :=
    (volume_preserving_funUnique (Fin (0 + 1)) ℝ).comp (PiLp.volume_preserving_ofLp (Fin (0 + 1)))
  have he1_apply : ∀ y : Euc1, e1 y = y 0 := fun _ => rfl
  have hterm : ∀ i ∈ s,
      ∫ y in ((chartAt (EuclideanHalfSpace (0 + 1)) i).extend I₁).target,
        chartVolumeDensity (iccMetric σ hσ) (chartAt (EuclideanHalfSpace (0 + 1)) i) y *
          (ρ i (((chartAt (EuclideanHalfSpace (0 + 1)) i).extend I₁).symm y) * 1) ∂volume =
      ∫ t in Ico (0 : ℝ) 1, ρ i (clamp t) ∂volume := by
    intro i _
    have hcongr : ∫ y in ((chartAt (EuclideanHalfSpace (0 + 1)) i).extend I₁).target,
        chartVolumeDensity (iccMetric σ hσ) (chartAt (EuclideanHalfSpace (0 + 1)) i) y *
          (ρ i (((chartAt (EuclideanHalfSpace (0 + 1)) i).extend I₁).symm y) * 1) ∂volume =
      ∫ y in ((chartAt (EuclideanHalfSpace (0 + 1)) i).extend I₁).target,
        ρ i (((chartAt (EuclideanHalfSpace (0 + 1)) i).extend I₁).symm y) ∂volume :=
      setIntegral_congr_fun (measurableSet_extend_target _) fun y hy => by
        rw [iccMetric_density_chart σ hσ i hy, hsqrt1, one_mul, mul_one]
    rw [hcongr]
    by_cases hi : i.val < 1
    · have hch : chartAt (EuclideanHalfSpace (0 + 1)) i = IccLeftChart 0 1 := by
        simp [chartAt, hi]
      rw [hch]
      have htgt : ((IccLeftChart 0 1).extend I₁).target = e1 ⁻¹' Ico (0 : ℝ) 1 := by
        ext y
        simp only [OpenPartialHomeomorph.extend_target, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_Ico, he1_apply, range_modelWithCornersEuclideanHalfSpace, halfSpaceSet]
        constructor
        · rintro ⟨hy2, hy0⟩
          have hsym := icc_halfSpace_symm_zero hy0
          have hy1 : (((I₁).symm y).val 0) < 1 := by simpa [IccLeftChart] using hy2
          exact ⟨hy0, by linarith⟩
        · rintro ⟨hy0, hy1⟩
          refine ⟨?_, hy0⟩
          have hsym := icc_halfSpace_symm_zero hy0
          change (((I₁).symm y).val 0) < 1 - 0
          linarith
      have hfn : ∀ y : Euc1, y ∈ ((IccLeftChart 0 1).extend I₁).target →
          ρ i (((IccLeftChart 0 1).extend I₁).symm y) = ρ i (clamp (e1 y)) := by
        intro y hy
        congr 1
        apply Subtype.ext
        have hy0 : 0 ≤ y 0 := hy.1
        have hsym : (((I₁).symm y).val 0) = y 0 := icc_halfSpace_symm_zero hy0
        have hy1 : y 0 < 1 := by
          have h2 : (((I₁).symm y).val 0) < 1 := by simpa [IccLeftChart] using hy.2
          linarith
        change min (((I₁).symm y).val 0 + 0) 1 = min (max (y 0) 0) 1
        rw [hsym, add_zero, max_eq_left hy0]
      rw [setIntegral_congr_fun (measurableSet_extend_target _) hfn, htgt,
        hmp.setIntegral_preimage_emb e1.measurableEmbedding (fun t => ρ i (clamp t)) (Ico 0 1)]
    · have hch : chartAt (EuclideanHalfSpace (0 + 1)) i = IccRightChart 0 1 := by
        simp [chartAt, hi]
      rw [hch]
      have htgt : ((IccRightChart 0 1).extend I₁).target = e1 ⁻¹' Ico (0 : ℝ) 1 := by
        ext y
        simp only [OpenPartialHomeomorph.extend_target, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_Ico, he1_apply, range_modelWithCornersEuclideanHalfSpace, halfSpaceSet]
        constructor
        · rintro ⟨hy2, hy0⟩
          have hsym := icc_halfSpace_symm_zero hy0
          have hy1 : (((I₁).symm y).val 0) < 1 := by simpa [IccRightChart] using hy2
          exact ⟨hy0, by linarith⟩
        · rintro ⟨hy0, hy1⟩
          refine ⟨?_, hy0⟩
          have hsym := icc_halfSpace_symm_zero hy0
          change (((I₁).symm y).val 0) < 1 - 0
          linarith
      have hfn : ∀ y : Euc1, y ∈ ((IccRightChart 0 1).extend I₁).target →
          ρ i (((IccRightChart 0 1).extend I₁).symm y) = ρ i (clamp (1 - e1 y)) := by
        intro y hy
        congr 1
        apply Subtype.ext
        have hy0 : 0 ≤ y 0 := hy.1
        have hsym : (((I₁).symm y).val 0) = y 0 := icc_halfSpace_symm_zero hy0
        have hy1 : y 0 < 1 := by
          have h2 : (((I₁).symm y).val 0) < 1 := by simpa [IccRightChart] using hy.2
          linarith
        change max (1 - ((I₁).symm y).val 0) 0 = min (max (1 - y 0) 0) 1
        rw [hsym, max_eq_left (by linarith : 0 ≤ 1 - y 0), min_eq_left (by linarith : 1 - y 0 ≤ 1)]
      rw [setIntegral_congr_fun (measurableSet_extend_target _) hfn, htgt,
        hmp.setIntegral_preimage_emb e1.measurableEmbedding
          (fun t => ρ i (clamp (1 - t))) (Ico 0 1)]
      rw [setIntegral_congr_set Ico_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_comp_sub_left (fun t => ρ i (clamp t)) (1 : ℝ),
        show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 0 = 1 by norm_num,
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        setIntegral_congr_set Ico_ae_eq_Ioc.symm]
  rw [Finset.sum_congr rfl hterm]
  have hint : ∀ i ∈ s, IntegrableOn (fun t : ℝ => ρ i (clamp t)) (Ico (0 : ℝ) 1) volume :=
    fun i _ => (((ρ i).contMDiff.continuous.comp hclamp_cont).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ico_subset_Icc_self
  rw [← integral_finsetSum s hint]
  simp_rw [hfin, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ico]
  norm_num

/-- Non-vacuity witness for the Riemannian divergence theorem on `[0, 1]` with `g = dx²` and
`X(t) = t ∂_t`: both the volume integral and the boundary flux integral equal `1 ≠ 0`. -/
theorem riemannian_divergence_witness_Icc :
    ∃ (g : PseudoRiemannianMetric I₁ Icc01)
      (X : PseudoRiemannianMetric.TangentField I₁ Icc01),
      IsRiemannian g ∧
      ContMDiff I₁ (𝓡∂ (0 + 1)).tangent 1 (T% X) ∧
      (∫ x, metricDivergence g X x ∂(metricVolumeMeasure g) = 1) ∧
      (∫ x, g.form x (X x) (outwardUnitNormal g x) ∂(boundaryMeasure g) = 1) ∧
      (∀ p ∈ (𝓡∂ (0 + 1)).boundary Icc01, boundarySign g p = 1) := by
  let g := iccMetric 1 one_ne_zero
  have hR : IsRiemannian g := fun p u hu => by
    let u' : Euc1 := u
    have hu0 : u' 0 ≠ 0 := fun h => hu (PiLp.ext fun i => by rw [Subsingleton.elim i 0]; exact h)
    change 0 < iccBilin 1 u' u'
    rw [iccBilin_apply, one_mul, ← sq]
    exact sq_pos_of_ne_zero hu0
  have hvol : ∫ x, metricDivergence g iccVecField x ∂(metricVolumeMeasure g) = 1 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x => iccMetric_div_eq_one 1 one_ne_zero x)]
    exact iccMetric_integral_one 1 one_ne_zero (by norm_num)
  refine ⟨g, iccVecField, hR, iccVecField_smooth, hvol, ?_,
    fun p hp => boundarySign_eq_one_of_isRiemannian g hR hp⟩
  rw [← riemannian_divergence_theorem g hR iccVecField_smooth, hvol]

/-- Non-vacuity witness for the Lorentzian divergence theorem on `[0, 1]` with `g = -dt²`,
`boundarySign = -1`, and `X(t) = t ∂_t`: both sides equal `1 ≠ 0`. -/
theorem lorentzian_divergence_witness_Icc :
    ∃ (g : LorentzianMetric I₁ Icc01)
      (X : PseudoRiemannianMetric.TangentField I₁ Icc01),
      HasNonNullBoundary g.toPseudoRiemannianMetric ∧
      ContMDiff I₁ (𝓡∂ (0 + 1)).tangent 1 (T% X) ∧
      (∀ p ∈ (𝓡∂ (0 + 1)).boundary Icc01, boundarySign g.toPseudoRiemannianMetric p = -1) ∧
      (∫ x, metricDivergence g.toPseudoRiemannianMetric X x
          ∂(metricVolumeMeasure g.toPseudoRiemannianMetric) = 1) ∧
      (∫ x, boundarySign g.toPseudoRiemannianMetric x *
            g.form x (X x) (outwardUnitNormal g.toPseudoRiemannianMetric x)
          ∂(boundaryMeasure g.toPseudoRiemannianMetric) = 1) := by
  let g0 := iccMetric (-1) (by norm_num)
  let g : LorentzianMetric I₁ Icc01 :=
    { toPseudoRiemannianMetric := g0
      index_one := fun _ =>
        ⟨EuclideanSpace.single 0 1,
          by change iccBilin (-1) (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = -1
             rw [iccBilin_apply]; simp [EuclideanSpace.single],
          fun u h0 hne => by
            exfalso; apply hne; apply PiLp.ext; intro i; rw [Subsingleton.elim i 0]
            let u' : Euc1 := u
            change iccBilin (-1) (EuclideanSpace.single 0 1) u' = 0 at h0
            rw [iccBilin_apply] at h0
            change u' 0 = 0
            simpa [EuclideanSpace.single] using h0⟩ }
  have hnn : HasNonNullBoundary g0 :=
    (hasNonNullBoundary_iff_det_ne_zero g0).mpr fun _ _ _ _ => by
      rw [Matrix.det_fin_zero]; exact one_ne_zero
  have hsign : ∀ p ∈ (𝓡∂ (0 + 1)).boundary Icc01, boundarySign g0 p = -1 := fun p hp => by
    rcases boundarySign_eq_one_or_neg_one g0 hnn hp with h1 | hneg
    · exfalso
      have hle : g0.form p (outwardUnitNormal g0 p) (outwardUnitNormal g0 p) ≤ 0 := by
        let ν : Euc1 := outwardUnitNormal g0 p
        change iccBilin (-1) ν ν ≤ 0
        rw [iccBilin_apply, ← sq]
        linarith [sq_nonneg (ν 0)]
      change g0.form p (outwardUnitNormal g0 p) (outwardUnitNormal g0 p) = 1 at h1
      linarith
    · exact hneg
  have hvol : ∫ x, metricDivergence g0 iccVecField x ∂(metricVolumeMeasure g0) = 1 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x => iccMetric_div_eq_one (-1) (by norm_num) x)]
    exact iccMetric_integral_one (-1) (by norm_num) (by norm_num)
  refine ⟨g, iccVecField, hnn, iccVecField_smooth, hsign, hvol, ?_⟩
  rw [← lorentzian_divergence_theorem g hnn iccVecField_smooth, hvol]

end NonVacuityWitnesses

end TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
