module

public import TruthMines.Results.ParticleHorizonInextendibility.Statement
import TruthMines.Core.Geometry.Lorentzian.FlatModelConnection
import TruthMines.Core.Geometry.Lorentzian.MGHD.IsometryRigidity
import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.GlobalMaximum
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Flat 4D Minkowski Open-Subdomain Engine & Critical `p = 1` Pure-Vacuum Milne-Cone Boundary Witness

Provides:
1. Shared flat 4D Minkowski infrastructure `(Vec4, etaSmooth4, etaExt4)` with `etaSmooth4.IsVacuum`,
   `HasWeakChartDerivativesInLpLoc4 p etaExt4` for all `p : ℝ≥0∞` (including `p = ⊤` and `p = 1`),
   open-subdomain restriction `(etaOpenMetric4 U, etaOpenTimeOrient4 U)` with automatic
   `(etaOpenMetric4 U).IsVacuum`, proper `C⁰ ∩ W^{1,p}_loc` embedding `Subtype.val : U → Vec4`,
   and global hyperbolicity on Minkowski-causally-convex open domains `U ⊆ Vec4`.
2. **Part 3 — Critical `p = 1` Pure-Vacuum Milne-Cone Boundary Witness
   (`exists_milne_cone_vacuum_witness`)**: Closed-form critical `p = 1` 4D pure Einstein vacuum
   (`g.IsVacuum`) Milne cone on `(0, 1) × ℝ³` with `¬ IntegrableOn (fun τ => τ⁻¹) (Ioo 0 1)`,
   `h_sp τ x i j = τ ^ 2 * ((if i = j then 1 else 0) - x i * x j / (1 + ‖x‖ ^ 2))`,
   `τ`-uniformly bounded local spatial-derivative ratios `M₀`, determinant collapse `det h_sp ≤ τ⁶`,
   and global quadratic-radial coercivity, embedding smoothly (`s = ⊤`) into `(Vec4, etaExt4)` with
   `(0 : Vec4) ∈ futureBoundary4`—showing that the coupled reciprocal-scale `L¹` integrability
   assumptions (`a_min⁻¹ ∈ L¹` and `(1 + M_sp) / a_min ∈ L¹`) cannot be dropped across the general
   contracting-collar class.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.Results.ParticleHorizonInextendibility

open TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4 (
  spatialProj4 joinTimeSpatial4 joinTimeSpatial4_zero spatialProj4_joinTimeSpatial4)

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)

/-! ## Section 1: Flat 4D Minkowski Space `(Vec4, etaSmooth4, etaExt4)` -/

@[simp] lemma single_vec_apply {n : ℕ} (i j : Fin n) (r : ℝ) :
    (EuclideanSpace.single i r : EuclideanSpace ℝ (Fin n)) j = if j = i then r else 0 := by
  simp [EuclideanSpace.single]

@[simp] lemma basisVec4_apply' (μ ν : Fin 4) :
    (basisVec4 μ) ν = if ν = μ then (1 : ℝ) else 0 := by
  simp [basisVec4]

/-- Continuous bilinear form `-u₀ v₀ + u₁ v₁ + u₂ v₂ + u₃ v₃` on `Vec4`. -/
def etaBilin4 : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ :=
  -(EuclideanSpace.proj (0 : Fin 4)).smulRight (EuclideanSpace.proj (0 : Fin 4)) +
    ∑ i : Fin 3, (EuclideanSpace.proj i.succ).smulRight (EuclideanSpace.proj i.succ)

lemma etaBilin4_apply (u v : Vec4) :
    etaBilin4 u v = -(u 0 * v 0) + ∑ i : Fin 3, u i.succ * v i.succ := by
  simp [etaBilin4, Fin.sum_univ_three]

lemma etaBilin4_symm (u v : Vec4) : etaBilin4 u v = etaBilin4 v u := by
  simp [etaBilin4_apply, mul_comm]

lemma etaBilin4_basis (μ ν : Fin 4) :
    etaBilin4 (basisVec4 μ) (basisVec4 ν) =
      if μ = 0 ∧ ν = 0 then (-1 : ℝ) else if μ = ν then 1 else 0 := by
  fin_cases μ <;> fin_cases ν <;> simp [etaBilin4_apply, Fin.sum_univ_three]

lemma etaBilin4_self_eq (u : Vec4) :
    etaBilin4 u u = -(u 0) ^ 2 + ‖spatialProj4 u‖ ^ 2 := by
  rw [etaBilin4_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [spatialProj4, Real.norm_eq_abs, sq_abs]
  ring

lemma etaBilin4_injective : Function.Injective etaBilin4 := by
  intro u₁ u₂ h
  ext μ
  have hsub : etaBilin4 (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
  have heval : ∀ w : Vec4, etaBilin4 (u₁ - u₂) w = 0 := fun w => by rw [hsub]; rfl
  fin_cases μ <;> dsimp
  · have h0 := heval (basisVec4 0)
    simp [etaBilin4_apply] at h0
    linarith
  · have h1 := heval (basisVec4 1)
    simp [etaBilin4_apply, Fin.sum_univ_three] at h1
    linarith
  · have h2 := heval (basisVec4 2)
    simp [etaBilin4_apply, Fin.sum_univ_three] at h2
    linarith
  · have h3 := heval (basisVec4 3)
    simp [etaBilin4_apply, Fin.sum_univ_three] at h3
    linarith

lemma etaBilin4_lorentzian_signature (u : Vec4)
    (h_orth : etaBilin4 (basisVec4 0) u = 0) (hu_ne : u ≠ 0) :
    0 < etaBilin4 u u := by
  have hu0 : u 0 = 0 := by
    simp [etaBilin4_apply] at h_orth
    linarith
  rw [etaBilin4_self_eq, hu0]
  have hsp_ne : spatialProj4 u ≠ 0 := by
    intro hsp
    apply hu_ne
    ext μ
    fin_cases μ
    · simpa using hu0
    · exact congrArg (fun x : Vec3 => x 0) hsp
    · exact congrArg (fun x : Vec3 => x 1) hsp
    · exact congrArg (fun x : Vec3 => x 2) hsp
  have hpos : 0 < ‖spatialProj4 u‖ := norm_pos_iff.mpr hsp_ne
  nlinarith

/-- Smooth flat Minkowski metric on `Vec4`. -/
def etaSmooth4 : LorentzianMetric I₄ Vec4 where
  form _ := etaBilin4
  smooth_form := by
    intro x
    rw [contMDiffAt_section]
    convert (contMDiffAt_const (c := etaBilin4)) using 1
    funext y
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    simp [ContinuousLinearMap.inCoordinates, hom_trivializationAt_apply,
      Trivialization.linearMapAt_apply]
    rfl
  symmetric _ := etaBilin4_symm
  nondegenerate _ := etaBilin4_injective
  index_one _ := ⟨basisVec4 0, by
    change etaBilin4 (basisVec4 0) (basisVec4 0) = -1
    rw [etaBilin4_basis]
    simp,
    fun u horth hne => etaBilin4_lorentzian_signature u horth hne⟩

@[simp] lemma etaSmooth4_form_apply (x : Vec4) (u v : TangentSpace I₄ x) :
    etaSmooth4.form x u v = etaBilin4 u v := rfl

/-- `etaSmooth4` is a 4D pure Einstein vacuum metric (`Ric(η) = 0`). -/
lemma etaSmooth4_isVacuum : etaSmooth4.IsVacuum :=
  ⟨AtlasConnection.chosenFlat (E := Vec4) (M := Vec4),
    AtlasConnection.chosenFlat_model_compatible_constant etaSmooth4.toPseudoRiemannianMetric
      (fun p q => by ext u v; rfl),
    AtlasConnection.chosenFlat_torsion,
    AtlasConnection.chosenFlat_model_contMDiffOn,
    AtlasConnection.chosenFlat_model_ricci_zero⟩

/-- Continuous Lorentzian metric wrapper for flat 4D Minkowski space `Vec4`. -/
def etaExt4 : ContinuousLorentzianMetric4 Vec4 where
  form := etaSmooth4.form
  continuous_form := etaSmooth4.smooth_form.continuous
  symmetric := etaSmooth4.symmetric
  nondegenerate := etaSmooth4.nondegenerate
  index_one := etaSmooth4.index_one

@[simp] lemma etaExt4_form_apply (x : Vec4) (u v : TangentSpace I₄ x) :
    etaExt4.form x u v = etaBilin4 u v := rfl

lemma cMetricInChart4_etaExt4_refl (y : Vec4) (μ ν : Fin 4) :
    cMetricInChart4 etaExt4 (OpenPartialHomeomorph.refl Vec4) y μ ν =
      if μ = 0 ∧ ν = 0 then (-1 : ℝ) else if μ = ν then 1 else 0 := by
  have hc : OpenPartialHomeomorph.refl Vec4 ∈ IsManifold.maximalAtlas I₄ ∞ Vec4 := by
    rw [← chartAt_self_eq (H := Vec4) (x := y)]
    exact IsManifold.chart_mem_maximalAtlas y
  have hf : ∀ σ : Fin 4,
      (AtlasChart.field (OpenPartialHomeomorph.refl Vec4) (basisVec4 σ) y : Vec4) =
        basisVec4 σ := by
    intro σ
    have hr := AtlasChart.rate (OpenPartialHomeomorph.refl Vec4) hc (Set.mem_univ y)
      (@id Vec4) (basisVec4 σ)
    rw [mfderiv_id] at hr
    change AtlasChart.field (OpenPartialHomeomorph.refl Vec4) (basisVec4 σ) y =
      (fderiv ℝ (fun z : Vec4 => z) y) (basisVec4 σ) at hr
    rw [fderiv_fun_id] at hr
    exact hr
  dsimp only [cMetricInChart4, ContinuousLorentzianMetric.chartComponents]
  rw [etaExt4_form_apply]
  change etaBilin4 (AtlasChart.field (OpenPartialHomeomorph.refl Vec4) (basisVec4 μ) y)
    (AtlasChart.field (OpenPartialHomeomorph.refl Vec4) (basisVec4 ν) y) = _
  rw [hf μ, hf ν, etaBilin4_basis]

private lemma c2_ibp_on_open_vec4
    {U : Set Vec4} (hU_open : IsOpen U) {F : Vec4 → ℝ} (hF : ContDiffOn ℝ 2 F U)
    {φ : Vec4 → ℝ} (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ U) (σ : Fin 4) :
    (∫ y : Vec4, F y * (fderiv ℝ φ y (basisVec4 σ))) =
      -(∫ y : Vec4, U.indicator (fun z => fderiv ℝ F z (basisVec4 σ)) y * φ y) := by
  let dF : Vec4 → ℝ := fun z => fderiv ℝ F z (basisVec4 σ)
  have hdF_cont : ContinuousOn dF U := by
    intro y hy
    have hFy : ContDiffAt ℝ 2 F y := hF.contDiffAt (hU_open.mem_nhds hy)
    exact ((hFy.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  let G : Vec4 → ℝ := U.indicator fun y => F y * φ y
  have hopen_c : IsOpen (tsupport φ)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport φ)
  have hG_c1 : ContDiff ℝ 1 G := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · have hev : G =ᶠ[𝓝 y] fun z => F z * φ z := by
        filter_upwards [hU_open.mem_nhds hy] with z hz
        exact Set.indicator_of_mem hz _
      exact (((hF.contDiffAt (hU_open.mem_nhds hy)).of_le (by norm_num)).mul
        (hφ_smooth.contDiffAt.of_le (by simp))).congr_of_eventuallyEq hev
    · have hy_not : y ∉ tsupport φ := fun hts => hy (hφ_sub hts)
      have hev : G =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen_c.mem_nhds hy_not] with z hz
        have hz0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
        by_cases hzU : z ∈ U
        · simp [G, Set.indicator_of_mem hzU, hz0]
        · simp [G, Set.indicator_of_notMem hzU]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hG_supp : HasCompactSupport G := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_supp fun y hy => ?_
    rw [Function.mem_support] at hy
    by_contra hnot
    have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hnot
    by_cases hyU : y ∈ U
    · simp [G, Set.indicator_of_mem hyU, h0] at hy
    · simp [G, Set.indicator_of_notMem hyU] at hy
  obtain ⟨KG, hG_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hG_supp hG_c1 one_ne_zero
  have hibp := LipschitzWith.integral_lineDeriv_mul_eq (μ := (volume : Measure Vec4))
    (LipschitzWith.const (1 : ℝ)) hG_lip hG_supp (-basisVec4 σ)
  have hlhs0 : ∫ x : Vec4, lineDeriv ℝ (fun _ : Vec4 => (1 : ℝ)) x (-basisVec4 σ) * G x = 0 := by
    have h0 : ∀ x : Vec4, lineDeriv ℝ (fun _ : Vec4 => (1 : ℝ)) x (-basisVec4 σ) = 0 :=
      fun x => (differentiableAt_const (1 : ℝ)).lineDeriv_eq_fderiv.trans (by simp)
    simp [h0]
  rw [hlhs0, neg_neg] at hibp
  have hline_G : ∀ x : Vec4,
      lineDeriv ℝ G x (basisVec4 σ) * (1 : ℝ) =
        U.indicator dF x * φ x + F x * (fderiv ℝ φ x (basisVec4 σ)) := by
    intro x
    rw [mul_one, (hG_c1.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
    by_cases hxU : x ∈ U
    · have hev : G =ᶠ[𝓝 x] fun z => F z * φ z := by
        filter_upwards [hU_open.mem_nhds hxU] with z hz
        exact Set.indicator_of_mem hz _
      have hdF_x : DifferentiableAt ℝ F x :=
        (hF.contDiffAt (hU_open.mem_nhds hxU)).differentiableAt (by norm_num)
      have hdφ_x : DifferentiableAt ℝ φ x := hφ_smooth.differentiable (by simp) x
      rw [hev.fderiv_eq]
      change (fderiv ℝ (F * φ) x) (basisVec4 σ) = _
      rw [(hdF_x.hasFDerivAt.mul hdφ_x.hasFDerivAt).fderiv, Set.indicator_of_mem hxU]
      simp [dF, smul_eq_mul]
      ring
    · have hx_not : x ∉ tsupport φ := fun hts => hxU (hφ_sub hts)
      have hevG : G =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hopen_c.mem_nhds hx_not] with z hz
        have hz0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
        by_cases hzU : z ∈ U
        · simp [G, Set.indicator_of_mem hzU, hz0]
        · simp [G, Set.indicator_of_notMem hzU]
      have hevφ : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hopen_c.mem_nhds hx_not] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      rw [hevG.fderiv_eq, hevφ.fderiv_eq, Set.indicator_of_notMem hxU,
        image_eq_zero_of_notMem_tsupport hx_not]
      simp
  simp_rw [hline_G] at hibp
  have hint1 : Integrable (fun x : Vec4 => U.indicator dF x * φ x) volume := by
    have hcont : Continuous (fun x : Vec4 => U.indicator dF x * φ x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hxU : x ∈ U
      · have hev : (fun z => U.indicator dF z * φ z) =ᶠ[𝓝 x] fun z => dF z * φ z := by
          filter_upwards [hU_open.mem_nhds hxU] with z hz
          rw [Set.indicator_of_mem hz]
        exact ((hdF_cont.continuousAt (hU_open.mem_nhds hxU)).mul
          hφ_smooth.continuous.continuousAt).congr hev.symm
      · have hx_not : x ∉ tsupport φ := fun hts => hxU (hφ_sub hts)
        have hev : (fun z => U.indicator dF z * φ z) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hopen_c.mem_nhds hx_not] with z hz
          simp [image_eq_zero_of_notMem_tsupport hz]
        exact continuousAt_const.congr hev.symm
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hφ_supp fun y hy => ?_
    rw [Function.mem_support] at hy
    by_contra hnot
    simp [image_eq_zero_of_notMem_tsupport hnot] at hy
  have hint2 : Integrable (fun x : Vec4 => F x * (fderiv ℝ φ x (basisVec4 σ))) volume := by
    have hdφ_smooth : ContDiff ℝ ∞ (fun x : Vec4 => fderiv ℝ φ x (basisVec4 σ)) :=
      (hφ_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hcont : Continuous (fun x : Vec4 => F x * (fderiv ℝ φ x (basisVec4 σ))) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hxU : x ∈ U
      · exact ((hF.continuousOn.continuousAt (hU_open.mem_nhds hxU)).mul
          hdφ_smooth.continuous.continuousAt)
      · have hx_not : x ∉ tsupport φ := fun hts => hxU (hφ_sub hts)
        have hev : (fun z => F z * (fderiv ℝ φ z (basisVec4 σ))) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hopen_c.mem_nhds hx_not] with z hz
          have hevφ : φ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
            filter_upwards [hopen_c.mem_nhds hz] with w hw
            exact image_eq_zero_of_notMem_tsupport hw
          rw [hevφ.fderiv_eq]
          simp
        exact continuousAt_const.congr hev.symm
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hφ_supp fun y hy => ?_
    rw [Function.mem_support] at hy
    by_contra hnot
    have hevφ : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [hopen_c.mem_nhds hnot] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    rw [hevφ.fderiv_eq] at hy
    simp at hy
  have hadd := integral_add hint1 hint2
  linarith [hibp, hadd]

/-- Flat 4D Minkowski space `etaExt4` has weak chart derivatives in `L^p_loc` for every `p : ℝ≥0∞`
(in particular for both `p = ⊤` and `p = 1`). -/
lemma hasWeakChartDerivativesInLpLoc4_etaExt4 (p : ℝ≥0∞) :
    HasWeakChartDerivativesInLpLoc4 p etaExt4 := by
  intro c hc
  have hsymm_cd : ContDiffOn ℝ ∞ (c.symm : Vec4 → Vec4) c.target := by
    intro y hy
    exact (contMDiffAt_iff_contDiffAt.mp
      (contMDiffAt_symm_of_mem_maximalAtlas hc hy)).contDiffWithinAt
  have hF_cd : ∀ μ ν : Fin 4,
      ContDiffOn ℝ ∞ (fun y => cMetricInChart4 etaExt4 c y μ ν) c.target := by
    intro μ ν
    have hEq : Set.EqOn (fun y => cMetricInChart4 etaExt4 c y μ ν)
        (fun y => etaBilin4 (fderiv ℝ (c.symm : Vec4 → Vec4) y (basisVec4 μ))
          (fderiv ℝ (c.symm : Vec4 → Vec4) y (basisVec4 ν))) c.target := by
      intro y hy
      have hf : ∀ σ : Fin 4,
          AtlasChart.field c (basisVec4 σ) (c.symm y) =
            fderiv ℝ (c.symm : Vec4 → Vec4) y (basisVec4 σ) := by
        intro σ
        have hr := AtlasChart.rate c hc (c.map_target hy) (@id Vec4) (basisVec4 σ)
        rw [mfderiv_id, c.right_inv hy] at hr
        exact hr
      dsimp only [cMetricInChart4, ContinuousLorentzianMetric.chartComponents]
      rw [etaExt4_form_apply, hf μ, hf ν]
    refine ContDiffOn.congr ?_ hEq
    intro y hy
    have hy_cd : ContDiffAt ℝ ∞ (c.symm : Vec4 → Vec4) y :=
      hsymm_cd.contDiffAt (c.open_target.mem_nhds hy)
    have hdμ : ContDiffAt ℝ ∞
        (fun z => fderiv ℝ (c.symm : Vec4 → Vec4) z (basisVec4 μ)) y :=
      (hy_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hdν : ContDiffAt ℝ ∞
        (fun z => fderiv ℝ (c.symm : Vec4 → Vec4) z (basisVec4 ν)) y :=
      (hy_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact ((etaBilin4.contDiff.contDiffAt.comp y hdμ).clm_apply hdν).contDiffWithinAt
  let D : Fin 4 → Fin 4 → Fin 4 → Vec4 → ℝ := fun σ μ ν =>
    c.target.indicator fun y =>
      fderiv ℝ (fun z => cMetricInChart4 etaExt4 c z μ ν) y (basisVec4 σ)
  refine ⟨D, ?_, ?_⟩
  · intro K hK hK_sub σ μ ν
    have hD_cont : ContinuousOn (D σ μ ν) K := by
      have hEqK : Set.EqOn
          (fun y => fderiv ℝ (fun z => cMetricInChart4 etaExt4 c z μ ν) y (basisVec4 σ))
          (D σ μ ν) K := fun y hy => by
        dsimp [D]
        exact (Set.indicator_of_mem (hK_sub hy)
          (fun y => fderiv ℝ (fun z => cMetricInChart4 etaExt4 c z μ ν) y (basisVec4 σ))).symm
      refine ContinuousOn.congr ?_ hEqK.symm
      intro y hy
      have hy_cd : ContDiffAt ℝ ∞ (fun z => cMetricInChart4 etaExt4 c z μ ν) y :=
        (hF_cd μ ν).contDiffAt (c.open_target.mem_nhds (hK_sub hy))
      exact ((hy_cd.fderiv_right (m := ∞) (by simp)).clm_apply
        contDiffAt_const).continuousAt.continuousWithinAt
    have hbdd : ∃ C : ℝ, ∀ y ∈ K, ‖D σ μ ν y‖ ≤ C := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, fun _ hy => hy.elim⟩
      · obtain ⟨y₀, _, hy₀_max⟩ := hK.exists_isMaxOn hne hD_cont.norm
        exact ⟨‖D σ μ ν y₀‖, fun y hy => hy₀_max hy⟩
    obtain ⟨C, hC⟩ := hbdd
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact MemLp.of_bound (hD_cont.aestronglyMeasurable hK.measurableSet) C
      (ae_restrict_of_forall_mem hK.measurableSet hC)
  · intro φ hφ_smooth hφ_supp hφ_sub σ μ ν
    exact c2_ibp_on_open_vec4 c.open_target ((hF_cd μ ν).of_le (by simp))
      hφ_smooth hφ_supp hφ_sub σ

/-! ## Section 2: Flat Minkowski Open Subdomains `U : TopologicalSpace.Opens Vec4` -/

/-- Continuous linear map form of `spatialProj4 : Vec4 → Vec3`. -/
def spatialProjL4 : Vec4 →L[ℝ] Vec3 :=
  ∑ i : Fin 3, (EuclideanSpace.proj i.succ).smulRight (EuclideanSpace.single i (1 : ℝ))

lemma spatialProjL4_apply (y : Vec4) : spatialProjL4 y = spatialProj4 y := by
  ext k
  fin_cases k <;> simp [spatialProjL4, spatialProj4, Fin.sum_univ_three]

lemma open_frame4 (U : TopologicalSpace.Opens Vec4) {p x : U} (u : Vec4) :
    AtlasChart.field (chartAt Vec4 p) u x = u := by
  change (mfderiv I₄ I₄ (fun z : U => (z : Vec4)) x).inverse u = u
  have id_map : mfderiv I₄ I₄ (fun z : U => (z : Vec4)) x = ContinuousLinearMap.id ℝ Vec4 :=
    mfderiv_extChartAt_self (I := I₄) (x := x)
  rw [id_map]
  change (ContinuousLinearMap.id ℝ Vec4).inverse u = u
  rw [ContinuousLinearMap.inverse_id]
  rfl

private lemma open_triv_inv4 (U : TopologicalSpace.Opens Vec4) (p x : U) :
    (trivializationAt Vec4 (TangentSpace I₄) p).symmL ℝ x = (1 : Vec4 →L[ℝ] Vec4) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core
    (show x ∈ (chartAt Vec4 p).source from mem_chart_source Vec4 x)]
  apply ContinuousLinearMap.ext
  intro v
  have hach : achart Vec4 p = achart Vec4 x := Subtype.ext rfl
  rw [hach]
  exact (tangentBundleCore I₄ U).coordChange_self (achart Vec4 x) x (mem_chart_source Vec4 x) v

/-- Induced smooth flat Minkowski metric on an open subset `U : TopologicalSpace.Opens Vec4`. -/
def etaOpenMetric4 (U : TopologicalSpace.Opens Vec4) : LorentzianMetric I₄ U where
  form _ := etaBilin4
  smooth_form := by
    intro x
    rw [contMDiffAt_section]
    convert (contMDiffAt_const (c := etaBilin4)) using 1
    funext y
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    simp [ContinuousLinearMap.inCoordinates, hom_trivializationAt_apply, open_triv_inv4,
      Trivialization.linearMapAt_apply]
    split_ifs with hc
    · rfl
    · exact False.elim (hc ⟨mem_chart_source Vec4 y, Set.mem_univ _⟩)
  symmetric _ := etaBilin4_symm
  nondegenerate _ := etaBilin4_injective
  index_one _ := ⟨basisVec4 0, by
    change etaBilin4 (basisVec4 0) (basisVec4 0) = -1
    rw [etaBilin4_basis]
    simp,
    fun u horth hne => etaBilin4_lorentzian_signature u horth hne⟩

@[simp] lemma etaOpenMetric4_form_apply
    (U : TopologicalSpace.Opens Vec4) (x : U) (u v : TangentSpace I₄ x) :
    (etaOpenMetric4 U).form x u v = etaBilin4 u v := rfl

/-- Every open subset `(U, etaOpenMetric4 U)` of flat 4D Minkowski space satisfies the 4D pure
Einstein vacuum equations `(etaOpenMetric4 U).IsVacuum`. -/
lemma etaOpenMetric4_isVacuum (U : TopologicalSpace.Opens Vec4) :
    (etaOpenMetric4 U).IsVacuum := by
  refine MGHD.isVacuum_of_open_cover fun p => ?_
  let e : OpenPartialHomeomorph U Vec4 := chartAt Vec4 p
  have he : e ∈ IsManifold.maximalAtlas I₄ ∞ U := IsManifold.chart_mem_maximalAtlas p
  refine ⟨Vec4, inferInstance, inferInstance, inferInstance, etaSmooth4, e,
    mem_chart_source Vec4 p, ?_, etaSmooth4_isVacuum⟩
  refine ⟨fun q hq => (contMDiffAt_of_mem_maximalAtlas he hq).contMDiffWithinAt,
    fun z hz => (contMDiffAt_symm_of_mem_maximalAtlas he hz).contMDiffWithinAt, ?_⟩
  intro x _ v w
  have id_map : mfderiv I₄ I₄ (e : U → Vec4) x = ContinuousLinearMap.id ℝ Vec4 :=
    mfderiv_extChartAt_self (I := I₄) (x := x)
  rw [id_map]
  simp [etaOpenMetric4_form_apply]
  rfl

/-- Canonical future time-orientation `+∂_{x⁰}` (`basisVec4 0`) on `(U, etaOpenMetric4 U)`. -/
def etaOpenTimeOrient4 (U : TopologicalSpace.Opens Vec4) :
    TimeOrientation (etaOpenMetric4 U) where
  field _ := basisVec4 0
  continuous := continuous_iff_continuousAt.mpr fun p => by
    have h := (AtlasChart.field_smooth (chartAt Vec4 p) (IsManifold.chart_mem_maximalAtlas p)
      (basisVec4 0) (mem_chart_source Vec4 p)).continuousAt
    simpa only [open_frame4 U (p := p)] using h
  timelike _ := by
    rw [etaOpenMetric4_form_apply, etaBilin4_basis]
    norm_num

@[simp] lemma etaOpenTimeOrient4_field (U : TopologicalSpace.Opens Vec4) (x : U) :
    (etaOpenTimeOrient4 U).field x = (basisVec4 0 : Vec4) := rfl

/-- For any proper open subset `U ≠ Set.univ` of `Vec4`, the inclusion `Subtype.val : U → Vec4`
is a proper `C⁰ ∩ W^{1,p}_loc` Lorentzian extension into `(Vec4, etaExt4)` for every `p : ℝ≥0∞`. -/
lemma isProperC0W1pLocExtension4_etaOpenMetric4
    (U : TopologicalSpace.Opens Vec4) (hU_ne : (U : Set Vec4) ≠ Set.univ) (p : ℝ≥0∞) :
    IsProperC0W1pLocExtension4 p (etaOpenMetric4 U) etaExt4 (Subtype.val : U → Vec4) := by
  refine ⟨⟨?_, Subtype.val_injective, U.isOpen.isOpenMap_subtype_val, ?_, ?_⟩,
    hasWeakChartDerivativesInLpLoc4_etaExt4 p⟩
  · intro x
    exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
      (mem_chart_source Vec4 x)
  · simpa [Subtype.range_coe] using hU_ne
  · intro x u v
    have id_map : mfderiv I₄ I₄ (fun z : U => (z : Vec4)) x = ContinuousLinearMap.id ℝ Vec4 :=
      mfderiv_extChartAt_self (I := I₄) (x := x)
    rw [id_map]
    simp [etaOpenMetric4_form_apply]
    rfl

/-- Closed Minkowski causal diamond between `a, b : Vec4`. -/
def minkDiamond4 (a b : Vec4) : Set Vec4 :=
  {w : Vec4 | a 0 ≤ w 0 ∧ w 0 ≤ b 0 ∧
    ‖spatialProj4 w - spatialProj4 a‖ ≤ w 0 - a 0 ∧
    ‖spatialProj4 b - spatialProj4 w‖ ≤ b 0 - w 0}

lemma isCompact_minkDiamond4 (a b : Vec4) : IsCompact (minkDiamond4 a b) := by
  have c0 : Continuous fun w : Vec4 => w 0 :=
    (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous
  have csp : Continuous spatialProj4 := by
    have heq : spatialProj4 = ⇑spatialProjL4 := funext fun y => (spatialProjL4_apply y).symm
    rw [heq]
    exact spatialProjL4.continuous
  have hclosed : IsClosed (minkDiamond4 a b) :=
    (isClosed_le continuous_const c0).inter <|
      (isClosed_le c0 continuous_const).inter <|
        (isClosed_le (csp.sub continuous_const).norm (c0.sub continuous_const)).inter
          (isClosed_le (continuous_const.sub csp).norm (continuous_const.sub c0))
  have hbdd : Bornology.IsBounded (minkDiamond4 a b) := by
    rw [Metric.isBounded_iff_subset_closedBall a]
    let R : ℝ := 2 * max 0 (b 0 - a 0) + 1
    refine ⟨R, fun w ⟨ha0, hwb0, hsp_a, _⟩ => ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdt : 0 ≤ w 0 - a 0 := sub_nonneg.mpr ha0
    have hdt_le : w 0 - a 0 ≤ max 0 (b 0 - a 0) :=
      (sub_le_sub_right hwb0 (a 0)).trans (le_max_right _ _)
    have hsq : ‖w - a‖ ^ 2 = (w 0 - a 0) ^ 2 + ‖spatialProj4 w - spatialProj4 a‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [spatialProj4, Real.norm_eq_abs, sq_abs]
    have hle_sq : ‖w - a‖ ^ 2 ≤ (2 * max 0 (b 0 - a 0)) ^ 2 := by
      rw [hsq]
      have hsp_sq : ‖spatialProj4 w - spatialProj4 a‖ ^ 2 ≤ (w 0 - a 0) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hsp_a 2
      nlinarith [le_max_left (0 : ℝ) (b 0 - a 0)]
    have h1 := Real.sqrt_le_sqrt hle_sq
    rw [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (by positivity : 0 ≤ 2 * max 0 (b 0 - a 0))] at h1
    dsimp [R]
    linarith
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private lemma etaOpen_futureCausalAt_bounds (U : TopologicalSpace.Opens Vec4)
    {p : U} {v : Vec4}
    (hv : (etaOpenMetric4 U).FutureCausalAt ((etaOpenTimeOrient4 U).field p) v) :
    0 ≤ v 0 ∧ ‖spatialProj4 v‖ ≤ v 0 := by
  rcases hv with ⟨hvv, htv⟩
  rw [etaOpenMetric4_form_apply] at hvv
  rw [etaOpenMetric4_form_apply, etaOpenTimeOrient4_field] at htv
  have hv0 : 0 ≤ v 0 := by
    simp [etaBilin4_apply] at htv
    linarith
  rw [etaBilin4_self_eq] at hvv
  have hsq : ‖spatialProj4 v‖ ^ 2 ≤ (v 0) ^ 2 := by linarith
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hv0] at h1
  exact ⟨hv0, h1⟩

private lemma etaOpen_piece_trapping (U : TopologicalSpace.Opens Vec4)
    {a b : U} (c : SmoothCurvePiece I₄ a b)
    (hc : c.IsFutureCausal (etaOpenTimeOrient4 U)) :
    ∀ t ∈ Set.Icc c.start c.finish,
      a.1 0 ≤ (c.curve t).1 0 ∧ (c.curve t).1 0 ≤ b.1 0 ∧
      ‖spatialProj4 (c.curve t).1 - spatialProj4 a.1‖ ≤ (c.curve t).1 0 - a.1 0 ∧
      ‖spatialProj4 b.1 - spatialProj4 (c.curve t).1‖ ≤ b.1 0 - (c.curve t).1 0 := by
  let γ : ℝ → Vec4 := fun r => (c.curve r).1
  let vVel : ℝ → Vec4 := fun r => curveVelocity (I := I₄) c.curve r
  have hsub_cm : ContMDiff I₄ I₄ ∞ (fun z : U => (z : Vec4)) := fun x =>
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source Vec4 x)
  have hγ_hd : ∀ s ∈ Set.Icc c.start c.finish, HasDerivAt γ (vVel s) s := by
    intro s hs
    have hcm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ s :=
      hsub_cm.contMDiffAt.comp s (c.smooth s hs)
    have hd : DifferentiableAt ℝ γ s :=
      (contMDiffAt_iff_contDiffAt.mp hcm).differentiableAt (by simp)
    have hvel : vVel s = deriv γ s := by
      have hcomp := mfderiv_comp s (hsub_cm.contMDiffAt.mdifferentiableAt (by simp))
        ((c.smooth s hs).mdifferentiableAt (by simp))
      have hcomp1 := DFunLike.congr_fun hcomp ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s)
      have hid : mfderiv I₄ I₄ (fun z : U => (z : Vec4)) (c.curve s) =
          ContinuousLinearMap.id ℝ Vec4 :=
        mfderiv_extChartAt_self (I := I₄) (x := c.curve s)
      rw [hid] at hcomp1
      change mfderiv 𝓘(ℝ, ℝ) I₄ γ s ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s) = vVel s at hcomp1
      rw [mfderiv_eq_fderiv] at hcomp1
      change fderiv ℝ γ s (1 : ℝ) = vVel s at hcomp1
      rw [← hcomp1, hd.hasDerivAt.hasFDerivAt.fderiv]
      simp
    rw [hvel]
    exact hd.hasDerivAt
  have h0_hd : ∀ s ∈ Set.Icc c.start c.finish,
      HasDerivAt (fun r => (γ r) 0) ((vVel s) 0) s :=
    fun s hs => (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (hγ_hd s hs)
  have hsp_hd : ∀ s ∈ Set.Icc c.start c.finish,
      HasDerivAt (fun r => spatialProj4 (γ r)) (spatialProj4 (vVel s)) s := by
    intro s hs
    have heq : (fun r => spatialProj4 (γ r)) = fun r => spatialProjL4 (γ r) :=
      funext fun r => (spatialProjL4_apply (γ r)).symm
    rw [heq, ← spatialProjL4_apply (vVel s)]
    exact spatialProjL4.hasFDerivAt.comp_hasDerivAt s (hγ_hd s hs)
  have hinterval_bound : ∀ {s₁ s₂ : ℝ},
      s₁ ∈ Set.Icc c.start c.finish → s₂ ∈ Set.Icc c.start c.finish → s₁ ≤ s₂ →
      (γ s₁) 0 ≤ (γ s₂) 0 ∧
      ‖spatialProj4 (γ s₂) - spatialProj4 (γ s₁)‖ ≤ (γ s₂) 0 - (γ s₁) 0 := by
    intro s₁ s₂ hs₁ hs₂ hle
    have h0_mono : MonotoneOn (fun r => (γ r) 0) (Set.Icc c.start c.finish) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc c.start c.finish) ?_ ?_ ?_
      · intro s hs; exact (h0_hd s hs).continuousAt.continuousWithinAt
      · intro s hs; rw [interior_Icc] at hs
        exact (h0_hd s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
      · intro s hs; rw [interior_Icc] at hs
        have hs_icc : s ∈ Set.Icc c.start c.finish := ⟨hs.1.le, hs.2.le⟩
        rw [(h0_hd s hs_icc).deriv]
        exact (etaOpen_futureCausalAt_bounds U (hc s hs_icc).1).1
    refine ⟨h0_mono hs₁ hs₂ hle, ?_⟩
    by_cases hdiff : spatialProj4 (γ s₂) - spatialProj4 (γ s₁) = 0
    · rw [hdiff, norm_zero]
      linarith [h0_mono hs₁ hs₂ hle]
    · let Δ : Vec3 := spatialProj4 (γ s₂) - spatialProj4 (γ s₁)
      have hΔ_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr hdiff
      let ξ : Vec3 := ‖Δ‖⁻¹ • Δ
      have hξ_norm : ‖ξ‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΔ_pos.le), inv_mul_cancel₀ hΔ_pos.ne']
      let Lξ : Vec3 →L[ℝ] ℝ := innerSL ℝ ξ
      have hf_hd : ∀ s ∈ Set.Icc c.start c.finish,
          HasDerivAt (fun r => (γ r) 0 - @inner ℝ Vec3 _ ξ (spatialProj4 (γ r)))
            ((vVel s) 0 - @inner ℝ Vec3 _ ξ (spatialProj4 (vVel s))) s := by
        intro s hs
        exact (h0_hd s hs).sub (Lξ.hasFDerivAt.comp_hasDerivAt s (hsp_hd s hs))
      have hf_mono : MonotoneOn (fun r => (γ r) 0 - @inner ℝ Vec3 _ ξ (spatialProj4 (γ r)))
          (Set.Icc c.start c.finish) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc c.start c.finish) ?_ ?_ ?_
        · intro s hs; exact (hf_hd s hs).continuousAt.continuousWithinAt
        · intro s hs; rw [interior_Icc] at hs
          exact (hf_hd s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
        · intro s hs; rw [interior_Icc] at hs
          have hs_icc : s ∈ Set.Icc c.start c.finish := ⟨hs.1.le, hs.2.le⟩
          rw [(hf_hd s hs_icc).deriv]
          have hcs := real_inner_le_norm ξ (spatialProj4 (vVel s))
          rw [hξ_norm, one_mul] at hcs
          linarith [(etaOpen_futureCausalAt_bounds U (hc s hs_icc).1).2, hcs]
      have hcmp := hf_mono hs₁ hs₂ hle
      dsimp at hcmp
      have hinner_eq :
          @inner ℝ Vec3 _ ξ (spatialProj4 (γ s₂)) - @inner ℝ Vec3 _ ξ (spatialProj4 (γ s₁)) =
            ‖Δ‖ := by
        rw [← inner_sub_right]
        change @inner ℝ Vec3 _ (‖Δ‖⁻¹ • Δ) Δ = ‖Δ‖
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hΔ_pos.ne']
      linarith
  have hst : c.start ∈ Set.Icc c.start c.finish := ⟨le_rfl, c.ordered.le⟩
  have hfi : c.finish ∈ Set.Icc c.start c.finish := ⟨c.ordered.le, le_rfl⟩
  intro t ht
  obtain ⟨h1_0, h1_sp⟩ := hinterval_bound hst ht ht.1
  obtain ⟨h2_0, h2_sp⟩ := hinterval_bound ht hfi ht.2
  dsimp [γ] at h1_0 h1_sp h2_0 h2_sp
  rw [c.start_eq] at h1_0 h1_sp
  rw [c.finish_eq] at h2_0 h2_sp
  exact ⟨h1_0, h2_0, h1_sp, h2_sp⟩

private lemma etaOpen_chain_trapping (U : TopologicalSpace.Opens Vec4)
    {a b : U} (P : (etaOpenTimeOrient4 U).CausalChainWithin Set.univ a b) :
    a.1 0 ≤ b.1 0 ∧ ‖spatialProj4 b.1 - spatialProj4 a.1‖ ≤ b.1 0 - a.1 0 ∧
    ∀ y ∈ P.image, y.1 ∈ minkDiamond4 a.1 b.1 := by
  induction P with
  | nil _ =>
    refine ⟨le_rfl, by simp, fun y hy => ?_⟩
    simp only [TimeOrientation.CausalChainWithin.image, mem_singleton_iff] at hy
    subst hy
    simp [minkDiamond4]
  | @snoc q r prev c hc _ ih =>
    obtain ⟨haq0, haq_sp, hprev⟩ := ih
    have hfi : c.finish ∈ Set.Icc c.start c.finish := ⟨c.ordered.le, le_rfl⟩
    have hqr := etaOpen_piece_trapping U c hc c.finish hfi
    rw [c.finish_eq] at hqr
    have har0 : a.1 0 ≤ r.1 0 := haq0.trans hqr.1
    have har_sp : ‖spatialProj4 r.1 - spatialProj4 a.1‖ ≤ r.1 0 - a.1 0 := by
      calc ‖spatialProj4 r.1 - spatialProj4 a.1‖
          ≤ ‖spatialProj4 r.1 - spatialProj4 q.1‖ + ‖spatialProj4 q.1 - spatialProj4 a.1‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (r.1 0 - q.1 0) + (q.1 0 - a.1 0) := add_le_add hqr.2.2.1 haq_sp
        _ = r.1 0 - a.1 0 := by ring
    refine ⟨har0, har_sp, fun y hy => ?_⟩
    simp only [TimeOrientation.CausalChainWithin.image, mem_union, mem_image] at hy
    rcases hy with hy_prev | ⟨t, ht, rfl⟩
    · obtain ⟨hay0, hyq0, hay_sp, hqy_sp⟩ := hprev y hy_prev
      refine ⟨hay0, hyq0.trans hqr.1, hay_sp, ?_⟩
      calc ‖spatialProj4 r.1 - spatialProj4 y.1‖
          ≤ ‖spatialProj4 r.1 - spatialProj4 q.1‖ + ‖spatialProj4 q.1 - spatialProj4 y.1‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (r.1 0 - q.1 0) + (q.1 0 - y.1 0) := add_le_add hqr.2.2.1 hqy_sp
        _ = r.1 0 - y.1 0 := by ring
    · obtain ⟨hqt0, htr0, hqt_sp, hrt_sp⟩ := etaOpen_piece_trapping U c hc t ht
      refine ⟨haq0.trans hqt0, htr0, ?_, hrt_sp⟩
      calc ‖spatialProj4 (c.curve t).1 - spatialProj4 a.1‖
          ≤ ‖spatialProj4 (c.curve t).1 - spatialProj4 q.1‖ +
              ‖spatialProj4 q.1 - spatialProj4 a.1‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ((c.curve t).1 0 - q.1 0) + (q.1 0 - a.1 0) := add_le_add hqt_sp haq_sp
        _ = (c.curve t).1 0 - a.1 0 := by ring

lemma etaOpen_stronglyCausal (U : TopologicalSpace.Opens Vec4) :
    (etaOpenTimeOrient4 U).StronglyCausal := by
  intro x W hW hxW
  rw [Metric.isOpen_iff] at hW
  obtain ⟨ε, hε_pos, hballW⟩ := hW x hxW
  let δ : ℝ := ε / 5
  have hδ_pos : 0 < δ := div_pos hε_pos (by norm_num)
  refine ⟨Metric.ball x δ, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos,
    (Metric.ball_subset_ball (by dsimp [δ]; linarith)).trans hballW, ?_⟩
  intro a b ha hb P y hy
  apply hballW
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at ha hb ⊢
  obtain ⟨hab0, _, htr⟩ := etaOpen_chain_trapping U P
  obtain ⟨hay0, hyb0, hay_sp, _⟩ := htr y hy
  have hdt : b.1 0 - a.1 0 < 2 * δ := by
    have ha0 := (abs_le.mp (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a.1 - x.1) 0)).1
    have hb0 := (abs_le.mp (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b.1 - x.1) 0)).2
    linarith [ha, hb]
  have hya_sq : ‖y.1 - a.1‖ ^ 2 ≤ (2 * (b.1 0 - a.1 0)) ^ 2 := by
    have hsq : ‖y.1 - a.1‖ ^ 2 = (y.1 0 - a.1 0) ^ 2 + ‖spatialProj4 y.1 - spatialProj4 a.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [spatialProj4, Real.norm_eq_abs, sq_abs]
    rw [hsq]
    have h1 : (y.1 0 - a.1 0) ^ 2 ≤ (b.1 0 - a.1 0) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hay0) (by linarith [hyb0]) 2
    have h2 : ‖spatialProj4 y.1 - spatialProj4 a.1‖ ^ 2 ≤ (b.1 0 - a.1 0) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hay_sp.trans (by linarith [hyb0])) 2
    nlinarith
  have hya : ‖y.1 - a.1‖ ≤ 2 * (b.1 0 - a.1 0) := by
    have h1 := Real.sqrt_le_sqrt hya_sq
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (by linarith [hab0] : 0 ≤ 2 * (b.1 0 - a.1 0))] at h1
  calc ‖y.1 - x.1‖
      ≤ ‖y.1 - a.1‖ + ‖a.1 - x.1‖ := norm_sub_le_norm_sub_add_norm_sub y.1 a.1 x.1
    _ < 2 * (2 * δ) + δ := by linarith [hya, hdt, ha]
    _ = ε := by dsimp [δ]; ring

/-- Any open subset `U ⊆ Vec4` that is causally convex with respect to closed Minkowski causal
diamonds (`∀ a b ∈ U, minkDiamond4 a b ⊆ U`) is globally hyperbolic under `(etaOpenMetric4 U,
etaOpenTimeOrient4 U)`. -/
lemma isGloballyHyperbolic_etaOpenMetric4
    (U : TopologicalSpace.Opens Vec4)
    (hconv : ∀ a ∈ (U : Set Vec4), ∀ b ∈ (U : Set Vec4), minkDiamond4 a b ⊆ (U : Set Vec4)) :
    IsGloballyHyperbolicSpacetime4 (etaOpenMetric4 U) (etaOpenTimeOrient4 U) where
  strongly_causal := etaOpen_stronglyCausal U
  compact_diamonds a b := by
    let g := etaOpenMetric4 U
    let T := etaOpenTimeOrient4 U
    let D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : U → Type _) :=
      g.toPseudoRiemannianMetric.adjusted AtlasConnection.chosenFlat
    have hcompat : g.toPseudoRiemannianMetric.Compatible D :=
      g.toPseudoRiemannianMetric.adjusted_compatible AtlasConnection.chosenFlat
    have htor : D.torsion = 0 :=
      g.toPseudoRiemannianMetric.adjusted_torsion_free AtlasConnection.chosenFlat
        AtlasConnection.chosenFlat_torsion
    have hreg : ∀ W : Set U, IsOpen W → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun W :=
      g.toPseudoRiemannianMetric.compatible_torsionFree_smooth D hcompat htor
    have hsubU : minkDiamond4 a.1 b.1 ⊆ (U : Set Vec4) := hconv a.1 a.2 b.1 b.2
    let f_inc : minkDiamond4 a.1 b.1 → U := fun w => ⟨w.1, hsubU w.2⟩
    have hf_cont : Continuous f_inc := Continuous.subtype_mk continuous_subtype_val _
    have : CompactSpace (minkDiamond4 a.1 b.1) := isCompact_iff_compactSpace.mp
      (isCompact_minkDiamond4 a.1 b.1)
    let K_U : Set U := Set.range f_inc
    have hKU_comp : IsCompact K_U := isCompact_range hf_cont
    have hKU_mem : ∀ z : U, z ∈ K_U ↔ z.1 ∈ minkDiamond4 a.1 b.1 := by
      intro z
      constructor
      · rintro ⟨w, rfl⟩; exact w.2
      · intro hz; exact ⟨⟨z.1, hz⟩, rfl⟩
    obtain ⟨V, hV_comp, hV_real, hV_dom⟩ :=
      GeodesicExponential.exists_compact_weight_graph (etaOpen_stronglyCausal U)
        hreg hcompat htor hKU_comp
    let C_rel : Set (U × U) := (fun e : U × U × ℝ => (e.1, e.2.1)) '' V
    have hC_closed : IsClosed C_rel :=
      (hV_comp.image (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).isClosed
    have hdiamond_eq : T.causalDiamond a b =
        {x ∈ K_U | (a, x) ∈ C_rel ∧ (x, b) ∈ C_rel} := by
      ext x
      constructor
      · rintro ⟨hax, hxb⟩
        obtain ⟨P₁⟩ := T.causalWithin_iff_nonempty_chain.mp (T.causalWithin_univ_iff.mpr hax)
        obtain ⟨P₂⟩ := T.causalWithin_iff_nonempty_chain.mp (T.causalWithin_univ_iff.mpr hxb)
        obtain ⟨hax0, hax_sp, hP₁_img⟩ := etaOpen_chain_trapping U P₁
        obtain ⟨hxb0, hxb_sp, hP₂_img⟩ := etaOpen_chain_trapping U P₂
        have hx_KU : x ∈ K_U := (hKU_mem x).mpr ⟨hax0, hxb0, hax_sp, hxb_sp⟩
        have hP₁_sub : P₁.image ⊆ K_U := fun y hy => by
          obtain ⟨hay0, hyx0, hay_sp, hxy_sp⟩ := hP₁_img y hy
          refine (hKU_mem y).mpr ⟨hay0, hyx0.trans hxb0, hay_sp, ?_⟩
          calc ‖spatialProj4 b.1 - spatialProj4 y.1‖
              ≤ ‖spatialProj4 b.1 - spatialProj4 x.1‖ +
                  ‖spatialProj4 x.1 - spatialProj4 y.1‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ (b.1 0 - x.1 0) + (x.1 0 - y.1 0) := add_le_add hxb_sp hxy_sp
            _ = b.1 0 - y.1 0 := by ring
        have hP₂_sub : P₂.image ⊆ K_U := fun y hy => by
          obtain ⟨hxy0, hyb0, hxy_sp, hby_sp⟩ := hP₂_img y hy
          refine (hKU_mem y).mpr ⟨hax0.trans hxy0, hyb0, ?_, hby_sp⟩
          calc ‖spatialProj4 y.1 - spatialProj4 a.1‖
              ≤ ‖spatialProj4 y.1 - spatialProj4 x.1‖ +
                  ‖spatialProj4 x.1 - spatialProj4 a.1‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ (y.1 0 - x.1 0) + (x.1 0 - a.1 0) := add_le_add hxy_sp hax_sp
            _ = y.1 0 - a.1 0 := by ring
        obtain ⟨w₁, hw₁, _⟩ := hV_dom P₁ hP₁_sub
        obtain ⟨w₂, hw₂, _⟩ := hV_dom P₂ hP₂_sub
        exact ⟨hx_KU, ⟨(a, x, w₁), hw₁, rfl⟩, ⟨(x, b, w₂), hw₂, rfl⟩⟩
      · rintro ⟨_, ⟨e₁, he₁, heq₁⟩, ⟨e₂, he₂, heq₂⟩⟩
        obtain ⟨P₁, _, _⟩ := hV_real e₁ he₁
        obtain ⟨P₂, _, _⟩ := hV_real e₂ he₂
        have h1 : T.Causal e₁.1 e₁.2.1 := T.causalWithin_univ_iff.mp P₁.causalWithin
        have h2 : T.Causal e₂.1 e₂.2.1 := T.causalWithin_univ_iff.mp P₂.causalWithin
        rcases Prod.mk.inj heq₁ with ⟨he₁_1, he₁_2⟩
        rcases Prod.mk.inj heq₂ with ⟨he₂_1, he₂_2⟩
        rw [he₁_1, he₁_2] at h1
        rw [he₂_1, he₂_2] at h2
        exact ⟨h1, h2⟩
    rw [hdiamond_eq]
    refine hKU_comp.inter_right ?_
    exact (hC_closed.preimage (continuous_const.prodMk continuous_id)).inter
      (hC_closed.preimage (continuous_id.prodMk continuous_const))

/-! ## Section 3: Part 3 — Critical `p = 1` Pure-Vacuum Milne-Cone Boundary Witness into 4D Minkowski Space -/

lemma joinTimeSpatial4_eq_sum (t : ℝ) (x : Vec3) :
    joinTimeSpatial4 t x = t • basisVec4 0 + ∑ i : Fin 3, x i • basisVec4 i.succ := by
  ext μ
  fin_cases μ <;> (simp [joinTimeSpatial4, Fin.sum_univ_three]; try rfl)

lemma hasDerivAt_joinTimeSpatial4_pair {f : ℝ → ℝ} {g : ℝ → Vec3} {f' : ℝ} {g' : Vec3} {s₀ : ℝ}
    (hf : HasDerivAt f f' s₀) (hg : HasDerivAt g g' s₀) :
    HasDerivAt (fun s => joinTimeSpatial4 (f s) (g s)) (joinTimeSpatial4 f' g') s₀ := by
  have heq : (fun s => joinTimeSpatial4 (f s) (g s)) =
      fun s => f s • basisVec4 0 +
        ((g s 0) • basisVec4 1 + (g s 1) • basisVec4 2 + (g s 2) • basisVec4 3) := by
    funext s
    rw [joinTimeSpatial4_eq_sum, Fin.sum_univ_three]
    rfl
  have heq' : joinTimeSpatial4 f' g' =
      f' • basisVec4 0 + (g' 0 • basisVec4 1 + g' 1 • basisVec4 2 + g' 2 • basisVec4 3) := by
    rw [joinTimeSpatial4_eq_sum, Fin.sum_univ_three]
    rfl
  rw [heq, heq']
  have hcomp : ∀ i : Fin 3, HasDerivAt (fun s => g s i) (g' i) s₀ := fun i =>
    (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s₀ hg
  exact (hf.smul_const (basisVec4 0)).add
    (((hcomp 0).smul_const (basisVec4 1)).add ((hcomp 1).smul_const (basisVec4 2)) |>.add
      ((hcomp 2).smul_const (basisVec4 3)))

@[simp] lemma joinTimeSpatial4_zero (t : ℝ) (x : Vec3) :
    (joinTimeSpatial4 t x) 0 = t := rfl

@[simp] lemma spatialProj4_joinTimeSpatial4 (t : ℝ) (x : Vec3) :
    spatialProj4 (joinTimeSpatial4 t x) = x := by
  ext i; rfl

/-- Open past Milne cone `{w ∈ ℝ⁴ : w₀ < 0, 0 < w₀² - ‖w_sp‖² < 1}`. -/
def U_milne : TopologicalSpace.Opens Vec4 where
  carrier := {w : Vec4 | w 0 < 0 ∧
    0 < (w 0) ^ 2 - ‖spatialProj4 w‖ ^ 2 ∧
    (w 0) ^ 2 - ‖spatialProj4 w‖ ^ 2 < 1}
  is_open' := by
    have c0 : Continuous fun w : Vec4 => w 0 :=
      (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous
    have csp : Continuous spatialProj4 := by
      have heq : spatialProj4 = ⇑spatialProjL4 := funext fun y => (spatialProjL4_apply y).symm
      rw [heq]; exact spatialProjL4.continuous
    have clor : Continuous fun w : Vec4 => (w 0) ^ 2 - ‖spatialProj4 w‖ ^ 2 :=
      (c0.pow 2).sub (csp.norm.pow 2)
    exact (isOpen_lt c0 continuous_const).inter
      ((isOpen_lt continuous_const clor).inter (isOpen_lt clor continuous_const))

def milneBasePoint4 : U_milne :=
  ⟨(-1 / 2 : ℝ) • basisVec4 0, by
    change ((-1 / 2 : ℝ) • basisVec4 0) 0 < 0 ∧
      0 < (((-1 / 2 : ℝ) • basisVec4 0) 0) ^ 2 - ‖spatialProj4 ((-1 / 2 : ℝ) • basisVec4 0)‖ ^ 2 ∧
      (((-1 / 2 : ℝ) • basisVec4 0) 0) ^ 2 - ‖spatialProj4 ((-1 / 2 : ℝ) • basisVec4 0)‖ ^ 2 < 1
    have h0 : ((-1 / 2 : ℝ) • basisVec4 0) 0 = -1 / 2 := by simp
    have hsp : spatialProj4 ((-1 / 2 : ℝ) • basisVec4 0) = 0 := by
      ext i; simp [spatialProj4]
    rw [h0, hsp, norm_zero]
    refine ⟨by norm_num, by norm_num, by norm_num⟩⟩

private lemma U_milne_ne_univ : (U_milne : Set Vec4) ≠ Set.univ := by
  intro h
  have h0 : (0 : Vec4) ∈ (U_milne : Set Vec4) := by rw [h]; trivial
  have : (0 : Vec4) 0 < 0 := h0.1
  simp at this

private lemma pastCone_lorSq_anti {p q : Vec4}
    (hq0 : q 0 < 0) (hq_lor : 0 < (q 0) ^ 2 - ‖spatialProj4 q‖ ^ 2)
    (_hpq0 : p 0 ≤ q 0) (hpq_sp : ‖spatialProj4 q - spatialProj4 p‖ ≤ q 0 - p 0) :
    (q 0) ^ 2 - ‖spatialProj4 q‖ ^ 2 ≤ (p 0) ^ 2 - ‖spatialProj4 p‖ ^ 2 := by
  let δ0 : ℝ := q 0 - p 0
  let δX : Vec3 := spatialProj4 q - spatialProj4 p
  have hq_norm : ‖spatialProj4 q‖ < -q 0 := by
    have hsq : ‖spatialProj4 q‖ ^ 2 < (-q 0) ^ 2 := by linarith
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by linarith : 0 ≤ -q 0)] at h1
  have hp_sp_eq : spatialProj4 p = spatialProj4 q - δX := by dsimp [δX]; abel
  have hsp_sq : ‖spatialProj4 p‖ ^ 2 =
      ‖spatialProj4 q‖ ^ 2 - 2 * @inner ℝ Vec3 _ (spatialProj4 q) δX + ‖δX‖ ^ 2 := by
    rw [hp_sp_eq, norm_sub_sq_real]
  have hp0_eq : p 0 = q 0 - δ0 := by dsimp [δ0]; ring
  have hid : (p 0) ^ 2 - ‖spatialProj4 p‖ ^ 2 =
      ((q 0) ^ 2 - ‖spatialProj4 q‖ ^ 2) + (δ0 ^ 2 - ‖δX‖ ^ 2) +
        2 * ((-q 0) * δ0 + @inner ℝ Vec3 _ (spatialProj4 q) δX) := by
    rw [hp0_eq, hsp_sq]; ring
  have h1 : 0 ≤ δ0 ^ 2 - ‖δX‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg δX) hpq_sp 2
    linarith
  have h2 : 0 ≤ (-q 0) * δ0 + @inner ℝ Vec3 _ (spatialProj4 q) δX := by
    have hcs := abs_real_inner_le_norm (spatialProj4 q) δX
    have hneg : -@inner ℝ Vec3 _ (spatialProj4 q) δX ≤ ‖spatialProj4 q‖ * ‖δX‖ :=
      (neg_le_abs _).trans hcs
    have hmul : ‖spatialProj4 q‖ * ‖δX‖ ≤ (-q 0) * δ0 :=
      mul_le_mul hq_norm.le hpq_sp (norm_nonneg _) (by linarith)
    linarith
  linarith

private lemma U_milne_causallyConvex :
    ∀ a ∈ (U_milne : Set Vec4), ∀ b ∈ (U_milne : Set Vec4),
      minkDiamond4 a b ⊆ (U_milne : Set Vec4) := by
  intro a ⟨ha0, ha_pos, ha_lt1⟩ b ⟨hb0, hb_pos, _⟩ w ⟨haw0, hwb0, haw_sp, hbw_sp⟩
  have hw0 : w 0 < 0 := lt_of_le_of_lt hwb0 hb0
  have hbw_anti := pastCone_lorSq_anti hb0 hb_pos hwb0 hbw_sp
  have hw_pos : 0 < (w 0) ^ 2 - ‖spatialProj4 w‖ ^ 2 := lt_of_lt_of_le hb_pos hbw_anti
  have haw_anti := pastCone_lorSq_anti hw0 hw_pos haw0 haw_sp
  exact ⟨hw0, hw_pos, lt_of_le_of_lt haw_anti ha_lt1⟩

def milneToFun4 (z : Vec4) : Vec4 :=
  let τ := Real.sqrt ((z 0) ^ 2 - ‖spatialProj4 z‖ ^ 2)
  joinTimeSpatial4 τ (τ⁻¹ • spatialProj4 z)

def milneInvMap4 (y : Vec4) : Vec4 :=
  joinTimeSpatial4 (-(y 0) * Real.sqrt (1 + ‖spatialProj4 y‖ ^ 2)) ((y 0) • spatialProj4 y)

lemma milneInvMap4_mem {y : Vec4} (hy : y 0 ∈ Set.Ioo (0 : ℝ) 1) :
    milneInvMap4 y ∈ (U_milne : Set Vec4) := by
  have h1_pos : 0 < 1 + ‖spatialProj4 y‖ ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + ‖spatialProj4 y‖ ^ 2) := Real.sqrt_pos.mpr h1_pos
  have h0 : (milneInvMap4 y) 0 < 0 := by
    simp only [milneInvMap4, joinTimeSpatial4_zero]
    nlinarith [hy.1, hsqrt_pos]
  have hlor : ((milneInvMap4 y) 0) ^ 2 - ‖spatialProj4 (milneInvMap4 y)‖ ^ 2 = (y 0) ^ 2 := by
    simp only [milneInvMap4, joinTimeSpatial4_zero, spatialProj4_joinTimeSpatial4,
      norm_smul, Real.norm_of_nonneg hy.1.le]
    have hsq := Real.sq_sqrt h1_pos.le
    nlinarith
  refine ⟨h0, ?_, ?_⟩
  · rw [hlor]; exact sq_pos_of_pos hy.1
  · rw [hlor]; nlinarith [hy.1, hy.2]

private lemma contDiffOn_milneToFun4 :
    ContDiffOn ℝ ∞ milneToFun4 (U_milne : Set Vec4) := by
  intro z hz
  have hlor_eq : (fun w : Vec4 => (w 0) ^ 2 - ‖spatialProj4 w‖ ^ 2) =
      fun w : Vec4 => (w 0) ^ 2 - ∑ i : Fin 3, (w i.succ) ^ 2 := by
    funext w
    rw [EuclideanSpace.norm_sq_eq]
    simp [spatialProj4, Real.norm_eq_abs, sq_abs]
  have hlor_cd : ContDiffAt ℝ ∞ (fun w : Vec4 => (w 0) ^ 2 - ‖spatialProj4 w‖ ^ 2) z := by
    rw [hlor_eq]
    exact (((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff.pow 2).sub
      (ContDiff.sum fun i _ =>
        ((EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).contDiff.pow 2))).contDiffAt
  have hτ_cd : ContDiffAt ℝ ∞
      (fun w : Vec4 => Real.sqrt ((w 0) ^ 2 - ‖spatialProj4 w‖ ^ 2)) z :=
    (Real.contDiffAt_sqrt hz.2.1.ne').comp z hlor_cd
  have hτ_pos : 0 < Real.sqrt ((z 0) ^ 2 - ‖spatialProj4 z‖ ^ 2) := Real.sqrt_pos.mpr hz.2.1
  have hsp_cd : ContDiffAt ℝ ∞ spatialProj4 z := by
    have heq : spatialProj4 = ⇑spatialProjL4 := funext fun y => (spatialProjL4_apply y).symm
    rw [heq]; exact spatialProjL4.contDiff.contDiffAt
  have hinv_sp : ContDiffAt ℝ ∞
      (fun w : Vec4 => (Real.sqrt ((w 0) ^ 2 - ‖spatialProj4 w‖ ^ 2))⁻¹ • spatialProj4 w) z :=
    (hτ_cd.inv hτ_pos.ne').smul hsp_cd
  have heq : milneToFun4 = fun w =>
      Real.sqrt ((w 0) ^ 2 - ‖spatialProj4 w‖ ^ 2) • basisVec4 0 +
        ∑ i : Fin 3,
          (((Real.sqrt ((w 0) ^ 2 - ‖spatialProj4 w‖ ^ 2))⁻¹ • spatialProj4 w) i) •
            basisVec4 i.succ := by
    funext w
    exact joinTimeSpatial4_eq_sum _ _
  rw [heq]
  refine ((hτ_cd.smul contDiffAt_const).add ?_).contDiffWithinAt
  exact ContDiffAt.sum fun i _ =>
    (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp z hinv_sp).smul
      contDiffAt_const)

private lemma contDiff_milneInvMap4 : ContDiff ℝ ∞ milneInvMap4 := by
  have h1_eq : (fun y : Vec4 => 1 + ‖spatialProj4 y‖ ^ 2) =
      fun y : Vec4 => 1 + ∑ i : Fin 3, (y i.succ) ^ 2 := by
    funext y
    rw [EuclideanSpace.norm_sq_eq]
    simp [spatialProj4, Real.norm_eq_abs, sq_abs]
  have h1_cd : ContDiff ℝ ∞ (fun y : Vec4 => 1 + ‖spatialProj4 y‖ ^ 2) := by
    rw [h1_eq]
    exact contDiff_const.add (ContDiff.sum fun i _ =>
      (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).contDiff.pow 2)
  have hsqrt_cd : ContDiff ℝ ∞
      (fun y : Vec4 => Real.sqrt (1 + ‖spatialProj4 y‖ ^ 2)) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    have hpos : (1 + ‖spatialProj4 y‖ ^ 2 : ℝ) ≠ 0 := by positivity
    exact (Real.contDiffAt_sqrt hpos).comp y h1_cd.contDiffAt
  have h0_cd : ContDiff ℝ ∞
      (fun y : Vec4 => -(y 0) * Real.sqrt (1 + ‖spatialProj4 y‖ ^ 2)) :=
    ((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff.neg).mul hsqrt_cd
  have hsp_cd : ContDiff ℝ ∞ (fun y : Vec4 => (y 0) • spatialProj4 y) := by
    have heq : spatialProj4 = ⇑spatialProjL4 := funext fun y => (spatialProjL4_apply y).symm
    rw [heq]
    exact (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff.smul spatialProjL4.contDiff
  have heq : milneInvMap4 = fun y =>
      (-(y 0) * Real.sqrt (1 + ‖spatialProj4 y‖ ^ 2)) • basisVec4 0 +
        ∑ i : Fin 3, (((y 0) • spatialProj4 y) i) • basisVec4 i.succ := by
    funext y
    exact joinTimeSpatial4_eq_sum _ _
  rw [heq]
  refine (h0_cd.smul contDiff_const).add ?_
  exact ContDiff.sum fun i _ =>
    (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hsp_cd).smul contDiff_const)

lemma eq_joinTimeSpatial4_self (w : Vec4) :
    joinTimeSpatial4 (w 0) (spatialProj4 w) = w := by
  ext μ; fin_cases μ <;> rfl

lemma contMDiffAt_of_coe_eventuallyEq (U : TopologicalSpace.Opens Vec4)
    {f : Vec4 → U} {G : Vec4 → Vec4} {y : Vec4}
    (hG : ContDiffAt ℝ ∞ G y)
    (hf_cont : ContinuousAt f y)
    (hev : (fun z => (f z : Vec4)) =ᶠ[𝓝 y] G) :
    ContMDiffAt I₄ I₄ ∞ f y := by
  let q₀ : U := f y
  have hsrc : ∀ᶠ z in 𝓝 y, f z ∈ (chartAt Vec4 q₀).source :=
    hf_cont.eventually ((chartAt Vec4 q₀).open_source.mem_nhds (mem_chart_source Vec4 q₀))
  have hev_comp : ((chartAt Vec4 q₀).symm ∘ G) =ᶠ[𝓝 y] f := by
    filter_upwards [hev, hsrc] with z hfz hz_src
    change (chartAt Vec4 q₀).symm (G z) = f z
    rw [← hfz]
    exact (chartAt Vec4 q₀).left_inv hz_src
  have hGy : G y ∈ (chartAt Vec4 q₀).target := by
    have hy_eq : (f y : Vec4) = G y := hev.self_of_nhds
    rw [← hy_eq]
    exact mem_chart_target Vec4 q₀
  have hsymm_cm : ContMDiffAt I₄ I₄ ∞ (chartAt Vec4 q₀).symm (G y) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q₀) hGy
  exact (hsymm_cm.comp y (contMDiffAt_iff_contDiffAt.mpr hG)).congr_of_eventuallyEq hev_comp.symm

/-- Global Beltrami–Milne chart `U_milne ≃ {y ∈ ℝ⁴ : y₀ ∈ (0, 1)}`. -/
def milneChart4 : OpenPartialHomeomorph U_milne Vec4 where
  toFun w := milneToFun4 w.1
  invFun y :=
    if hy : y 0 ∈ Set.Ioo (0 : ℝ) 1 then ⟨milneInvMap4 y, milneInvMap4_mem hy⟩
    else milneBasePoint4
  source := Set.univ
  target := {y : Vec4 | y 0 ∈ Set.Ioo (0 : ℝ) 1}
  map_source' := by
    intro w _
    change (milneToFun4 w.1) 0 ∈ Set.Ioo (0 : ℝ) 1
    dsimp [milneToFun4]
    exact ⟨Real.sqrt_pos.mpr w.2.2.1,
      (Real.sqrt_lt_sqrt w.2.2.1.le w.2.2.2).trans_eq Real.sqrt_one⟩
  map_target' := fun _ _ => Set.mem_univ _
  left_inv' := by
    intro w _
    let τ := Real.sqrt ((w.1 0) ^ 2 - ‖spatialProj4 w.1‖ ^ 2)
    have hτ_pos : 0 < τ := Real.sqrt_pos.mpr w.2.2.1
    have hτ_lt1 : τ < 1 := (Real.sqrt_lt_sqrt w.2.2.1.le w.2.2.2).trans_eq Real.sqrt_one
    have hmem : (milneToFun4 w.1) 0 ∈ Set.Ioo (0 : ℝ) 1 := ⟨hτ_pos, hτ_lt1⟩
    dsimp only
    split_ifs with h
    · apply Subtype.ext
      have hτ_sq : τ ^ 2 = (w.1 0) ^ 2 - ‖spatialProj4 w.1‖ ^ 2 := Real.sq_sqrt w.2.2.1.le
      have h1_eq : 1 + ‖τ⁻¹ • spatialProj4 w.1‖ ^ 2 = (-w.1 0 / τ) ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ_pos.le)]
        field_simp [hτ_pos.ne']
        nlinarith [hτ_sq]
      have hsqrt_eq : Real.sqrt (1 + ‖τ⁻¹ • spatialProj4 w.1‖ ^ 2) = -w.1 0 / τ := by
        rw [h1_eq, Real.sqrt_sq (div_nonneg (by linarith [w.2.1]) hτ_pos.le)]
      have h0_eq : -τ * Real.sqrt (1 + ‖τ⁻¹ • spatialProj4 w.1‖ ^ 2) = w.1 0 := by
        rw [hsqrt_eq]
        have hne : τ ≠ 0 := hτ_pos.ne'
        calc -τ * (-w.1 0 / τ) = (τ * τ⁻¹) * w.1 0 := by ring
          _ = 1 * w.1 0 := by rw [mul_inv_cancel₀ hne]
          _ = w.1 0 := one_mul _
      have hsp_eq : τ • (τ⁻¹ • spatialProj4 w.1) = spatialProj4 w.1 :=
        smul_inv_smul₀ hτ_pos.ne' (spatialProj4 w.1)
      dsimp only [milneInvMap4, milneToFun4]
      rw [joinTimeSpatial4_zero, spatialProj4_joinTimeSpatial4]
      change joinTimeSpatial4 (-τ * Real.sqrt (1 + ‖τ⁻¹ • spatialProj4 w.1‖ ^ 2))
        (τ • (τ⁻¹ • spatialProj4 w.1)) = w.1
      rw [h0_eq, hsp_eq, eq_joinTimeSpatial4_self]
    · exact False.elim (h hmem)
  right_inv' := by
    intro y hy
    have hy' : y 0 ∈ Set.Ioo (0 : ℝ) 1 := hy
    dsimp only
    split_ifs with h
    · have h1_pos : 0 < 1 + ‖spatialProj4 y‖ ^ 2 := by positivity
      have hlor : ((milneInvMap4 y) 0) ^ 2 - ‖spatialProj4 (milneInvMap4 y)‖ ^ 2 = (y 0) ^ 2 := by
        simp only [milneInvMap4, joinTimeSpatial4_zero, spatialProj4_joinTimeSpatial4,
          norm_smul, Real.norm_of_nonneg hy'.1.le]
        have hsq := Real.sq_sqrt h1_pos.le
        nlinarith
      have hτ_eq : Real.sqrt (((milneInvMap4 y) 0) ^ 2 - ‖spatialProj4 (milneInvMap4 y)‖ ^ 2) =
          y 0 := by
        rw [hlor, Real.sqrt_sq hy'.1.le]
      have hsp_eq : (y 0)⁻¹ • ((y 0) • spatialProj4 y) = spatialProj4 y :=
        inv_smul_smul₀ hy'.1.ne' (spatialProj4 y)
      have hsp_inv : spatialProj4 (milneInvMap4 y) = (y 0) • spatialProj4 y :=
        spatialProj4_joinTimeSpatial4 _ _
      dsimp only [milneToFun4]
      rw [hτ_eq, hsp_inv, hsp_eq, eq_joinTimeSpatial4_self]
    · exact False.elim (h hy')
  open_source := isOpen_univ
  open_target := isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous
  continuousOn_toFun := by
    intro w _
    exact ((contDiffOn_milneToFun4.continuousOn.continuousAt
      (U_milne.isOpen.mem_nhds w.2)).comp continuous_subtype_val.continuousAt).continuousWithinAt
  continuousOn_invFun := by
    have hopen_t : IsOpen {y : Vec4 | y 0 ∈ Set.Ioo (0 : ℝ) 1} :=
      isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous
    intro y hy
    refine (Topology.IsInducing.subtypeVal.continuousAt_iff.mpr ?_).continuousWithinAt
    have hev : (Subtype.val ∘ fun z : Vec4 =>
        if hz : z 0 ∈ Set.Ioo (0 : ℝ) 1 then
          (⟨milneInvMap4 z, milneInvMap4_mem hz⟩ : U_milne)
        else milneBasePoint4) =ᶠ[𝓝 y] milneInvMap4 := by
      filter_upwards [hopen_t.mem_nhds hy] with z hz
      have hz' : z 0 ∈ Set.Ioo (0 : ℝ) 1 := hz
      dsimp only [Function.comp]
      split_ifs
      rfl
    exact contDiff_milneInvMap4.continuous.continuousAt.congr hev.symm

lemma milneChart4_mem_maximalAtlas :
    milneChart4 ∈ IsManifold.maximalAtlas I₄ ∞ U_milne := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn milneChart4 ?_ ?_
  · intro w _
    have h1 : ContMDiffAt I₄ I₄ ∞ milneToFun4 w.1 :=
      contMDiffAt_iff_contDiffAt.mpr
        (contDiffOn_milneToFun4.contDiffAt (U_milne.isOpen.mem_nhds w.2))
    have hsub : ContMDiffAt I₄ I₄ ∞ (fun z : U_milne => (z : Vec4)) w :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas w)
        (mem_chart_source Vec4 w)
    exact (h1.comp w hsub).contMDiffWithinAt
  · intro y hy
    have hev : (fun z : Vec4 => (milneChart4.symm z : Vec4)) =ᶠ[𝓝 y] milneInvMap4 := by
      filter_upwards [milneChart4.open_target.mem_nhds hy] with z hz
      have hz' : z 0 ∈ Set.Ioo (0 : ℝ) 1 := hz
      change (milneChart4.invFun z).1 = milneInvMap4 z
      dsimp only [milneChart4]
      split_ifs with h
      · rfl
      · exact False.elim (h hz')
    have hcont : ContinuousAt milneChart4.symm y :=
      milneChart4.continuousOn_symm.continuousAt (milneChart4.open_target.mem_nhds hy)
    exact (contMDiffAt_of_coe_eventuallyEq U_milne
      contDiff_milneInvMap4.contDiffAt hcont hev).contMDiffWithinAt

/-- Spatial metric `h_sp τ x` of the 4D Milne cone in Beltrami–Milne coordinates. -/
def milneSpatialMetric4 (τ : ℝ) (x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    τ ^ 2 * ((if i = j then (1 : ℝ) else 0) - x i * x j / (1 + ‖x‖ ^ 2))

private lemma milneChart4_field_eq_deriv {y : Vec4} (hy : y ∈ milneChart4.target) (μ : Fin 4) :
    AtlasChart.field milneChart4 (basisVec4 μ) (milneChart4.symm y) =
      deriv (fun s : ℝ => milneInvMap4 (y + s • basisVec4 μ)) 0 := by
  let q : U_milne := milneChart4.symm y
  have hq_src : q ∈ milneChart4.source := milneChart4.map_target hy
  have hr := AtlasChart.rate milneChart4 milneChart4_mem_maximalAtlas hq_src
    (fun z : U_milne => (z : Vec4)) (basisVec4 μ)
  have hid : mfderiv I₄ I₄ (fun z : U_milne => (z : Vec4)) q =
      ContinuousLinearMap.id ℝ Vec4 :=
    mfderiv_extChartAt_self (I := I₄) (x := q)
  have hqy : milneChart4 q = y := milneChart4.right_inv hy
  rw [hid, hqy] at hr
  have hev : (fun z : Vec4 => (milneChart4.symm z : Vec4)) =ᶠ[𝓝 y] milneInvMap4 := by
    filter_upwards [milneChart4.open_target.mem_nhds hy] with z hz
    have hz' : z 0 ∈ Set.Ioo (0 : ℝ) 1 := hz
    change (milneChart4.invFun z).1 = milneInvMap4 z
    dsimp only [milneChart4]
    split_ifs with h
    · rfl
    · exact False.elim (h hz')
  have hline : HasDerivAt (fun s : ℝ => y + s • basisVec4 μ) (basisVec4 μ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 μ)).const_add y
  have hy0 : y + (0 : ℝ) • basisVec4 μ = y := by simp
  have hd : HasFDerivAt milneInvMap4 (fderiv ℝ milneInvMap4 y) (y + (0 : ℝ) • basisVec4 μ) := by
    rw [hy0]
    exact (contDiff_milneInvMap4.differentiable (by simp) y).hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => milneInvMap4 (y + s • basisVec4 μ))
      (fderiv ℝ milneInvMap4 y (basisVec4 μ)) 0 := by
    change HasDerivAt (milneInvMap4 ∘ fun s : ℝ => y + s • basisVec4 μ) _ 0
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hd hline
  change (ContinuousLinearMap.id ℝ Vec4)
      (AtlasChart.field milneChart4 (basisVec4 μ) q) = _ at hr
  simpa only [ContinuousLinearMap.id_apply, hev.fderiv_eq, hcomp.deriv] using hr

private lemma milneChart4_field_zero {y : Vec4} (hy : y ∈ milneChart4.target) :
    AtlasChart.field milneChart4 (basisVec4 0) (milneChart4.symm y) =
      joinTimeSpatial4 (-Real.sqrt (1 + ‖spatialProj4 y‖ ^ 2)) (spatialProj4 y) := by
  rw [milneChart4_field_eq_deriv hy 0]
  let x := spatialProj4 y
  let S := Real.sqrt (1 + ‖x‖ ^ 2)
  have hray : (fun s : ℝ => milneInvMap4 (y + s • basisVec4 0)) =
      fun s : ℝ => joinTimeSpatial4 (-(y 0 + s) * S) ((y 0 + s) • x) := by
    funext s
    have h0 : (y + s • basisVec4 0) 0 = y 0 + s := by simp
    have hsp : spatialProj4 (y + s • basisVec4 0) = x := by
      ext i; simp [x, spatialProj4]
    simp [milneInvMap4, h0, hsp, S, x]
  rw [hray]
  have hd0 : HasDerivAt (fun s : ℝ => -(y 0 + s) * S) (-S) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add (y 0)).neg.mul_const S)
  have hdsp : HasDerivAt (fun s : ℝ => (y 0 + s) • x) x 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add (y 0)).smul_const x)
  exact (hasDerivAt_joinTimeSpatial4_pair hd0 hdsp).deriv

private lemma milneChart4_field_succ {y : Vec4} (hy : y ∈ milneChart4.target) (i : Fin 3) :
    AtlasChart.field milneChart4 (basisVec4 i.succ) (milneChart4.symm y) =
      joinTimeSpatial4 (-(y 0) * (spatialProj4 y) i / Real.sqrt (1 + ‖spatialProj4 y‖ ^ 2))
        ((y 0) • EuclideanSpace.single i (1 : ℝ)) := by
  rw [milneChart4_field_eq_deriv hy i.succ]
  let τ := y 0
  let x := spatialProj4 y
  let ei : Vec3 := EuclideanSpace.single i (1 : ℝ)
  have hray : (fun s : ℝ => milneInvMap4 (y + s • basisVec4 i.succ)) =
      fun s : ℝ =>
        joinTimeSpatial4 (-τ * Real.sqrt (1 + ‖x + s • ei‖ ^ 2)) (τ • (x + s • ei)) := by
    funext s
    have h0 : (y + s • basisVec4 i.succ) 0 = τ := by simp [τ, (Fin.succ_ne_zero i).symm]
    have hsp : spatialProj4 (y + s • basisVec4 i.succ) = x + s • ei := by
      ext k; simp [x, ei, spatialProj4, Fin.succ_inj]
    simp [milneInvMap4, h0, hsp]
  rw [hray]
  have hnorm_eq : (fun s : ℝ => 1 + ‖x + s • ei‖ ^ 2) =
      fun s : ℝ => (1 + ‖x‖ ^ 2) + 2 * (x i) * s + s ^ 2 := by
    funext s
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hei_norm : ‖ei‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      fin_cases i <;> simp [ei]
    have hinner : @inner ℝ Vec3 _ x (s • ei) = s * x i := by
      rw [real_inner_smul_right]
      fin_cases i <;> simp [ei, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [hei_norm, hinner]; ring
  have h1_pos : (1 + ‖x‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hpoly_hd : HasDerivAt (fun s : ℝ => 1 + ‖x + s • ei‖ ^ 2) (2 * x i) 0 := by
    rw [hnorm_eq]
    have h1 : HasDerivAt (fun s : ℝ => (1 + ‖x‖ ^ 2) + 2 * (x i) * s) (2 * x i * 1) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * x i)).const_add (1 + ‖x‖ ^ 2)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * (0 : ℝ) ^ (2 - 1)) 0 :=
      hasDerivAt_pow 2 (0 : ℝ)
    exact (h1.fun_add h2).congr_deriv (by ring)
  have h0_eq : (1 + ‖x + (0 : ℝ) • ei‖ ^ 2) = 1 + ‖x‖ ^ 2 := by simp
  have hsqrt_hd : HasDerivAt (fun s : ℝ => Real.sqrt (1 + ‖x + s • ei‖ ^ 2))
      (x i / Real.sqrt (1 + ‖x‖ ^ 2)) 0 := by
    have h := hpoly_hd.sqrt (by rw [h0_eq]; exact h1_pos)
    rw [h0_eq] at h
    convert h using 1
    field_simp
  have hd0 : HasDerivAt (fun s : ℝ => -τ * Real.sqrt (1 + ‖x + s • ei‖ ^ 2))
      (-τ * x i / Real.sqrt (1 + ‖x‖ ^ 2)) 0 := by
    convert hsqrt_hd.const_mul (-τ) using 1
    ring
  have hdsp : HasDerivAt (fun s : ℝ => τ • (x + s • ei)) (τ • ei) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => x + s • ei) ei 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add x
    exact h1.const_smul τ
  exact (hasDerivAt_joinTimeSpatial4_pair hd0 hdsp).deriv

private lemma milneSpatialMetric4_det_and_quad (τ : ℝ) (x : Vec3) :
    (milneSpatialMetric4 τ x).det ≤ τ ^ 6 ∧
    ∀ ξ : Vec3,
      τ ^ 2 / (1 + ‖x‖ ^ 2) * ‖ξ‖ ^ 2 ≤
        ∑ i : Fin 3, ∑ j : Fin 3, milneSpatialMetric4 τ x i j * ξ i * ξ j ∧
      ∑ i : Fin 3, ∑ j : Fin 3, milneSpatialMetric4 τ x i j * ξ i * ξ j ≤ τ ^ 2 * ‖ξ‖ ^ 2 := by
  have h1_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hnorm_x : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  refine ⟨?_, fun ξ => ?_⟩
  · have hdet_eq : (milneSpatialMetric4 τ x).det = τ ^ 6 / (1 + ‖x‖ ^ 2) := by
      rw [Matrix.det_fin_three]
      simp only [milneSpatialMetric4, Matrix.of_apply, Fin.isValue, ↓reduceIte,
        show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
      rw [hnorm_x]
      have hpos' : (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) : ℝ) ≠ 0 := by positivity
      field_simp [hpos']
      ring
    rw [hdet_eq]
    have hτ6_nn : 0 ≤ τ ^ 6 := by
      have : τ ^ 6 = (τ ^ 3) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    exact div_le_self hτ6_nn (by linarith [sq_nonneg ‖x‖])
  · have hnorm_ξ : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    have hquad_eq :
        (∑ i : Fin 3, ∑ j : Fin 3, milneSpatialMetric4 τ x i j * ξ i * ξ j) =
          τ ^ 2 * (‖ξ‖ ^ 2 - (x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2) ^ 2 / (1 + ‖x‖ ^ 2)) := by
      simp only [milneSpatialMetric4, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue,
        ↓reduceIte,
        show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
      rw [hnorm_ξ]
      field_simp [h1_pos.ne']
      ring
    rw [hquad_eq]
    have hcs_lagrange :
        (x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2) ^ 2 ≤ ‖x‖ ^ 2 * ‖ξ‖ ^ 2 := by
      rw [hnorm_x, hnorm_ξ]
      nlinarith [sq_nonneg (x 0 * ξ 1 - x 1 * ξ 0),
        sq_nonneg (x 0 * ξ 2 - x 2 * ξ 0),
        sq_nonneg (x 1 * ξ 2 - x 2 * ξ 1)]
    constructor
    · have hsub_ge :
          ‖ξ‖ ^ 2 / (1 + ‖x‖ ^ 2) ≤
            ‖ξ‖ ^ 2 - (x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2) ^ 2 / (1 + ‖x‖ ^ 2) := by
        rw [le_sub_iff_add_le]
        have hadd :
            ‖ξ‖ ^ 2 / (1 + ‖x‖ ^ 2) +
              (x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2) ^ 2 / (1 + ‖x‖ ^ 2) ≤
            (‖ξ‖ ^ 2 + ‖x‖ ^ 2 * ‖ξ‖ ^ 2) / (1 + ‖x‖ ^ 2) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith [hcs_lagrange]) h1_pos.le
        have hid : (‖ξ‖ ^ 2 + ‖x‖ ^ 2 * ‖ξ‖ ^ 2) / (1 + ‖x‖ ^ 2) = ‖ξ‖ ^ 2 := by
          field_simp [h1_pos.ne']
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsub_ge (sq_nonneg τ)
      nlinarith [show τ ^ 2 * (‖ξ‖ ^ 2 / (1 + ‖x‖ ^ 2)) = τ ^ 2 / (1 + ‖x‖ ^ 2) * ‖ξ‖ ^ 2 by ring]
    · have hdiv_nn : 0 ≤ (x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2) ^ 2 / (1 + ‖x‖ ^ 2) :=
        div_nonneg (sq_nonneg _) h1_pos.le
      nlinarith [sq_nonneg τ, hdiv_nn]

private lemma zero_mem_futureBoundary_milne :
    (0 : Vec4) ∈ futureBoundary4 (etaOpenMetric4 U_milne) (etaOpenTimeOrient4 U_milne)
      etaExt4 (Subtype.val : U_milne → Vec4) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    have hlt := w.2.1
    rw [hw] at hlt
    simp at hlt
  · let γ : ℝ → Vec4 := fun s => ((s - 1) / 2) • basisVec4 0
    have hγ_cd : ContDiff ℝ ∞ γ :=
      (((contDiff_id.sub contDiff_const).div_const 2).smul contDiff_const)
    have hγ_vel : ∀ s : ℝ, (curveVelocity (I := I₄) γ s : Vec4) = (1 / 2 : ℝ) • basisVec4 0 := by
      intro s
      have hd : HasDerivAt γ ((1 / 2 : ℝ) • basisVec4 0) s := by
        have h1 : HasDerivAt (fun r : ℝ => (r - 1) / 2) (1 / 2) s := by
          simpa using ((hasDerivAt_id s).sub_const (1 : ℝ)).div_const (2 : ℝ)
        simpa [γ] using h1.smul_const (basisVec4 0)
      dsimp [curveVelocity]
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ γ s (1 : ℝ) = (1 / 2 : ℝ) • basisVec4 0
      rw [hd.hasFDerivAt.fderiv]
      simp
    refine ⟨γ, hγ_cd.contMDiff, ?_, ?_, ?_⟩
    · simp [γ]
    · intro s _
      rw [etaExt4_form_apply, hγ_vel s]
      simp [map_smul, etaBilin4_basis]
    · intro s hs
      have hmem : γ s ∈ (U_milne : Set Vec4) := by
        change (γ s) 0 < 0 ∧
          0 < ((γ s) 0) ^ 2 - ‖spatialProj4 (γ s)‖ ^ 2 ∧
          ((γ s) 0) ^ 2 - ‖spatialProj4 (γ s)‖ ^ 2 < 1
        have h0 : (γ s) 0 = (s - 1) / 2 := by simp [γ]
        have hsp : spatialProj4 (γ s) = 0 := by ext i; simp [γ, spatialProj4]
        rw [h0, hsp, norm_zero]
        refine ⟨by linarith [hs.2], ?_, ?_⟩
        · have : 0 < 1 - s := by linarith [hs.2]
          nlinarith
        · nlinarith [hs.1, hs.2]
      let q_s : U_milne := ⟨γ s, hmem⟩
      refine ⟨q_s, rfl, ?_⟩
      have hid : mfderiv I₄ I₄ (fun z : U_milne => (z : Vec4)) q_s =
          ContinuousLinearMap.id ℝ Vec4 :=
        mfderiv_extChartAt_self (I := I₄) (x := q_s)
      rw [hid, etaExt4_form_apply, etaOpenTimeOrient4_field, hγ_vel s]
      change etaBilin4 (basisVec4 0) ((1 / 2 : ℝ) • basisVec4 0) < 0
      simp [map_smul, etaBilin4_basis]

private lemma not_integrableOn_inv_Ioo_zero_one :
    ¬ IntegrableOn (fun τ : ℝ => τ⁻¹) (Set.Ioo (0 : ℝ) 1) volume := by
  intro hInt
  let I_m : ℕ → Set ℝ := fun m => Set.Ioo ((1 / 2 : ℝ) ^ (m + 1)) ((1 / 2 : ℝ) ^ m)
  have hsub : ∀ m : ℕ, I_m m ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro m τ hτ
    have hlo : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
    have hhi : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    exact ⟨lt_trans hlo hτ.1, lt_of_lt_of_le hτ.2 hhi⟩
  have hdisj : Pairwise fun m₁ m₂ : ℕ => Disjoint (I_m m₁) (I_m m₂) := by
    have hlt_disj : ∀ a b : ℕ, a < b → Disjoint (I_m a) (I_m b) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro τ hτa hτb
      have hpow : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ (a + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_of_lt hab)
      linarith [hτa.1, hτb.2, hpow]
    intro m₁ m₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_disj m₁ m₂ hlt
    · exact (hlt_disj m₂ m₁ hgt).symm
  have hhalf_le : ∀ m : ℕ, (1 / 2 : ℝ) ≤ ∫ τ in I_m m, τ⁻¹ := by
    intro m
    have hle_on : ∀ τ ∈ I_m m, (2 : ℝ) ^ m ≤ τ⁻¹ := by
      intro τ hτ
      have hτ_pos : 0 < τ := lt_trans (by positivity) hτ.1
      have hinv : ((1 / 2 : ℝ) ^ m)⁻¹ ≤ τ⁻¹ := inv_anti₀ hτ_pos hτ.2.le
      have heq : ((1 / 2 : ℝ) ^ m)⁻¹ = (2 : ℝ) ^ m := by
        rw [← inv_pow]; norm_num
      rwa [heq] at hinv
    have hvol_fin : volume (I_m m) < ⊤ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    have hconst_int : IntegrableOn (fun _ : ℝ => (2 : ℝ) ^ m) (I_m m) volume :=
      integrableOn_const hvol_fin.ne
    have hmono := setIntegral_mono_on hconst_int (hInt.mono_set (hsub m)) measurableSet_Ioo hle_on
    have hconst_val : (∫ _ in I_m m, (2 : ℝ) ^ m) = (1 / 2 : ℝ) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]
      have hdiff_nn : 0 ≤ (1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ (m + 1) := by
        have : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ m :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ m)
        linarith
      rw [ENNReal.toReal_ofReal hdiff_nn]
      have h1 : ((1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ (m + 1)) * (2 : ℝ) ^ m =
          ((1 / 2 : ℝ) * 2) ^ m * (1 - 1 / 2) := by
        rw [pow_succ, mul_pow]; ring
      rw [h1]; norm_num
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (∫ τ in Set.Ioo (0 : ℝ) 1, τ⁻¹) + 1)
  let U_N : Set ℝ := ⋃ m ∈ Finset.range N, I_m m
  have hU_sub : U_N ⊆ Set.Ioo (0 : ℝ) 1 := Set.iUnion₂_subset fun m _ => hsub m
  have hae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun τ : ℝ => τ⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    exact inv_nonneg.mpr hτ.1.le
  have hU_le : (∫ τ in U_N, τ⁻¹) ≤ ∫ τ in Set.Ioo (0 : ℝ) 1, τ⁻¹ :=
    setIntegral_mono_set hInt hae_nn (Eventually.of_forall hU_sub)
  have hU_eq : (∫ τ in U_N, τ⁻¹) = ∑ m ∈ Finset.range N, ∫ τ in I_m m, τ⁻¹ :=
    integral_biUnion_finset (Finset.range N) (fun _ _ => measurableSet_Ioo)
      (fun a _ b _ hab => hdisj hab) (fun m _ => hInt.mono_set (hsub m))
  have hsum_ge : (N : ℝ) * (1 / 2) ≤ ∑ m ∈ Finset.range N, ∫ τ in I_m m, τ⁻¹ := by
    calc (N : ℝ) * (1 / 2)
        = ∑ _ ∈ Finset.range N, (1 / 2 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.range N, ∫ τ in I_m m, τ⁻¹ :=
          Finset.sum_le_sum fun m _ => hhalf_le m
  linarith

private lemma milneSpatialMetric4_local_deriv_bounds (x_star : Vec3) :
    ∃ (c_h C_h M₀ : ℝ),
      0 < c_h ∧ c_h ≤ C_h ∧ 0 ≤ M₀ ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Metric.ball x_star 1,
        (∀ ξ : Vec3,
          c_h * τ ^ 2 * ‖ξ‖ ^ 2 ≤
            ∑ i : Fin 3, ∑ j : Fin 3, milneSpatialMetric4 τ x i j * ξ i * ξ j) ∧
        (∀ i : Fin 3, milneSpatialMetric4 τ x i i ≤ C_h) ∧
        (∀ k : Fin 3, ∀ ξ : Vec3,
          |∑ i : Fin 3, ∑ j : Fin 3,
            fderiv ℝ (fun y => milneSpatialMetric4 τ y i j) x
              (EuclideanSpace.single k (1 : ℝ)) * ξ i * ξ j| ≤
            M₀ * (∑ i : Fin 3, ∑ j : Fin 3, milneSpatialMetric4 τ x i j * ξ i * ξ j)) := by
  let g0 : Fin 3 → Fin 3 → Vec3 → ℝ := fun i j y =>
    (if i = j then (1 : ℝ) else 0) - y i * y j / (1 + ‖y‖ ^ 2)
  have hg0_cd : ∀ i j : Fin 3, ContDiff ℝ ∞ (g0 i j) := by
    intro i j
    have h1_eq : (fun y : Vec3 => 1 + ‖y‖ ^ 2) =
        fun y : Vec3 => 1 + ∑ l : Fin 3, (y l) ^ 2 := by
      funext y
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have h1_cd : ContDiff ℝ ∞ (fun y : Vec3 => 1 + ‖y‖ ^ 2) := by
      rw [h1_eq]
      exact contDiff_const.add (ContDiff.sum fun l _ =>
        (EuclideanSpace.proj l : Vec3 →L[ℝ] ℝ).contDiff.pow 2)
    have hnum_cd : ContDiff ℝ ∞ (fun y : Vec3 => y i * y j) :=
      (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.mul
        (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff
    exact contDiff_const.sub (hnum_cd.div h1_cd fun y => by positivity)
  let F_sum : Vec3 → ℝ := fun y =>
    ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
      |fderiv ℝ (g0 i j) y (EuclideanSpace.single k (1 : ℝ))|
  have hF_cont : Continuous F_sum := by
    refine continuous_finsetSum _ fun k _ =>
      continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => ?_
    exact (((hg0_cd i j).continuous_fderiv (by simp)).clm_apply continuous_const).abs
  have hK_comp : IsCompact (Metric.closedBall x_star (1 : ℝ)) := isCompact_closedBall x_star 1
  obtain ⟨B₀, hB₀⟩ := hK_comp.exists_bound_of_continuousOn hF_cont.continuousOn
  let B₁ : ℝ := max B₀ 0
  have hB₁_nn : 0 ≤ B₁ := le_max_right B₀ 0
  let c_h : ℝ := 1 / (1 + (‖x_star‖ + 1) ^ 2)
  have hc_h_pos : 0 < c_h := by dsimp [c_h]; positivity
  have hc_h_le : c_h ≤ 1 := by
    dsimp [c_h]
    exact div_le_one_of_le₀ (by linarith [sq_nonneg (‖x_star‖ + 1)]) (by positivity)
  refine ⟨c_h, 1, B₁ / c_h, hc_h_pos, hc_h_le, div_nonneg hB₁_nn hc_h_pos.le, ?_⟩
  intro τ hτ x hx
  have hx_norm : ‖x‖ ≤ ‖x_star‖ + 1 := by
    have hd : dist x x_star < 1 := Metric.mem_ball.mp hx
    have htri : ‖x‖ - ‖x_star‖ ≤ ‖x - x_star‖ := norm_sub_norm_le x x_star
    rw [dist_eq_norm] at hd
    linarith
  have h1x_le : 1 + ‖x‖ ^ 2 ≤ 1 + (‖x_star‖ + 1) ^ 2 := by
    nlinarith [norm_nonneg x, hx_norm]
  have hch_le_inv : c_h * τ ^ 2 ≤ τ ^ 2 / (1 + ‖x‖ ^ 2) := by
    dsimp [c_h]
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg τ) (by positivity) h1x_le
  have hcoerc : ∀ ξ : Vec3,
      c_h * τ ^ 2 * ‖ξ‖ ^ 2 ≤
        ∑ i : Fin 3, ∑ j : Fin 3, milneSpatialMetric4 τ x i j * ξ i * ξ j := by
    intro ξ
    calc c_h * τ ^ 2 * ‖ξ‖ ^ 2
        ≤ (τ ^ 2 / (1 + ‖x‖ ^ 2)) * ‖ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hch_le_inv (sq_nonneg ‖ξ‖)
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, milneSpatialMetric4 τ x i j * ξ i * ξ j :=
          ((milneSpatialMetric4_det_and_quad τ x).2 ξ).1
  refine ⟨hcoerc, ?_, ?_⟩
  · intro i
    let e_i : Vec3 := EuclideanSpace.single i (1 : ℝ)
    have hsum_ei : (∑ a : Fin 3, ∑ b : Fin 3, milneSpatialMetric4 τ x a b * e_i a * e_i b) =
        milneSpatialMetric4 τ x i i := by
      fin_cases i <;> simp [e_i]
    have hnorm_ei : ‖e_i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      fin_cases i <;> simp [e_i]
    have hhi := ((milneSpatialMetric4_det_and_quad τ x).2 e_i).2
    rw [hsum_ei, hnorm_ei, mul_one] at hhi
    have hτ2_le : τ ^ 2 ≤ 1 := by nlinarith [hτ.1, hτ.2]
    exact le_trans hhi hτ2_le
  · intro k ξ
    have hx_cb : x ∈ Metric.closedBall x_star 1 := Metric.ball_subset_closedBall hx
    have hF_le : F_sum x ≤ B₁ := by
      have h1 := hB₀ x hx_cb
      rw [Real.norm_eq_abs] at h1
      exact le_trans (le_abs_self _) (le_trans h1 (le_max_left B₀ 0))
    have hsum_k_le : (∑ i : Fin 3, ∑ j : Fin 3,
        |fderiv ℝ (g0 i j) x (EuclideanSpace.single k (1 : ℝ))|) ≤ F_sum x := by
      dsimp [F_sum]
      exact Finset.single_le_sum
        (f := fun l : Fin 3 => ∑ i : Fin 3, ∑ j : Fin 3,
          |fderiv ℝ (g0 i j) x (EuclideanSpace.single l (1 : ℝ))|)
        (fun l _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
        (Finset.mem_univ k)
    have hcoord_le : ∀ i : Fin 3, |ξ i| ≤ ‖ξ‖ := by
      intro i
      have hsq : |ξ i| ^ 2 ≤ ‖ξ‖ ^ 2 := by
        rw [sq_abs, EuclideanSpace.norm_sq_eq]
        simpa [Real.norm_eq_abs, sq_abs] using
          Finset.single_le_sum (f := fun j : Fin 3 => (ξ j) ^ 2)
            (fun j _ => sq_nonneg (ξ j)) (Finset.mem_univ i)
      exact le_of_sq_le_sq hsq (norm_nonneg ξ)
    have hterm_eq : ∀ i j : Fin 3,
        fderiv ℝ (fun y => milneSpatialMetric4 τ y i j) x (EuclideanSpace.single k (1 : ℝ)) =
          τ ^ 2 * fderiv ℝ (g0 i j) x (EuclideanSpace.single k (1 : ℝ)) := by
      intro i j
      have hfun : (fun y => milneSpatialMetric4 τ y i j) = fun y => τ ^ 2 * g0 i j y := rfl
      rw [hfun, fderiv_const_mul ((hg0_cd i j).differentiable (by simp) x)]
      simp
    calc |∑ i : Fin 3, ∑ j : Fin 3,
            fderiv ℝ (fun y => milneSpatialMetric4 τ y i j) x
              (EuclideanSpace.single k (1 : ℝ)) * ξ i * ξ j|
        ≤ ∑ i : Fin 3, ∑ j : Fin 3,
            |fderiv ℝ (fun y => milneSpatialMetric4 τ y i j) x
              (EuclideanSpace.single k (1 : ℝ)) * ξ i * ξ j| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin 3, ∑ j : Fin 3,
            τ ^ 2 * |fderiv ℝ (g0 i j) x (EuclideanSpace.single k (1 : ℝ))| *
              (|ξ i| * |ξ j|) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hterm_eq i j, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg τ)]
          ring
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
            τ ^ 2 * |fderiv ℝ (g0 i j) x (EuclideanSpace.single k (1 : ℝ))| * ‖ξ‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have hξ_ij : |ξ i| * |ξ j| ≤ ‖ξ‖ ^ 2 := by
            rw [sq]
            exact mul_le_mul (hcoord_le i) (hcoord_le j) (abs_nonneg _) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left hξ_ij (mul_nonneg (sq_nonneg τ) (abs_nonneg _))
      _ = τ ^ 2 * ‖ξ‖ ^ 2 *
            (∑ i : Fin 3, ∑ j : Fin 3,
              |fderiv ℝ (g0 i j) x (EuclideanSpace.single k (1 : ℝ))|) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ ≤ τ ^ 2 * ‖ξ‖ ^ 2 * B₁ :=
          mul_le_mul_of_nonneg_left (le_trans hsum_k_le hF_le)
            (mul_nonneg (sq_nonneg τ) (sq_nonneg ‖ξ‖))
      _ = (B₁ / c_h) * (c_h * τ ^ 2 * ‖ξ‖ ^ 2) := by
          field_simp [hc_h_pos.ne']
      _ ≤ (B₁ / c_h) *
            (∑ i : Fin 3, ∑ j : Fin 3, milneSpatialMetric4 τ x i j * ξ i * ξ j) :=
          mul_le_mul_of_nonneg_left (hcoerc ξ) (div_nonneg hB₁_nn hc_h_pos.le)

/-- **Part 3 — Critical `p = 1` Pure-Vacuum Milne-Cone Boundary Witness**:
Critical `p = 1` closed-form 4D pure Einstein vacuum (`g.IsVacuum`) Milne cone on `(0, 1) × ℝ³`
with `¬ IntegrableOn (fun τ => τ⁻¹) (Set.Ioo 0 1) volume` and `τ`-uniformly bounded local
spatial-derivative ratios `M₀`, embedding smoothly (`s = ⊤`) into 4D Minkowski space
`(Vec4, etaExt4)` with `(0 : Vec4) ∈ futureBoundary4 g T etaExt4 ι`. -/
theorem exists_milne_cone_vacuum_witness :
    ∃ (M : Type) (tsM : TopologicalSpace M),
      letI : TopologicalSpace M := tsM
      ∃ (_ : T2Space M) (csM : ChartedSpace Vec4 M),
        letI : ChartedSpace Vec4 M := csM
        ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M)
          (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
          (c : OpenPartialHomeomorph M Vec4)
          (h_sp : ℝ → Vec3 → Matrix (Fin 3) (Fin 3) ℝ)
          (g_ext : ContinuousLorentzianMetric4 Vec4) (ι : M → Vec4),
          g.IsVacuum ∧
          IsGloballyHyperbolicSpacetime4 g T ∧
          ¬ IntegrableOn (fun τ : ℝ => τ⁻¹) (Set.Ioo (0 : ℝ) 1) volume ∧
          c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M ∧
          c.source = Set.univ ∧
          c.target = {y : Vec4 | y 0 ∈ Set.Ioo (0 : ℝ) 1} ∧
          (∀ τ : ℝ, ∀ x : Vec3, ∀ i j : Fin 3,
            h_sp τ x i j =
              τ ^ 2 * ((if i = j then (1 : ℝ) else 0) - x i * x j / (1 + ‖x‖ ^ 2))) ∧
          (∀ x_star : Vec3,
            ∃ (c_h C_h M₀ : ℝ),
              0 < c_h ∧ c_h ≤ C_h ∧ 0 ≤ M₀ ∧
              ∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Metric.ball x_star 1,
                (∀ ξ : Vec3,
                  c_h * τ ^ 2 * ‖ξ‖ ^ 2 ≤
                    ∑ i : Fin 3, ∑ j : Fin 3, h_sp τ x i j * ξ i * ξ j) ∧
                (∀ i : Fin 3, h_sp τ x i i ≤ C_h) ∧
                (∀ k : Fin 3, ∀ ξ : Vec3,
                  |∑ i : Fin 3, ∑ j : Fin 3,
                    fderiv ℝ (fun y => h_sp τ y i j) x (EuclideanSpace.single k (1 : ℝ)) *
                      ξ i * ξ j| ≤
                    M₀ * (∑ i : Fin 3, ∑ j : Fin 3, h_sp τ x i j * ξ i * ξ j))) ∧
          (∀ y ∈ c.target,
            let τ := y 0
            let x := spatialProj4 y
            let q := c.symm y
            let e := fun μ : Fin 4 => AtlasChart.field c (basisVec4 μ) q
            g.form q (e 0) (e 0) = -1 ∧
            (∀ i : Fin 3, g.form q (e 0) (e i.succ) = 0) ∧
            (∀ i j : Fin 3, g.form q (e i.succ) (e j.succ) = h_sp τ x i j) ∧
            g.form q (T.field q) (-e 0) < 0 ∧
            (h_sp τ x).det ≤ τ ^ 6 ∧
            (∀ ξ : Vec3,
              τ ^ 2 / (1 + ‖x‖ ^ 2) * ‖ξ‖ ^ 2 ≤
                ∑ i : Fin 3, ∑ j : Fin 3, h_sp τ x i j * ξ i * ξ j ∧
              ∑ i : Fin 3, ∑ j : Fin 3, h_sp τ x i j * ξ i * ξ j ≤ τ ^ 2 * ‖ξ‖ ^ 2)) ∧
          (∀ y : Vec4, ∀ μ ν : Fin 4,
            cMetricInChart4 g_ext (OpenPartialHomeomorph.refl Vec4) y μ ν =
              if μ = 0 ∧ ν = 0 then (-1 : ℝ) else if μ = ν then 1 else 0) ∧
          IsProperC0W1pLocExtension4 (⊤ : ℝ≥0∞) g g_ext ι ∧
          (0 : Vec4) ∈ futureBoundary4 g T g_ext ι := by
  refine ⟨U_milne, inferInstance, inferInstance, inferInstance, inferInstance,
    etaOpenMetric4 U_milne, etaOpenTimeOrient4 U_milne, milneChart4, milneSpatialMetric4,
    etaExt4, Subtype.val, etaOpenMetric4_isVacuum U_milne,
    isGloballyHyperbolic_etaOpenMetric4 U_milne U_milne_causallyConvex,
    not_integrableOn_inv_Ioo_zero_one,
    milneChart4_mem_maximalAtlas, rfl, rfl, fun _ _ _ _ => rfl,
    milneSpatialMetric4_local_deriv_bounds, ?_,
    cMetricInChart4_etaExt4_refl,
    isProperC0W1pLocExtension4_etaOpenMetric4 U_milne U_milne_ne_univ ⊤,
    zero_mem_futureBoundary_milne⟩
  intro y hy
  dsimp only
  have h1_pos : 0 < 1 + ‖spatialProj4 y‖ ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + ‖spatialProj4 y‖ ^ 2) := Real.sqrt_pos.mpr h1_pos
  have he0 := milneChart4_field_zero hy
  have he_succ : ∀ i : Fin 3,
      AtlasChart.field milneChart4 (basisVec4 i.succ) (milneChart4.symm y) =
        joinTimeSpatial4 (-(y 0) * (spatialProj4 y) i / Real.sqrt (1 + ‖spatialProj4 y‖ ^ 2))
          ((y 0) • EuclideanSpace.single i (1 : ℝ)) := milneChart4_field_succ hy
  obtain ⟨hdet, hquad⟩ := milneSpatialMetric4_det_and_quad (y 0) (spatialProj4 y)
  refine ⟨?_, ?_, ?_, ?_, hdet, hquad⟩
  · rw [etaOpenMetric4_form_apply, he0, etaBilin4_self_eq, joinTimeSpatial4_zero,
      spatialProj4_joinTimeSpatial4]
    have hsq := Real.sq_sqrt h1_pos.le
    nlinarith
  · intro i
    rw [etaOpenMetric4_form_apply, he0, he_succ i, etaBilin4_apply, joinTimeSpatial4_zero,
      joinTimeSpatial4_zero]
    have hsum : (∑ k : Fin 3,
        (joinTimeSpatial4 (-Real.sqrt (1 + ‖spatialProj4 y‖ ^ 2)) (spatialProj4 y)) k.succ *
          (joinTimeSpatial4 (-(y 0) * (spatialProj4 y) i / Real.sqrt (1 + ‖spatialProj4 y‖ ^ 2))
            ((y 0) • EuclideanSpace.single i (1 : ℝ))) k.succ) = (y 0) * (spatialProj4 y) i := by
      fin_cases i <;> simp [joinTimeSpatial4] <;> ring
    rw [hsum]
    field_simp [hsqrt_pos.ne']
    ring
  · intro i j
    rw [etaOpenMetric4_form_apply, he_succ i, he_succ j, etaBilin4_apply, joinTimeSpatial4_zero,
      joinTimeSpatial4_zero]
    have hsum : (∑ k : Fin 3,
        (joinTimeSpatial4 (-(y 0) * (spatialProj4 y) i / Real.sqrt (1 + ‖spatialProj4 y‖ ^ 2))
          ((y 0) • EuclideanSpace.single i (1 : ℝ))) k.succ *
        (joinTimeSpatial4 (-(y 0) * (spatialProj4 y) j / Real.sqrt (1 + ‖spatialProj4 y‖ ^ 2))
          ((y 0) • EuclideanSpace.single j (1 : ℝ))) k.succ) =
        if i = j then (y 0) ^ 2 else 0 := by
      fin_cases i <;> fin_cases j <;> simp [joinTimeSpatial4] <;> ring
    rw [hsum]
    simp only [milneSpatialMetric4, Matrix.of_apply]
    have hsq := Real.sq_sqrt h1_pos.le
    split_ifs <;> field_simp [hsqrt_pos.ne', h1_pos.ne'] <;> rw [hsq] <;> ring
  · rw [etaOpenMetric4_form_apply, etaOpenTimeOrient4_field, he0, map_neg, etaBilin4_apply,
      joinTimeSpatial4_zero]
    simp
    exact h1_pos

end TruthMines.Results.ParticleHorizonInextendibility
