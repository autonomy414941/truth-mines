import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polydisc Mean Value, Cauchy Integral Formula, and $L^2$ Evaluation Estimates

This module establishes the foundational several-complex-variables estimates needed to construct
the Bergman space $A^2(\Omega)$ and its reproducing kernel $K_\Omega$ directly from Mathlib's
`DifferentiableOn ℂ` on `ℂ × ℂ` and `MeasureTheory.Lp ℂ 2 (volume.restrict Ω)`:

1. `disk_meanValue` and `polydisc_meanValue`: area mean value property on 1D disks and 2D
   polydiscs, proved from Mathlib's 1D circle mean value theorem (`DiffContOnCl.circleAverage`)
   and polar coordinates (`Complex.integral_comp_polarCoord_symm`).
2. `polydisc_L2_eval_bound`: uniform pointwise bound
   `‖F p‖ ≤ (π R²)⁻¹ * ‖f‖_{L²(Ω)}` whenever `Metric.ball p R ⊆ Ω`.
3. `cauchyPolydiscIntegral` and `polydisc_cauchyIntegral`: 2D polydisc Cauchy integral formula
   obtained by iterating `DiffContOnCl.circleAverage_smul_div`.
4. `differentiableAt_cauchyPolydiscIntegral`: explicit Fréchet differentiability of the 2D
   Cauchy integral (proving holomorphicity of locally uniform limits on `ℂ × ℂ`).
5. `polydisc_lipschitz_L2`: local $L^2$-Lipschitz bound
   `‖F p - F p₀‖ ≤ (10 / (π r³)) * ‖p - p₀‖ * ‖f‖_{L²(Ω)}`, which yields joint continuity of
   the Bergman kernel directly from continuity of the evaluation functionals.
-/

open MeasureTheory Complex Filter Topology
open scoped Real

namespace TruthMines.LuQiKengBergmanZeros

/-! ### Helper lemmas for balls in `ℂ × ℂ` and circle averages -/

lemma ball_prod_eq {z₀ w₀ : ℂ} {r : ℝ} :
    Metric.ball (z₀, w₀) r = Metric.ball z₀ r ×ˢ Metric.ball w₀ r := by
  ext ⟨z, w⟩
  simp [Metric.mem_ball, Prod.dist_eq, max_lt_iff]

lemma closedBall_prod_eq {z₀ w₀ : ℂ} {r : ℝ} :
    Metric.closedBall (z₀, w₀) r = Metric.closedBall z₀ r ×ˢ Metric.closedBall w₀ r := by
  ext ⟨z, w⟩
  simp [Metric.mem_closedBall, Prod.dist_eq]

lemma norm_circleMap_sub (c : ℂ) (r θ : ℝ) :
    ‖circleMap c r θ - c‖ = |r| := by
  simp [circleMap, Complex.norm_exp_ofReal_mul_I]

lemma circleMap_mem_sphere {c : ℂ} {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    circleMap c r θ ∈ Metric.sphere c r := by
  rw [Metric.mem_sphere, dist_eq_norm, norm_circleMap_sub, abs_of_pos hr]

lemma circleMap_mem_closedBall {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    circleMap c r θ ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, dist_eq_norm, norm_circleMap_sub, abs_of_nonneg hr]

lemma circleMap_eq_add_polarCoord_symm (c : ℂ) (ρ θ : ℝ) :
    circleMap c ρ θ = c + Complex.polarCoord.symm (ρ, θ) := by
  simp [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I]

lemma norm_circleAverage_le {f : ℂ → ℂ} {c : ℂ} {r C : ℝ}
    (hf : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi), ‖f (circleMap c r θ)‖ ≤ C) :
    ‖Real.circleAverage f c r‖ ≤ C := by
  rw [Real.circleAverage_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have h1 : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap c r θ)‖ ≤
      C * |2 * Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const hf
  rw [sub_zero, abs_of_nonneg hle] at h1
  calc
    (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap c r θ)‖
      ≤ (2 * Real.pi)⁻¹ * (C * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hle)
    _ = C := by
        have hne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [hne]

private lemma continuous_inner_circleAverage {z₀ w₀ : ℂ} {r : ℝ} {Φ : ℂ → ℂ → ℂ}
    (hΦ : Continuous (fun t : ℝ × ℝ ↦ Φ (circleMap z₀ r t.1) (circleMap w₀ r t.2))) :
    Continuous (fun θ₁ : ℝ ↦ Real.circleAverage (fun ζ₂ ↦ Φ (circleMap z₀ r θ₁) ζ₂) w₀ r) := by
  have h_int : Continuous (fun θ₁ : ℝ ↦
      ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), Φ (circleMap z₀ r θ₁) (circleMap w₀ r θ₂)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ₁ θ₂ ↦ Φ (circleMap z₀ r θ₁) (circleMap w₀ r θ₂)) hΦ 0 (2 * Real.pi)
  unfold Real.circleAverage
  exact continuous_const.smul h_int

private lemma doubleCircleAverage_sub {z₀ w₀ : ℂ} {r : ℝ} {Φ Ψ : ℂ → ℂ → ℂ}
    (hΦ : Continuous (fun t : ℝ × ℝ ↦ Φ (circleMap z₀ r t.1) (circleMap w₀ r t.2)))
    (hΨ : Continuous (fun t : ℝ × ℝ ↦ Ψ (circleMap z₀ r t.1) (circleMap w₀ r t.2))) :
    Real.circleAverage (fun ζ₁ ↦ Real.circleAverage (fun ζ₂ ↦ Φ ζ₁ ζ₂) w₀ r) z₀ r -
    Real.circleAverage (fun ζ₁ ↦ Real.circleAverage (fun ζ₂ ↦ Ψ ζ₁ ζ₂) w₀ r) z₀ r =
    Real.circleAverage (fun ζ₁ ↦ Real.circleAverage (fun ζ₂ ↦ Φ ζ₁ ζ₂ - Ψ ζ₁ ζ₂) w₀ r) z₀ r := by
  rw [Real.circleAverage_def, Real.circleAverage_def, Real.circleAverage_def, ← smul_sub]
  congr 1
  rw [← intervalIntegral.integral_sub
    ((continuous_inner_circleAverage hΦ).intervalIntegrable _ _)
    ((continuous_inner_circleAverage hΨ).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr (fun θ₁ _ ↦ ?_)
  rw [Real.circleAverage_def, Real.circleAverage_def, Real.circleAverage_def, ← smul_sub]
  congr 1
  exact (intervalIntegral.integral_sub
    ((hΦ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((hΨ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)).symm

private lemma doubleCircleAverage_add {z₀ w₀ : ℂ} {r : ℝ} {Φ Ψ : ℂ → ℂ → ℂ}
    (hΦ : Continuous (fun t : ℝ × ℝ ↦ Φ (circleMap z₀ r t.1) (circleMap w₀ r t.2)))
    (hΨ : Continuous (fun t : ℝ × ℝ ↦ Ψ (circleMap z₀ r t.1) (circleMap w₀ r t.2))) :
    Real.circleAverage (fun ζ₁ ↦ Real.circleAverage (fun ζ₂ ↦ Φ ζ₁ ζ₂) w₀ r) z₀ r +
    Real.circleAverage (fun ζ₁ ↦ Real.circleAverage (fun ζ₂ ↦ Ψ ζ₁ ζ₂) w₀ r) z₀ r =
    Real.circleAverage (fun ζ₁ ↦ Real.circleAverage (fun ζ₂ ↦ Φ ζ₁ ζ₂ + Ψ ζ₁ ζ₂) w₀ r) z₀ r := by
  rw [Real.circleAverage_def, Real.circleAverage_def, Real.circleAverage_def, ← smul_add]
  congr 1
  rw [← intervalIntegral.integral_add
    ((continuous_inner_circleAverage hΦ).intervalIntegrable _ _)
    ((continuous_inner_circleAverage hΨ).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr (fun θ₁ _ ↦ ?_)
  rw [Real.circleAverage_def, Real.circleAverage_def, Real.circleAverage_def, ← smul_add]
  congr 1
  exact (intervalIntegral.integral_add
    ((hΦ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((hΨ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)).symm

private lemma doubleCircleAverage_mul_const {z₀ w₀ : ℂ} {r : ℝ} (Φ : ℂ → ℂ → ℂ) (c : ℂ) :
    Real.circleAverage (fun ζ₁ ↦ Real.circleAverage (fun ζ₂ ↦ Φ ζ₁ ζ₂) w₀ r) z₀ r * c =
    Real.circleAverage (fun ζ₁ ↦ Real.circleAverage (fun ζ₂ ↦ Φ ζ₁ ζ₂ * c) w₀ r) z₀ r := by
  simp_rw [Real.circleAverage_def, Complex.real_smul, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr (fun θ₁ _ ↦ ?_)
  rw [mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_mul_const]

lemma eqOn_of_ae_eq_of_continuousOn {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {F G : ℂ × ℂ → ℂ} (hF : ContinuousOn F Ω) (hG : ContinuousOn G Ω)
    (hEq : F =ᵐ[volume.restrict Ω] G) : Set.EqOn F G Ω := by
  intro p hp
  by_contra hne
  have hcont : ContinuousOn (fun q ↦ F q - G q) Ω := hF.sub hG
  have hsub_ne : F p - G p ≠ 0 := sub_ne_zero.mpr hne
  have hopen_nhd : ∀ᶠ q in 𝓝[Ω] p, F q - G q ≠ 0 :=
    (hcont p hp).eventually (isOpen_ne.mem_nhds hsub_ne)
  rw [nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hp)] at hopen_nhd
  rcases Metric.eventually_nhds_iff.mp hopen_nhd with ⟨ε, hε, hball⟩
  let U := Ω ∩ Metric.ball p ε
  have hU_open : IsOpen U := hΩ.inter Metric.isOpen_ball
  have hU_ne : U.Nonempty := ⟨p, hp, Metric.mem_ball_self hε⟩
  have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hU_zero : volume U = 0 := by
    have hsub : U ⊆ {q | q ∈ Ω ∧ F q ≠ G q} := by
      intro q ⟨hqΩ, hqB⟩
      exact ⟨hqΩ, sub_ne_zero.mp (hball hqB)⟩
    have hmeas0 : volume {q | q ∈ Ω ∧ F q ≠ G q} = 0 := by
      have h1 := ae_restrict_iff' hΩ.measurableSet |>.mp hEq
      simpa [ae_iff, not_imp] using h1
    exact measure_mono_null hsub hmeas0
  exact hU_pos.ne' hU_zero

/-! ### 1D disk and 2D polydisc mean value properties -/

/-- Area mean value property on a 1D complex disk: for any function holomorphic on `ball c r`
and continuous on its closure, its area integral over `ball c r` equals `(π r²) • f c`. -/
lemma disk_meanValue {c : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball c r)) :
    ∫ z in Metric.ball c r, f z = (Real.pi * r ^ 2 : ℝ) • f c := by
  have hshift :
      ∫ z in Metric.ball c r, f z =
        ∫ u, (Metric.ball (0 : ℂ) r).indicator (fun u ↦ f (c + u)) u := by
    rw [← MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet]
    rw [← MeasureTheory.integral_add_left_eq_self (fun z ↦ (Metric.ball c r).indicator f z) c]
    congr 1; ext u
    by_cases hu : u ∈ Metric.ball (0 : ℂ) r
    · have hcu : c + u ∈ Metric.ball c r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hu
      simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hcu]
    · have hcu : c + u ∉ Metric.ball c r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hu
      simp only [Set.indicator_of_notMem hu, Set.indicator_of_notMem hcu]
  rw [hshift, ← Complex.integral_comp_polarCoord_symm]
  have hrect :
      ∫ p in Complex.polarCoord.target,
        p.1 • (Metric.ball (0 : ℂ) r).indicator (fun u ↦ f (c + u)) (Complex.polarCoord.symm p) =
      ∫ p in Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • f (circleMap c p.1 p.2) := by
    rw [Complex.polarCoord_target,
      ← MeasureTheory.integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← MeasureTheory.integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    congr 1; ext ⟨ρ, θ⟩
    by_cases hmem : ρ ∈ Set.Ioo (0 : ℝ) r ∧ θ ∈ Set.Ioo (-Real.pi) Real.pi
    · have h1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hmem.1.1, hmem.2⟩
      have h2 : (ρ, θ) ∈ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi := hmem
      have hball : (Complex.polarCoord.symm (ρ, θ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
          abs_of_pos hmem.1.1]
        exact hmem.1.2
      simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem hball,
        circleMap_eq_add_polarCoord_symm]
    · by_cases h1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
      · have h2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi := hmem
        have hnotlt : ¬ ρ < r := fun hlt ↦ hmem ⟨⟨h1.1, hlt⟩, h1.2⟩
        have hball : (Complex.polarCoord.symm (ρ, θ) : ℂ) ∉ Metric.ball (0 : ℂ) r := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
            abs_of_pos h1.1]
          exact hnotlt
        simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_notMem hball, smul_zero]
      · have h2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi := hmem
        simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  trans ∫ p in Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 • f (circleMap c p.1 p.2)
  · exact hrect
  have hint :
      IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • f (circleMap c p.1 p.2))
        (Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    have hcomp : IsCompact (Set.Icc (0 : ℝ) r ×ˢ Set.Icc (-Real.pi) Real.pi) :=
      isCompact_Icc.prod isCompact_Icc
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 • f (circleMap c p.1 p.2))
        (Set.Icc (0 : ℝ) r ×ˢ Set.Icc (-Real.pi) Real.pi) := by
      have hcmap : Continuous (fun p : ℝ × ℝ ↦ circleMap c p.1 p.2) := by
        unfold circleMap
        fun_prop
      have hmaps : Set.MapsTo (fun p : ℝ × ℝ ↦ circleMap c p.1 p.2)
          (Set.Icc (0 : ℝ) r ×ˢ Set.Icc (-Real.pi) Real.pi) (closure (Metric.ball c r)) := by
        intro ⟨ρ, θ⟩ ⟨hρ, _⟩
        rw [closure_ball c hr.ne', Metric.mem_closedBall, dist_eq_norm, norm_circleMap_sub,
          abs_of_nonneg hρ.1]
        exact hρ.2
      exact continuousOn_fst.smul (hf.continuousOn.comp hcmap.continuousOn hmaps)
    exact (hcont.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint]
  have hinner : ∀ ρ ∈ Set.Ioo (0 : ℝ) r,
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, ρ • f (circleMap c ρ θ) =
        ρ • ((2 * Real.pi : ℝ) • f c) := by
    intro ρ hρ
    rw [MeasureTheory.integral_smul]
    congr 1
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hper : Function.Periodic (fun θ ↦ f (circleMap c ρ θ)) (2 * Real.pi) := by
      intro θ
      simp [circleMap, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
    have hshift_per := hper.intervalIntegral_add_eq (-Real.pi) 0
    have hring1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    have hring2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
    rw [hring1, hring2] at hshift_per
    rw [hshift_per]
    have hdiff : DiffContOnCl ℂ f (Metric.ball c |ρ|) := by
      rw [abs_of_pos hρ.1]
      exact hf.mono (Metric.ball_subset_ball hρ.2.le)
    have havg := hdiff.circleAverage
    rw [Real.circleAverage_def] at havg
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    calc
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap c ρ θ)
        = (2 * Real.pi : ℝ) • ((2 * Real.pi)⁻¹ •
            ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap c ρ θ)) := by
            rw [smul_smul, mul_inv_cancel₀ h2pi, one_smul]
      _ = (2 * Real.pi : ℝ) • f c := by rw [havg]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hinner]
  simp_rw [smul_smul]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le]
  simp_rw [Complex.real_smul, Complex.ofReal_mul]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, integral_id]
  push_cast
  ring

/-- Area mean value property on a 2D polydisc `ball z₀ r₁ ×ˢ ball w₀ r₂`. -/
lemma polydisc_meanValue {z₀ w₀ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {F : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)}
    (hF : DifferentiableOn ℂ F Ω)
    (hsub : Metric.closedBall z₀ r₁ ×ˢ Metric.closedBall w₀ r₂ ⊆ Ω) :
    ∫ p in Metric.ball z₀ r₁ ×ˢ Metric.ball w₀ r₂, F p =
      (Real.pi ^ 2 * r₁ ^ 2 * r₂ ^ 2 : ℝ) • F (z₀, w₀) := by
  have hint : IntegrableOn F (Metric.ball z₀ r₁ ×ˢ Metric.ball w₀ r₂) := by
    have hcomp : IsCompact (Metric.closedBall z₀ r₁ ×ˢ Metric.closedBall w₀ r₂) :=
      (isCompact_closedBall z₀ r₁).prod (isCompact_closedBall w₀ r₂)
    exact ((hF.continuousOn.mono hsub).integrableOn_compact hcomp).mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint]
  have hinner : ∀ z ∈ Metric.ball z₀ r₁,
      ∫ w in Metric.ball w₀ r₂, F (z, w) = (Real.pi * r₂ ^ 2 : ℝ) • F (z, w₀) := by
    intro z hz
    have hslice : DiffContOnCl ℂ (fun w ↦ F (z, w)) (Metric.ball w₀ r₂) := by
      have hmaps : Set.MapsTo (fun w ↦ (z, w)) (Metric.closedBall w₀ r₂) Ω := by
        intro w hw
        exact hsub ⟨Metric.ball_subset_closedBall hz, hw⟩
      have hdiff : DifferentiableOn ℂ (fun w ↦ F (z, w)) (Metric.closedBall w₀ r₂) :=
        hF.comp ((differentiableOn_const z).prodMk differentiableOn_id) hmaps
      refine ⟨hdiff.mono Metric.ball_subset_closedBall, ?_⟩
      rw [closure_ball w₀ hr₂.ne']
      exact hdiff.continuousOn
    exact disk_meanValue hr₂ hslice
  rw [MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet hinner,
    MeasureTheory.integral_smul]
  have houter : DiffContOnCl ℂ (fun z ↦ F (z, w₀)) (Metric.ball z₀ r₁) := by
    have hmaps : Set.MapsTo (fun z ↦ (z, w₀)) (Metric.closedBall z₀ r₁) Ω := by
      intro z hz
      exact hsub ⟨hz, Metric.mem_closedBall_self hr₂.le⟩
    have hdiff : DifferentiableOn ℂ (fun z ↦ F (z, w₀)) (Metric.closedBall z₀ r₁) :=
      hF.comp (differentiableOn_id.prodMk (differentiableOn_const w₀)) hmaps
    refine ⟨hdiff.mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball z₀ hr₁.ne']
    exact hdiff.continuousOn
  rw [disk_meanValue hr₁ houter, smul_smul]
  congr 1; ring

/-! ### $L^2$ point evaluation bounds -/

/-- Point evaluation bound on a closed polydisc inside `Ω`. -/
lemma polydisc_L2_eval_bound_closedBall {Ω : Set (ℂ × ℂ)} {f : Lp ℂ 2 (volume.restrict Ω)}
    {F : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F Ω)
    (hEq : (f : ℂ × ℂ → ℂ) =ᵐ[volume.restrict Ω] F)
    {z₀ w₀ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hsub : Metric.closedBall z₀ r₁ ×ˢ Metric.closedBall w₀ r₂ ⊆ Ω) :
    ‖F (z₀, w₀)‖ ≤ (Real.pi * r₁ * r₂)⁻¹ * ‖f‖ := by
  let P : Set (ℂ × ℂ) := Metric.ball z₀ r₁ ×ˢ Metric.ball w₀ r₂
  have hP_sub : P ⊆ Ω :=
    (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall).trans hsub
  have hP_meas : MeasurableSet P :=
    Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet
  have hvolP : volume P = ENNReal.ofReal (Real.pi ^ 2 * r₁ ^ 2 * r₂ ^ 2) := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Complex.volume_ball, Complex.volume_ball]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow Real.pi_pos.le, ENNReal.ofReal_pow hr₁.le,
      ENNReal.ofReal_pow hr₂.le]
    have hpi : (↑NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
      simp [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]
      rfl
    rw [hpi]
    ring
  have hμP : (volume.restrict Ω) P = ENNReal.ofReal (Real.pi ^ 2 * r₁ ^ 2 * r₂ ^ 2) := by
    rw [Measure.restrict_apply hP_meas, Set.inter_eq_left.mpr hP_sub, hvolP]
  have hμP_fin : (volume.restrict Ω) P ≠ ⊤ := by
    rw [hμP]
    exact ENNReal.ofReal_ne_top
  let g : Lp ℂ 2 (volume.restrict Ω) := indicatorConstLp 2 hP_meas hμP_fin (1 : ℂ)
  have hinner : inner ℂ g f = (Real.pi ^ 2 * r₁ ^ 2 * r₂ ^ 2 : ℝ) • F (z₀, w₀) := by
    rw [MeasureTheory.L2.inner_indicatorConstLp_one hP_meas hμP_fin f]
    have hEqP : (f : ℂ × ℂ → ℂ) =ᵐ[(volume.restrict Ω).restrict P] F :=
      ae_restrict_of_ae hEq
    rw [MeasureTheory.integral_congr_ae hEqP,
      Measure.restrict_restrict_of_subset hP_sub]
    exact polydisc_meanValue hr₁ hr₂ hF hsub
  have hnorm_g : ‖g‖ = Real.pi * r₁ * r₂ := by
    rw [MeasureTheory.norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
    rw [Measure.real, hμP, ENNReal.toReal_ofReal (by positivity)]
    norm_num
    rw [show Real.pi ^ 2 * r₁ ^ 2 * r₂ ^ 2 = (Real.pi * r₁ * r₂) ^ 2 by ring,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  have hcs : ‖inner ℂ g f‖ ≤ ‖g‖ * ‖f‖ := norm_inner_le_norm g f
  rw [hinner, hnorm_g, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hcs
  have hpos : 0 < Real.pi * r₁ * r₂ := by positivity
  have hmul : (Real.pi * r₁ * r₂) * ((Real.pi * r₁ * r₂) * ‖F (z₀, w₀)‖) ≤
      (Real.pi * r₁ * r₂) * ‖f‖ := by
    calc
      (Real.pi * r₁ * r₂) * ((Real.pi * r₁ * r₂) * ‖F (z₀, w₀)‖)
        = (Real.pi ^ 2 * r₁ ^ 2 * r₂ ^ 2) * ‖F (z₀, w₀)‖ := by ring
      _ ≤ (Real.pi * r₁ * r₂) * ‖f‖ := hcs
  have hstep : (Real.pi * r₁ * r₂) * ‖F (z₀, w₀)‖ ≤ ‖f‖ :=
    le_of_mul_le_mul_left hmul hpos
  exact (le_inv_mul_iff₀ hpos).mpr hstep

/-- Point evaluation bound on an open polydisc `Metric.ball p R ⊆ Ω`:
`‖F p‖ ≤ (π R²)⁻¹ * ‖f‖_{L²(Ω)}`. -/
lemma polydisc_L2_eval_bound {Ω : Set (ℂ × ℂ)} {f : Lp ℂ 2 (volume.restrict Ω)}
    {F : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F Ω)
    (hEq : (f : ℂ × ℂ → ℂ) =ᵐ[volume.restrict Ω] F)
    {p : ℂ × ℂ} {R : ℝ} (hR : 0 < R) (hsub : Metric.ball p R ⊆ Ω) :
    ‖F p‖ ≤ (Real.pi * R ^ 2)⁻¹ * ‖f‖ := by
  have hbound : ∀ r ∈ Set.Ioo (0 : ℝ) R, ‖F p‖ ≤ (Real.pi * r ^ 2)⁻¹ * ‖f‖ := by
    intro r ⟨hr0, hrR⟩
    have hsub_cl : Metric.closedBall p.1 r ×ˢ Metric.closedBall p.2 r ⊆ Ω := by
      rw [← closedBall_prod_eq]
      exact (Metric.closedBall_subset_ball hrR).trans hsub
    have h1 := polydisc_L2_eval_bound_closedBall hF hEq hr0 hr0 hsub_cl
    simpa [mul_assoc, sq] using h1
  have htend : Tendsto (fun r : ℝ ↦ (Real.pi * r ^ 2)⁻¹ * ‖f‖)
      (𝓝[<] R) (𝓝 ((Real.pi * R ^ 2)⁻¹ * ‖f‖)) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ (Real.pi * r ^ 2)⁻¹ * ‖f‖) R := by
      have hne : Real.pi * R ^ 2 ≠ 0 := by positivity
      fun_prop (disch := assumption)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[<] R, ‖F p‖ ≤ (Real.pi * r ^ 2)⁻¹ * ‖f‖ := by
    have hmem : Set.Ioo (0 : ℝ) R ∈ 𝓝[<] R := Ioo_mem_nhdsLT hR
    exact Filter.eventually_of_mem hmem hbound
  exact ge_of_tendsto htend hev

/-! ### 2D Polydisc Cauchy Integral Formula -/

/-- The 2D polydisc Cauchy integral of a function `g` on the distinguished boundary
`sphere z₀ r ×ˢ sphere w₀ r`. -/
noncomputable def cauchyPolydiscIntegral (z₀ w₀ : ℂ) (r : ℝ) (g : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  Real.circleAverage
    (fun ζ₁ ↦ Real.circleAverage
      (fun ζ₂ ↦ (((ζ₁ - z₀) / (ζ₁ - p.1)) * ((ζ₂ - w₀) / (ζ₂ - p.2))) * g (ζ₁, ζ₂))
      w₀ r)
    z₀ r

/-- The 2D polydisc Cauchy integral formula for functions holomorphic on `Ω` containing
`closedBall z₀ r ×ˢ closedBall w₀ r`. -/
lemma polydisc_cauchyIntegral {z₀ w₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {F : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)}
    (hF : DifferentiableOn ℂ F Ω)
    (hsub : Metric.closedBall z₀ r ×ˢ Metric.closedBall w₀ r ⊆ Ω)
    {p : ℂ × ℂ} (hp : p ∈ Metric.ball (z₀, w₀) r) :
    cauchyPolydiscIntegral z₀ w₀ r F p = F p := by
  rw [ball_prod_eq] at hp
  rcases hp with ⟨hp1, hp2⟩
  unfold cauchyPolydiscIntegral
  have hinner : ∀ θ₁ : ℝ,
      Real.circleAverage
        (fun ζ₂ ↦ (((circleMap z₀ r θ₁ - z₀) / (circleMap z₀ r θ₁ - p.1)) *
          ((ζ₂ - w₀) / (ζ₂ - p.2))) * F (circleMap z₀ r θ₁, ζ₂)) w₀ r =
        ((circleMap z₀ r θ₁ - z₀) / (circleMap z₀ r θ₁ - p.1)) • F (circleMap z₀ r θ₁, p.2) := by
    intro θ₁
    let ζ₁ := circleMap z₀ r θ₁
    have hζ₁_cl : ζ₁ ∈ Metric.closedBall z₀ r := circleMap_mem_closedBall hr.le θ₁
    have hslice : DiffContOnCl ℂ (fun w ↦ F (ζ₁, w)) (Metric.ball w₀ |r|) := by
      rw [abs_of_pos hr]
      have hmaps : Set.MapsTo (fun w ↦ (ζ₁, w)) (Metric.closedBall w₀ r) Ω :=
        fun w hw ↦ hsub ⟨hζ₁_cl, hw⟩
      have hdiff : DifferentiableOn ℂ (fun w ↦ F (ζ₁, w)) (Metric.closedBall w₀ r) :=
        hF.comp ((differentiableOn_const ζ₁).prodMk differentiableOn_id) hmaps
      refine ⟨hdiff.mono Metric.ball_subset_closedBall, ?_⟩
      rw [closure_ball w₀ hr.ne']
      exact hdiff.continuousOn
    have hp2' : p.2 ∈ Metric.ball w₀ |r| := by rwa [abs_of_pos hr]
    have hpull :
        Real.circleAverage
          (fun ζ₂ ↦ (((ζ₁ - z₀) / (ζ₁ - p.1)) * ((ζ₂ - w₀) / (ζ₂ - p.2))) * F (ζ₁, ζ₂)) w₀ r =
        ((ζ₁ - z₀) / (ζ₁ - p.1)) •
          Real.circleAverage (fun ζ₂ ↦ ((ζ₂ - w₀) / (ζ₂ - p.2)) • F (ζ₁, ζ₂)) w₀ r := by
      simp_rw [Real.circleAverage_def, smul_eq_mul, mul_assoc]
      rw [intervalIntegral.integral_const_mul]
      simp only [Complex.real_smul]
      ring
    rw [hpull, hslice.circleAverage_smul_div hp2']
  have houter :
      Real.circleAverage
        (fun ζ₁ ↦ Real.circleAverage
          (fun ζ₂ ↦ (((ζ₁ - z₀) / (ζ₁ - p.1)) * ((ζ₂ - w₀) / (ζ₂ - p.2))) * F (ζ₁, ζ₂))
          w₀ r)
        z₀ r =
      Real.circleAverage (fun ζ₁ ↦ ((ζ₁ - z₀) / (ζ₁ - p.1)) • F (ζ₁, p.2)) z₀ r := by
    simp_rw [Real.circleAverage_def]
    congr 1
    exact intervalIntegral.integral_congr (fun θ₁ _ ↦ hinner θ₁)
  rw [houter]
  have hslice1 : DiffContOnCl ℂ (fun z ↦ F (z, p.2)) (Metric.ball z₀ |r|) := by
    rw [abs_of_pos hr]
    have hmaps : Set.MapsTo (fun z ↦ (z, p.2)) (Metric.closedBall z₀ r) Ω :=
      fun z hz ↦ hsub ⟨hz, Metric.ball_subset_closedBall hp2⟩
    have hdiff : DifferentiableOn ℂ (fun z ↦ F (z, p.2)) (Metric.closedBall z₀ r) :=
      hF.comp (differentiableOn_id.prodMk (differentiableOn_const p.2)) hmaps
    refine ⟨hdiff.mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball z₀ hr.ne']
    exact hdiff.continuousOn
  have hp1' : p.1 ∈ Metric.ball z₀ |r| := by rwa [abs_of_pos hr]
  exact hslice1.circleAverage_smul_div hp1'

/-- Elementary algebraic remainder identity for the 2D Cauchy kernel. -/
private lemma cauchy2d_remainder_algebra {u₁ u₂ h₁ h₂ : ℂ}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (huh₁ : u₁ - h₁ ≠ 0) (huh₂ : u₂ - h₂ ≠ 0) :
    (1 / (u₁ - h₁)) * (1 / (u₂ - h₂)) - (1 / u₁) * (1 / u₂) -
        ((1 / u₁ ^ 2) * (1 / u₂) * h₁ + (1 / u₁) * (1 / u₂ ^ 2) * h₂) =
      h₁ ^ 2 / (u₁ ^ 2 * (u₁ - h₁) * u₂) +
      h₂ ^ 2 / (u₁ * u₂ ^ 2 * (u₂ - h₂)) +
      (h₁ * h₂) / (u₁ * (u₁ - h₁) * u₂ * (u₂ - h₂)) := by
  field_simp [hu₁, hu₂, huh₁, huh₂]
  ring

/-- The 2D polydisc Cauchy integral of any function continuous on the distinguished boundary
`sphere z₀ r ×ˢ sphere w₀ r` is `ℂ`-differentiable on the open polydisc `ball (z₀, w₀) r`. -/
lemma differentiableAt_cauchyPolydiscIntegral {z₀ w₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {g : ℂ × ℂ → ℂ} (hg : ContinuousOn g (Metric.sphere z₀ r ×ˢ Metric.sphere w₀ r))
    {p : ℂ × ℂ} (hp : p ∈ Metric.ball (z₀, w₀) r) :
    DifferentiableAt ℂ (cauchyPolydiscIntegral z₀ w₀ r g) p := by
  rw [ball_prod_eq] at hp
  rcases hp with ⟨hp1, hp2⟩
  -- Derivative coefficients A₁, A₂
  let A₁ : ℂ := Real.circleAverage
    (fun ζ₁ ↦ Real.circleAverage
      (fun ζ₂ ↦ (((ζ₁ - z₀) / (ζ₁ - p.1) ^ 2) * ((ζ₂ - w₀) / (ζ₂ - p.2))) * g (ζ₁, ζ₂))
      w₀ r)
    z₀ r
  let A₂ : ℂ := Real.circleAverage
    (fun ζ₁ ↦ Real.circleAverage
      (fun ζ₂ ↦ (((ζ₁ - z₀) / (ζ₁ - p.1)) * ((ζ₂ - w₀) / (ζ₂ - p.2) ^ 2)) * g (ζ₁, ζ₂))
      w₀ r)
    z₀ r
  let L : ℂ × ℂ →L[ℂ] ℂ :=
    A₁ • ContinuousLinearMap.fst ℂ ℂ ℂ + A₂ • ContinuousLinearMap.snd ℂ ℂ ℂ
  -- Margin δ from p to the distinguished boundary
  let δ : ℝ := min (r - ‖p.1 - z₀‖) (r - ‖p.2 - w₀‖)
  have hδ : 0 < δ := by
    simp only [δ, lt_min_iff, sub_pos]
    exact ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hp1,
           by simpa [Metric.mem_ball, dist_eq_norm] using hp2⟩
  -- Uniform bound M on ‖g‖ on the compact torus
  have hcomp_torus : IsCompact (Metric.sphere z₀ r ×ˢ Metric.sphere w₀ r) :=
    (isCompact_sphere z₀ r).prod (isCompact_sphere w₀ r)
  obtain ⟨M₀, hM₀⟩ := hcomp_torus.exists_bound_of_continuousOn hg
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMg : ∀ ζ₁ ∈ Metric.sphere z₀ r, ∀ ζ₂ ∈ Metric.sphere w₀ r, ‖g (ζ₁, ζ₂)‖ ≤ M :=
    fun ζ₁ h1 ζ₂ h2 ↦ (hM₀ (ζ₁, ζ₂) ⟨h1, h2⟩).trans (le_max_left _ _)
  -- Helper: lower bounds on denominators
  have hden1 : ∀ θ₁ : ℝ, δ ≤ ‖circleMap z₀ r θ₁ - p.1‖ := fun θ₁ ↦ by
    have hnorm : ‖circleMap z₀ r θ₁ - z₀‖ = r := by rw [norm_circleMap_sub, abs_of_pos hr]
    have htri : ‖circleMap z₀ r θ₁ - z₀‖ ≤ ‖circleMap z₀ r θ₁ - p.1‖ + ‖p.1 - z₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (circleMap z₀ r θ₁ - p.1) (p.1 - z₀)
    have h1 : δ ≤ r - ‖p.1 - z₀‖ := min_le_left _ _
    linarith
  have hden2 : ∀ θ₂ : ℝ, δ ≤ ‖circleMap w₀ r θ₂ - p.2‖ := fun θ₂ ↦ by
    have hnorm : ‖circleMap w₀ r θ₂ - w₀‖ = r := by rw [norm_circleMap_sub, abs_of_pos hr]
    have htri : ‖circleMap w₀ r θ₂ - w₀‖ ≤ ‖circleMap w₀ r θ₂ - p.2‖ + ‖p.2 - w₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (circleMap w₀ r θ₂ - p.2) (p.2 - w₀)
    have h2 : δ ≤ r - ‖p.2 - w₀‖ := min_le_right _ _
    linarith
  have hcont_g : Continuous (fun t : ℝ × ℝ ↦ g (circleMap z₀ r t.1, circleMap w₀ r t.2)) := by
    have hmap : Continuous (fun t : ℝ × ℝ ↦ (circleMap z₀ r t.1, circleMap w₀ r t.2)) :=
      (continuous_circleMap z₀ r).comp continuous_fst |>.prodMk
        ((continuous_circleMap w₀ r).comp continuous_snd)
    have hmaps : ∀ t : ℝ × ℝ,
        (circleMap z₀ r t.1, circleMap w₀ r t.2) ∈ Metric.sphere z₀ r ×ˢ Metric.sphere w₀ r :=
      fun t ↦ ⟨circleMap_mem_sphere hr t.1, circleMap_mem_sphere hr t.2⟩
    exact hg.comp_continuous hmap hmaps
  -- Quadratic remainder bound for ‖h‖ ≤ δ / 2
  let C : ℝ := 8 * r ^ 2 * M / δ ^ 4
  have hC0 : 0 ≤ C := by positivity
  have hrem_bound : ∀ h : ℂ × ℂ, ‖h‖ ≤ δ / 2 →
      ‖cauchyPolydiscIntegral z₀ w₀ r g (p + h) -
        cauchyPolydiscIntegral z₀ w₀ r g p - L h‖ ≤ C * ‖h‖ ^ 2 := by
    intro h hh
    have hh1 : ‖h.1‖ ≤ δ / 2 := (norm_fst_le h).trans hh
    have hh2 : ‖h.2‖ ≤ δ / 2 := (norm_snd_le h).trans hh
    have hden1h : ∀ θ₁ : ℝ, δ / 2 ≤ ‖circleMap z₀ r θ₁ - (p.1 + h.1)‖ := fun θ₁ ↦ by
      have htri : ‖circleMap z₀ r θ₁ - p.1‖ ≤
          ‖circleMap z₀ r θ₁ - (p.1 + h.1)‖ + ‖h.1‖ := by
        have : circleMap z₀ r θ₁ - p.1 = (circleMap z₀ r θ₁ - (p.1 + h.1)) + h.1 := by ring
        rw [this]
        exact norm_add_le _ _
      linarith [hden1 θ₁, hh1]
    have hden2h : ∀ θ₂ : ℝ, δ / 2 ≤ ‖circleMap w₀ r θ₂ - (p.2 + h.2)‖ := fun θ₂ ↦ by
      have htri : ‖circleMap w₀ r θ₂ - p.2‖ ≤
          ‖circleMap w₀ r θ₂ - (p.2 + h.2)‖ + ‖h.2‖ := by
        have : circleMap w₀ r θ₂ - p.2 = (circleMap w₀ r θ₂ - (p.2 + h.2)) + h.2 := by ring
        rw [this]
        exact norm_add_le _ _
      linarith [hden2 θ₂, hh2]
    let F_ph : ℂ → ℂ → ℂ := fun ζ₁ ζ₂ ↦
      (((ζ₁ - z₀) / (ζ₁ - (p.1 + h.1))) * ((ζ₂ - w₀) / (ζ₂ - (p.2 + h.2)))) * g (ζ₁, ζ₂)
    let F_p : ℂ → ℂ → ℂ := fun ζ₁ ζ₂ ↦
      (((ζ₁ - z₀) / (ζ₁ - p.1)) * ((ζ₂ - w₀) / (ζ₂ - p.2))) * g (ζ₁, ζ₂)
    let F_1 : ℂ → ℂ → ℂ := fun ζ₁ ζ₂ ↦
      ((((ζ₁ - z₀) / (ζ₁ - p.1) ^ 2) * ((ζ₂ - w₀) / (ζ₂ - p.2))) * g (ζ₁, ζ₂)) * h.1
    let F_2 : ℂ → ℂ → ℂ := fun ζ₁ ζ₂ ↦
      ((((ζ₁ - z₀) / (ζ₁ - p.1)) * ((ζ₂ - w₀) / (ζ₂ - p.2) ^ 2)) * g (ζ₁, ζ₂)) * h.2
    let R_rem : ℂ → ℂ → ℂ := fun ζ₁ ζ₂ ↦ F_ph ζ₁ ζ₂ - F_p ζ₁ ζ₂ - (F_1 ζ₁ ζ₂ + F_2 ζ₁ ζ₂)
    have hcont_Fph : Continuous (fun t : ℝ × ℝ ↦ F_ph (circleMap z₀ r t.1) (circleMap w₀ r t.2)) := by
      refine Continuous.mul (Continuous.mul ?_ ?_) hcont_g
      · exact ((continuous_circleMap z₀ r).comp continuous_fst |>.sub continuous_const).div
          (((continuous_circleMap z₀ r).comp continuous_fst).sub continuous_const)
          (fun t ↦ norm_pos_iff.mp (by linarith [hden1h t.1]))
      · exact ((continuous_circleMap w₀ r).comp continuous_snd |>.sub continuous_const).div
          (((continuous_circleMap w₀ r).comp continuous_snd).sub continuous_const)
          (fun t ↦ norm_pos_iff.mp (by linarith [hden2h t.2]))
    have hcont_Fp : Continuous (fun t : ℝ × ℝ ↦ F_p (circleMap z₀ r t.1) (circleMap w₀ r t.2)) := by
      refine Continuous.mul (Continuous.mul ?_ ?_) hcont_g
      · exact ((continuous_circleMap z₀ r).comp continuous_fst |>.sub continuous_const).div
          (((continuous_circleMap z₀ r).comp continuous_fst).sub continuous_const)
          (fun t ↦ norm_pos_iff.mp (by linarith [hden1 t.1]))
      · exact ((continuous_circleMap w₀ r).comp continuous_snd |>.sub continuous_const).div
          (((continuous_circleMap w₀ r).comp continuous_snd).sub continuous_const)
          (fun t ↦ norm_pos_iff.mp (by linarith [hden2 t.2]))
    have hcont_F1 : Continuous (fun t : ℝ × ℝ ↦ F_1 (circleMap z₀ r t.1) (circleMap w₀ r t.2)) := by
      refine Continuous.mul (Continuous.mul (Continuous.mul ?_ ?_) hcont_g) continuous_const
      · exact ((continuous_circleMap z₀ r).comp continuous_fst |>.sub continuous_const).div
          ((((continuous_circleMap z₀ r).comp continuous_fst).sub continuous_const).pow 2)
          (fun t ↦ pow_ne_zero 2 (norm_pos_iff.mp (by linarith [hden1 t.1])))
      · exact ((continuous_circleMap w₀ r).comp continuous_snd |>.sub continuous_const).div
          (((continuous_circleMap w₀ r).comp continuous_snd).sub continuous_const)
          (fun t ↦ norm_pos_iff.mp (by linarith [hden2 t.2]))
    have hcont_F2 : Continuous (fun t : ℝ × ℝ ↦ F_2 (circleMap z₀ r t.1) (circleMap w₀ r t.2)) := by
      refine Continuous.mul (Continuous.mul (Continuous.mul ?_ ?_) hcont_g) continuous_const
      · exact ((continuous_circleMap z₀ r).comp continuous_fst |>.sub continuous_const).div
          (((continuous_circleMap z₀ r).comp continuous_fst).sub continuous_const)
          (fun t ↦ norm_pos_iff.mp (by linarith [hden1 t.1]))
      · exact ((continuous_circleMap w₀ r).comp continuous_snd |>.sub continuous_const).div
          ((((continuous_circleMap w₀ r).comp continuous_snd).sub continuous_const).pow 2)
          (fun t ↦ pow_ne_zero 2 (norm_pos_iff.mp (by linarith [hden2 t.2])))
    have hcomb :
        cauchyPolydiscIntegral z₀ w₀ r g (p + h) -
          cauchyPolydiscIntegral z₀ w₀ r g p - L h =
        Real.circleAverage (fun ζ₁ ↦ Real.circleAverage (fun ζ₂ ↦ R_rem ζ₁ ζ₂) w₀ r) z₀ r := by
      have hLh : L h = A₁ * h.1 + A₂ * h.2 := by simp [L]
      rw [hLh, doubleCircleAverage_mul_const _ h.1, doubleCircleAverage_mul_const _ h.2,
        doubleCircleAverage_add hcont_F1 hcont_F2]
      unfold cauchyPolydiscIntegral
      change Real.circleAverage (fun ζ₁ ↦ Real.circleAverage (fun ζ₂ ↦ F_ph ζ₁ ζ₂) w₀ r) z₀ r -
          Real.circleAverage (fun ζ₁ ↦ Real.circleAverage (fun ζ₂ ↦ F_p ζ₁ ζ₂) w₀ r) z₀ r -
          Real.circleAverage (fun ζ₁ ↦ Real.circleAverage (fun ζ₂ ↦ F_1 ζ₁ ζ₂ + F_2 ζ₁ ζ₂) w₀ r) z₀ r = _
      rw [doubleCircleAverage_sub hcont_Fph hcont_Fp,
        doubleCircleAverage_sub (hcont_Fph.sub hcont_Fp) (hcont_F1.add hcont_F2)]
    rw [hcomb]
    refine norm_circleAverage_le (fun θ₁ _ ↦ ?_)
    refine norm_circleAverage_le (fun θ₂ _ ↦ ?_)
    let ζ₁ := circleMap z₀ r θ₁
    let ζ₂ := circleMap w₀ r θ₂
    let u₁ := ζ₁ - p.1
    let u₂ := ζ₂ - p.2
    have hu₁_ge : δ ≤ ‖u₁‖ := hden1 θ₁
    have hu₂_ge : δ ≤ ‖u₂‖ := hden2 θ₂
    have huh₁_ge : δ / 2 ≤ ‖u₁ - h.1‖ := by
      simpa [u₁, sub_add_eq_sub_sub] using hden1h θ₁
    have huh₂_ge : δ / 2 ≤ ‖u₂ - h.2‖ := by
      simpa [u₂, sub_add_eq_sub_sub] using hden2h θ₂
    have hu₁_ne : u₁ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hu₂_ne : u₂ ≠ 0 := norm_pos_iff.mp (by linarith)
    have huh₁_ne : u₁ - h.1 ≠ 0 := norm_pos_iff.mp (by linarith)
    have huh₂_ne : u₂ - h.2 ≠ 0 := norm_pos_iff.mp (by linarith)
    have hfac : R_rem ζ₁ ζ₂ =
        (ζ₁ - z₀) * (ζ₂ - w₀) *
          (h.1 ^ 2 / (u₁ ^ 2 * (u₁ - h.1) * u₂) +
           h.2 ^ 2 / (u₁ * u₂ ^ 2 * (u₂ - h.2)) +
           (h.1 * h.2) / (u₁ * (u₁ - h.1) * u₂ * (u₂ - h.2))) *
          g (ζ₁, ζ₂) := by
      have halg := cauchy2d_remainder_algebra hu₁_ne hu₂_ne huh₁_ne huh₂_ne
      simp only [R_rem, F_ph, F_p, F_1, F_2]
      have hsub1 : ζ₁ - (p.1 + h.1) = u₁ - h.1 := by simp [u₁]; ring
      have hsub2 : ζ₂ - (p.2 + h.2) = u₂ - h.2 := by simp [u₂]; ring
      rw [hsub1, hsub2]
      have hLHS :
          (((ζ₁ - z₀) / (u₁ - h.1)) * ((ζ₂ - w₀) / (u₂ - h.2))) * g (ζ₁, ζ₂) -
            (((ζ₁ - z₀) / u₁) * ((ζ₂ - w₀) / u₂)) * g (ζ₁, ζ₂) -
            ((((ζ₁ - z₀) / u₁ ^ 2) * ((ζ₂ - w₀) / u₂)) * g (ζ₁, ζ₂) * h.1 +
              (((ζ₁ - z₀) / u₁) * ((ζ₂ - w₀) / u₂ ^ 2)) * g (ζ₁, ζ₂) * h.2) =
          (ζ₁ - z₀) * (ζ₂ - w₀) *
            ((1 / (u₁ - h.1)) * (1 / (u₂ - h.2)) - (1 / u₁) * (1 / u₂) -
              ((1 / u₁ ^ 2) * (1 / u₂) * h.1 + (1 / u₁) * (1 / u₂ ^ 2) * h.2)) *
            g (ζ₁, ζ₂) := by
        field_simp [hu₁_ne, hu₂_ne, huh₁_ne, huh₂_ne]
      rw [hLHS, halg]
    rw [hfac, norm_mul, norm_mul, norm_mul]
    have hζ₁_norm : ‖ζ₁ - z₀‖ = r := by rw [norm_circleMap_sub, abs_of_pos hr]
    have hζ₂_norm : ‖ζ₂ - w₀‖ = r := by rw [norm_circleMap_sub, abs_of_pos hr]
    have hg_le : ‖g (ζ₁, ζ₂)‖ ≤ M := hMg ζ₁ (circleMap_mem_sphere hr θ₁) ζ₂ (circleMap_mem_sphere hr θ₂)
    have hterm1 : ‖h.1 ^ 2 / (u₁ ^ 2 * (u₁ - h.1) * u₂)‖ ≤ 2 * ‖h‖ ^ 2 / δ ^ 4 := by
      rw [norm_div, norm_pow, norm_mul, norm_mul, norm_pow]
      have hnum : ‖h.1‖ ^ 2 ≤ ‖h‖ ^ 2 := by nlinarith [norm_fst_le h, norm_nonneg h.1]
      have hden : δ ^ 4 / 2 ≤ ‖u₁‖ ^ 2 * ‖u₁ - h.1‖ * ‖u₂‖ := by
        have h1 : δ ^ 2 ≤ ‖u₁‖ ^ 2 := by nlinarith
        have h2 : δ ^ 2 * (δ / 2) ≤ ‖u₁‖ ^ 2 * ‖u₁ - h.1‖ :=
          mul_le_mul h1 huh₁_ge (by positivity) (by positivity)
        have h3 := mul_le_mul h2 hu₂_ge (by positivity) (by positivity)
        linarith
      calc
        ‖h.1‖ ^ 2 / (‖u₁‖ ^ 2 * ‖u₁ - h.1‖ * ‖u₂‖)
          ≤ ‖h‖ ^ 2 / (δ ^ 4 / 2) := div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 2 * ‖h‖ ^ 2 / δ ^ 4 := by ring
    have hterm2 : ‖h.2 ^ 2 / (u₁ * u₂ ^ 2 * (u₂ - h.2))‖ ≤ 2 * ‖h‖ ^ 2 / δ ^ 4 := by
      rw [norm_div, norm_pow, norm_mul, norm_mul, norm_pow]
      have hnum : ‖h.2‖ ^ 2 ≤ ‖h‖ ^ 2 := by nlinarith [norm_snd_le h, norm_nonneg h.2]
      have hden : δ ^ 4 / 2 ≤ ‖u₁‖ * ‖u₂‖ ^ 2 * ‖u₂ - h.2‖ := by
        have h1 : δ ^ 2 ≤ ‖u₂‖ ^ 2 := by nlinarith
        have h2 : δ * δ ^ 2 ≤ ‖u₁‖ * ‖u₂‖ ^ 2 :=
          mul_le_mul hu₁_ge h1 (by positivity) (by positivity)
        have h3 := mul_le_mul h2 huh₂_ge (by positivity) (by positivity)
        linarith
      calc
        ‖h.2‖ ^ 2 / (‖u₁‖ * ‖u₂‖ ^ 2 * ‖u₂ - h.2‖)
          ≤ ‖h‖ ^ 2 / (δ ^ 4 / 2) := div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 2 * ‖h‖ ^ 2 / δ ^ 4 := by ring
    have hterm3 : ‖(h.1 * h.2) / (u₁ * (u₁ - h.1) * u₂ * (u₂ - h.2))‖ ≤ 4 * ‖h‖ ^ 2 / δ ^ 4 := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul]
      have hnum : ‖h.1‖ * ‖h.2‖ ≤ ‖h‖ ^ 2 := by
        calc ‖h.1‖ * ‖h.2‖ ≤ ‖h‖ * ‖h‖ :=
              mul_le_mul (norm_fst_le h) (norm_snd_le h) (norm_nonneg _) (norm_nonneg _)
          _ = ‖h‖ ^ 2 := by ring
      have hden : δ ^ 4 / 4 ≤ ‖u₁‖ * ‖u₁ - h.1‖ * ‖u₂‖ * ‖u₂ - h.2‖ := by
        have h1 : δ * (δ / 2) ≤ ‖u₁‖ * ‖u₁ - h.1‖ :=
          mul_le_mul hu₁_ge huh₁_ge (by positivity) (by positivity)
        have h2 : δ * (δ / 2) ≤ ‖u₂‖ * ‖u₂ - h.2‖ :=
          mul_le_mul hu₂_ge huh₂_ge (by positivity) (by positivity)
        have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith
      calc
        ‖h.1‖ * ‖h.2‖ / (‖u₁‖ * ‖u₁ - h.1‖ * ‖u₂‖ * ‖u₂ - h.2‖)
          ≤ ‖h‖ ^ 2 / (δ ^ 4 / 4) := div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 4 * ‖h‖ ^ 2 / δ ^ 4 := by ring
    have hsum_le :
        ‖h.1 ^ 2 / (u₁ ^ 2 * (u₁ - h.1) * u₂) +
          h.2 ^ 2 / (u₁ * u₂ ^ 2 * (u₂ - h.2)) +
          (h.1 * h.2) / (u₁ * (u₁ - h.1) * u₂ * (u₂ - h.2))‖ ≤
        8 * ‖h‖ ^ 2 / δ ^ 4 := by
      calc
        ‖h.1 ^ 2 / (u₁ ^ 2 * (u₁ - h.1) * u₂) +
            h.2 ^ 2 / (u₁ * u₂ ^ 2 * (u₂ - h.2)) +
            (h.1 * h.2) / (u₁ * (u₁ - h.1) * u₂ * (u₂ - h.2))‖
          ≤ ‖h.1 ^ 2 / (u₁ ^ 2 * (u₁ - h.1) * u₂) +
              h.2 ^ 2 / (u₁ * u₂ ^ 2 * (u₂ - h.2))‖ +
            ‖(h.1 * h.2) / (u₁ * (u₁ - h.1) * u₂ * (u₂ - h.2))‖ := norm_add_le _ _
        _ ≤ (‖h.1 ^ 2 / (u₁ ^ 2 * (u₁ - h.1) * u₂)‖ +
              ‖h.2 ^ 2 / (u₁ * u₂ ^ 2 * (u₂ - h.2))‖) +
            ‖(h.1 * h.2) / (u₁ * (u₁ - h.1) * u₂ * (u₂ - h.2))‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ (2 * ‖h‖ ^ 2 / δ ^ 4 + 2 * ‖h‖ ^ 2 / δ ^ 4) + 4 * ‖h‖ ^ 2 / δ ^ 4 := by
            gcongr
        _ = 8 * ‖h‖ ^ 2 / δ ^ 4 := by ring
    rw [hζ₁_norm, hζ₂_norm]
    calc
      r * r * ‖h.1 ^ 2 / (u₁ ^ 2 * (u₁ - h.1) * u₂) +
          h.2 ^ 2 / (u₁ * u₂ ^ 2 * (u₂ - h.2)) +
          (h.1 * h.2) / (u₁ * (u₁ - h.1) * u₂ * (u₂ - h.2))‖ * ‖g (ζ₁, ζ₂)‖
        ≤ r * r * (8 * ‖h‖ ^ 2 / δ ^ 4) * M := by gcongr
      _ = C * ‖h‖ ^ 2 := by simp only [C]; ring
  refine ⟨L, hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_⟩
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨min (δ / 2) (ε / (C + 1)), by positivity, ?_⟩
  intro h hh
  rw [dist_zero_right] at hh
  have h1 : ‖h‖ ≤ δ / 2 := (lt_of_lt_of_le hh (min_le_left _ _)).le
  have h2 : ‖h‖ ≤ ε / (C + 1) := (lt_of_lt_of_le hh (min_le_right _ _)).le
  calc
    ‖cauchyPolydiscIntegral z₀ w₀ r g (p + h) -
        cauchyPolydiscIntegral z₀ w₀ r g p - L h‖
      ≤ C * ‖h‖ ^ 2 := hrem_bound h h1
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        have hC1 : C ≤ C + 1 := by linarith
        calc C * ‖h‖ ≤ (C + 1) * (ε / (C + 1)) :=
              mul_le_mul hC1 h2 (norm_nonneg h) (by positivity)
          _ = ε := by field_simp [show C + 1 ≠ 0 by positivity]

/-- Locally uniform limit of holomorphic functions on an open set `Ω ⊆ ℂ × ℂ` is holomorphic
on `Ω`. -/
lemma differentiableOn_of_uniformLimit_on_closedBall {Ω : Set (ℂ × ℂ)}
    {F : ℕ → ℂ × ℂ → ℂ} {G : ℂ × ℂ → ℂ}
    (hF : ∀ n, DifferentiableOn ℂ (F n) Ω)
    (hunif : ∀ p ∈ Ω, ∃ r > 0, Metric.closedBall p r ⊆ Ω ∧
      TendstoUniformlyOn F G atTop (Metric.closedBall p r)) :
    DifferentiableOn ℂ G Ω := by
  intro p hp
  rcases hunif p hp with ⟨r, hr, hsub, htu⟩
  have hsub_prod : Metric.closedBall p.1 r ×ˢ Metric.closedBall p.2 r ⊆ Ω := by
    rwa [← closedBall_prod_eq]
  have hG_cont : ContinuousOn G (Metric.closedBall p r) :=
    htu.continuousOn (Filter.Frequently.of_forall (fun n ↦ (hF n).continuousOn.mono hsub))
  have htorus_sub : Metric.sphere p.1 r ×ˢ Metric.sphere p.2 r ⊆ Metric.closedBall p r := by
    rw [closedBall_prod_eq]
    exact Set.prod_mono Metric.sphere_subset_closedBall Metric.sphere_subset_closedBall
  have hG_torus : ContinuousOn G (Metric.sphere p.1 r ×ˢ Metric.sphere p.2 r) :=
    hG_cont.mono htorus_sub
  have hEq : Set.EqOn G (cauchyPolydiscIntegral p.1 p.2 r G) (Metric.ball p r) := by
    intro q hq
    have hq_cl : q ∈ Metric.closedBall p r := Metric.ball_subset_closedBall hq
    have hlim1 : Tendsto (fun n ↦ F n q) atTop (𝓝 (G q)) := htu.tendsto_at hq_cl
    have hlim2 : Tendsto (fun n ↦ F n q) atTop (𝓝 (cauchyPolydiscIntegral p.1 p.2 r G q)) := by
      have hrewrite : ∀ n, F n q = cauchyPolydiscIntegral p.1 p.2 r (F n) q :=
        fun n ↦ (polydisc_cauchyIntegral hr (hF n) hsub_prod hq).symm
      simp_rw [hrewrite]
      rw [ball_prod_eq] at hq
      let δ : ℝ := min (r - ‖q.1 - p.1‖) (r - ‖q.2 - p.2‖)
      have hδ : 0 < δ := by
        simp only [δ, lt_min_iff, sub_pos]
        exact ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hq.1,
               by simpa [Metric.mem_ball, dist_eq_norm] using hq.2⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      let K : ℝ := r ^ 2 / δ ^ 2
      have hK : 0 < K := by positivity
      have htu_met := Metric.tendstoUniformlyOn_iff.mp htu (ε / (2 * K)) (by positivity)
      rcases Filter.eventually_atTop.mp htu_met with ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hcont_fn : ContinuousOn (F n) (Metric.sphere p.1 r ×ˢ Metric.sphere p.2 r) :=
        ((hF n).continuousOn.mono hsub).mono htorus_sub
      have hden1 : ∀ θ₁ : ℝ, δ ≤ ‖circleMap p.1 r θ₁ - q.1‖ := fun θ₁ ↦ by
        have hnorm : ‖circleMap p.1 r θ₁ - p.1‖ = r := by rw [norm_circleMap_sub, abs_of_pos hr]
        have htri : ‖circleMap p.1 r θ₁ - p.1‖ ≤ ‖circleMap p.1 r θ₁ - q.1‖ + ‖q.1 - p.1‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (circleMap p.1 r θ₁ - q.1) (q.1 - p.1)
        linarith [min_le_left (r - ‖q.1 - p.1‖) (r - ‖q.2 - p.2‖)]
      have hden2 : ∀ θ₂ : ℝ, δ ≤ ‖circleMap p.2 r θ₂ - q.2‖ := fun θ₂ ↦ by
        have hnorm : ‖circleMap p.2 r θ₂ - p.2‖ = r := by rw [norm_circleMap_sub, abs_of_pos hr]
        have htri : ‖circleMap p.2 r θ₂ - p.2‖ ≤ ‖circleMap p.2 r θ₂ - q.2‖ + ‖q.2 - p.2‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (circleMap p.2 r θ₂ - q.2) (q.2 - p.2)
        linarith [min_le_right (r - ‖q.1 - p.1‖) (r - ‖q.2 - p.2‖)]
      have hkern_cont : Continuous (fun t : ℝ × ℝ ↦
          ((circleMap p.1 r t.1 - p.1) / (circleMap p.1 r t.1 - q.1)) *
          ((circleMap p.2 r t.2 - p.2) / (circleMap p.2 r t.2 - q.2))) := by
        refine Continuous.mul ?_ ?_
        · exact ((continuous_circleMap p.1 r).comp continuous_fst |>.sub continuous_const).div
            (((continuous_circleMap p.1 r).comp continuous_fst).sub continuous_const)
            (fun t ↦ norm_pos_iff.mp (by linarith [hden1 t.1]))
        · exact ((continuous_circleMap p.2 r).comp continuous_snd |>.sub continuous_const).div
            (((continuous_circleMap p.2 r).comp continuous_snd).sub continuous_const)
            (fun t ↦ norm_pos_iff.mp (by linarith [hden2 t.2]))
      have hmap_torus : Continuous (fun t : ℝ × ℝ ↦ (circleMap p.1 r t.1, circleMap p.2 r t.2)) :=
        ((continuous_circleMap p.1 r).comp continuous_fst).prodMk
          ((continuous_circleMap p.2 r).comp continuous_snd)
      have hFn_c : Continuous (fun t : ℝ × ℝ ↦
          (((circleMap p.1 r t.1 - p.1) / (circleMap p.1 r t.1 - q.1)) *
           ((circleMap p.2 r t.2 - p.2) / (circleMap p.2 r t.2 - q.2))) *
            F n (circleMap p.1 r t.1, circleMap p.2 r t.2)) :=
        hkern_cont.mul (hcont_fn.comp_continuous hmap_torus
          fun t ↦ ⟨circleMap_mem_sphere hr t.1, circleMap_mem_sphere hr t.2⟩)
      have hG_c : Continuous (fun t : ℝ × ℝ ↦
          (((circleMap p.1 r t.1 - p.1) / (circleMap p.1 r t.1 - q.1)) *
           ((circleMap p.2 r t.2 - p.2) / (circleMap p.2 r t.2 - q.2))) *
            G (circleMap p.1 r t.1, circleMap p.2 r t.2)) :=
        hkern_cont.mul (hG_torus.comp_continuous hmap_torus
          fun t ↦ ⟨circleMap_mem_sphere hr t.1, circleMap_mem_sphere hr t.2⟩)
      have hdiff_eq :
          cauchyPolydiscIntegral p.1 p.2 r (F n) q - cauchyPolydiscIntegral p.1 p.2 r G q =
          Real.circleAverage
            (fun ζ₁ ↦ Real.circleAverage
              (fun ζ₂ ↦ (((ζ₁ - p.1) / (ζ₁ - q.1)) * ((ζ₂ - p.2) / (ζ₂ - q.2))) *
                (F n (ζ₁, ζ₂) - G (ζ₁, ζ₂)))
              p.2 r)
            p.1 r := by
        unfold cauchyPolydiscIntegral
        rw [doubleCircleAverage_sub hFn_c hG_c]
        simp_rw [mul_sub]
      rw [hdiff_eq]
      have hbound_le :
          ‖Real.circleAverage
            (fun ζ₁ ↦ Real.circleAverage
              (fun ζ₂ ↦ (((ζ₁ - p.1) / (ζ₁ - q.1)) * ((ζ₂ - p.2) / (ζ₂ - q.2))) *
                (F n (ζ₁, ζ₂) - G (ζ₁, ζ₂)))
              p.2 r)
            p.1 r‖ ≤ ε / 2 := by
        refine norm_circleAverage_le (fun θ₁ _ ↦ ?_)
        refine norm_circleAverage_le (fun θ₂ _ ↦ ?_)
        rw [norm_mul, norm_mul, norm_div, norm_div]
        have hζ₁_norm : ‖circleMap p.1 r θ₁ - p.1‖ = r := by rw [norm_circleMap_sub, abs_of_pos hr]
        have hζ₂_norm : ‖circleMap p.2 r θ₂ - p.2‖ = r := by rw [norm_circleMap_sub, abs_of_pos hr]
        have hmem_cl : (circleMap p.1 r θ₁, circleMap p.2 r θ₂) ∈ Metric.closedBall p r :=
          htorus_sub ⟨circleMap_mem_sphere hr θ₁, circleMap_mem_sphere hr θ₂⟩
        have hfg : ‖F n (circleMap p.1 r θ₁, circleMap p.2 r θ₂) -
            G (circleMap p.1 r θ₁, circleMap p.2 r θ₂)‖ < ε / (2 * K) := by
          simpa [dist_eq_norm, norm_sub_rev] using hN n hn _ hmem_cl
        rw [hζ₁_norm, hζ₂_norm]
        have h1 : r / ‖circleMap p.1 r θ₁ - q.1‖ ≤ r / δ :=
          div_le_div_of_nonneg_left hr.le hδ (hden1 θ₁)
        have h2 : r / ‖circleMap p.2 r θ₂ - q.2‖ ≤ r / δ :=
          div_le_div_of_nonneg_left hr.le hδ (hden2 θ₂)
        calc
          (r / ‖circleMap p.1 r θ₁ - q.1‖) * (r / ‖circleMap p.2 r θ₂ - q.2‖) *
              ‖F n (circleMap p.1 r θ₁, circleMap p.2 r θ₂) -
                G (circleMap p.1 r θ₁, circleMap p.2 r θ₂)‖
            ≤ (r / δ) * (r / δ) * (ε / (2 * K)) := by
              exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) hfg.le
                (norm_nonneg _) (by positivity)
          _ = ε / 2 := by simp only [K]; field_simp [hr.ne', hδ.ne']
      linarith
    exact tendsto_nhds_unique hlim1 hlim2
  have hdiff_c : DifferentiableAt ℂ (cauchyPolydiscIntegral p.1 p.2 r G) p :=
    differentiableAt_cauchyPolydiscIntegral hr hG_torus (Metric.mem_ball_self hr)
  have hdiff_G : DifferentiableAt ℂ G p :=
    hdiff_c.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds p hr) hEq)
  exact hdiff_G.differentiableWithinAt

/-! ### Local $L^2$-Lipschitz Estimate -/

/-- Local Lipschitz estimate for holomorphic $L^2$ functions: if `Metric.ball p₀ (2 * r) ⊆ Ω`
and `p ∈ Metric.ball p₀ (r / 2)`, then
`‖F p - F p₀‖ ≤ (10 / (π r³)) * ‖p - p₀‖ * ‖f‖_{L²(Ω)}`. -/
lemma polydisc_lipschitz_L2 {Ω : Set (ℂ × ℂ)} {f : Lp ℂ 2 (volume.restrict Ω)}
    {F : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F Ω)
    (hEq : (f : ℂ × ℂ → ℂ) =ᵐ[volume.restrict Ω] F)
    {p₀ p : ℂ × ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball p₀ (2 * r) ⊆ Ω) (hp : p ∈ Metric.ball p₀ (r / 2)) :
    ‖F p - F p₀‖ ≤ (10 / (Real.pi * r ^ 3)) * ‖p - p₀‖ * ‖f‖ := by
  have hsub_cl : Metric.closedBall p₀.1 r ×ˢ Metric.closedBall p₀.2 r ⊆ Ω := by
    rw [← closedBall_prod_eq]
    exact (Metric.closedBall_subset_ball (by linarith)).trans hsub
  have hp_r : p ∈ Metric.ball p₀ r := Metric.ball_subset_ball (by linarith) hp
  have hFp := polydisc_cauchyIntegral hr hF hsub_cl hp_r
  have hFp0 := polydisc_cauchyIntegral hr hF hsub_cl (Metric.mem_ball_self hr)
  have hp_norm : ‖p - p₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hp
  have hp1_norm : ‖p.1 - p₀.1‖ ≤ ‖p - p₀‖ := norm_fst_le (p - p₀)
  have hp2_norm : ‖p.2 - p₀.2‖ ≤ ‖p - p₀‖ := norm_snd_le (p - p₀)
  have hden1 : ∀ θ₁ : ℝ, r / 2 ≤ ‖circleMap p₀.1 r θ₁ - p.1‖ := fun θ₁ ↦ by
    have hnorm : ‖circleMap p₀.1 r θ₁ - p₀.1‖ = r := by rw [norm_circleMap_sub, abs_of_pos hr]
    have htri : ‖circleMap p₀.1 r θ₁ - p₀.1‖ ≤
        ‖circleMap p₀.1 r θ₁ - p.1‖ + ‖p.1 - p₀.1‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (circleMap p₀.1 r θ₁ - p.1) (p.1 - p₀.1)
    linarith
  have hden2 : ∀ θ₂ : ℝ, r / 2 ≤ ‖circleMap p₀.2 r θ₂ - p.2‖ := fun θ₂ ↦ by
    have hnorm : ‖circleMap p₀.2 r θ₂ - p₀.2‖ = r := by rw [norm_circleMap_sub, abs_of_pos hr]
    have htri : ‖circleMap p₀.2 r θ₂ - p₀.2‖ ≤
        ‖circleMap p₀.2 r θ₂ - p.2‖ + ‖p.2 - p₀.2‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (circleMap p₀.2 r θ₂ - p.2) (p.2 - p₀.2)
    linarith
  have hcont_F : ContinuousOn F (Metric.sphere p₀.1 r ×ˢ Metric.sphere p₀.2 r) :=
    (hF.continuousOn.mono hsub_cl).mono
      (Set.prod_mono Metric.sphere_subset_closedBall Metric.sphere_subset_closedBall)
  have hmap_torus : Continuous (fun t : ℝ × ℝ ↦ (circleMap p₀.1 r t.1, circleMap p₀.2 r t.2)) :=
    ((continuous_circleMap p₀.1 r).comp continuous_fst).prodMk
      ((continuous_circleMap p₀.2 r).comp continuous_snd)
  have hF_c : Continuous (fun t : ℝ × ℝ ↦ F (circleMap p₀.1 r t.1, circleMap p₀.2 r t.2)) :=
    hcont_F.comp_continuous hmap_torus
      fun t ↦ ⟨circleMap_mem_sphere hr t.1, circleMap_mem_sphere hr t.2⟩
  have hkern_c : Continuous (fun t : ℝ × ℝ ↦
      ((circleMap p₀.1 r t.1 - p₀.1) / (circleMap p₀.1 r t.1 - p.1)) *
      ((circleMap p₀.2 r t.2 - p₀.2) / (circleMap p₀.2 r t.2 - p.2))) := by
    refine Continuous.mul ?_ ?_
    · exact ((continuous_circleMap p₀.1 r).comp continuous_fst |>.sub continuous_const).div
        (((continuous_circleMap p₀.1 r).comp continuous_fst).sub continuous_const)
        (fun t ↦ norm_pos_iff.mp (by linarith [hden1 t.1]))
    · exact ((continuous_circleMap p₀.2 r).comp continuous_snd |>.sub continuous_const).div
        (((continuous_circleMap p₀.2 r).comp continuous_snd).sub continuous_const)
        (fun t ↦ norm_pos_iff.mp (by linarith [hden2 t.2]))
  have hFp0_simp : F p₀ = Real.circleAverage
      (fun ζ₁ ↦ Real.circleAverage (fun ζ₂ ↦ F (ζ₁, ζ₂)) p₀.2 r) p₀.1 r := by
    rw [← hFp0]
    unfold cauchyPolydiscIntegral
    simp_rw [Real.circleAverage_def]
    congr 1
    refine intervalIntegral.integral_congr (fun θ₁ _ ↦ ?_)
    congr 1
    refine intervalIntegral.integral_congr (fun θ₂ _ ↦ ?_)
    have h1 : circleMap p₀.1 r θ₁ - p₀.1 ≠ 0 := by
      have : ‖circleMap p₀.1 r θ₁ - p₀.1‖ = r := by rw [norm_circleMap_sub, abs_of_pos hr]
      exact norm_pos_iff.mp (by linarith)
    have h2 : circleMap p₀.2 r θ₂ - p₀.2 ≠ 0 := by
      have : ‖circleMap p₀.2 r θ₂ - p₀.2‖ = r := by rw [norm_circleMap_sub, abs_of_pos hr]
      exact norm_pos_iff.mp (by linarith)
    rw [div_self h1, div_self h2, one_mul, one_mul]
  have hdiff : F p - F p₀ = Real.circleAverage
      (fun ζ₁ ↦ Real.circleAverage
        (fun ζ₂ ↦ ((((ζ₁ - p₀.1) / (ζ₁ - p.1)) * ((ζ₂ - p₀.2) / (ζ₂ - p.2))) - 1) * F (ζ₁, ζ₂))
        p₀.2 r)
      p₀.1 r := by
    rw [← hFp, hFp0_simp]
    unfold cauchyPolydiscIntegral
    rw [doubleCircleAverage_sub (hkern_c.mul hF_c) hF_c]
    simp_rw [sub_mul, one_mul]
  rw [hdiff]
  refine norm_circleAverage_le (fun θ₁ _ ↦ ?_)
  refine norm_circleAverage_le (fun θ₂ _ ↦ ?_)
  let ζ₁ := circleMap p₀.1 r θ₁
  let ζ₂ := circleMap p₀.2 r θ₂
  have hζ₁_norm : ‖ζ₁ - p₀.1‖ = r := by rw [norm_circleMap_sub, abs_of_pos hr]
  have hζ₂_norm : ‖ζ₂ - p₀.2‖ = r := by rw [norm_circleMap_sub, abs_of_pos hr]
  have hζ_ball : Metric.ball (ζ₁, ζ₂) r ⊆ Ω := by
    intro q hq
    apply hsub
    rw [Metric.mem_ball] at hq ⊢
    have hdist_ζ : dist (ζ₁, ζ₂) p₀ = r := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, hζ₁_norm, hζ₂_norm, max_self]
    calc dist q p₀ ≤ dist q (ζ₁, ζ₂) + dist (ζ₁, ζ₂) p₀ := dist_triangle _ _ _
      _ < r + r := by linarith
      _ = 2 * r := by ring
  have hF_bound : ‖F (ζ₁, ζ₂)‖ ≤ (Real.pi * r ^ 2)⁻¹ * ‖f‖ :=
    polydisc_L2_eval_bound hF hEq hr hζ_ball
  have hne1 : ζ₁ - p.1 ≠ 0 := norm_pos_iff.mp (by linarith [hden1 θ₁])
  have hne2 : ζ₂ - p.2 ≠ 0 := norm_pos_iff.mp (by linarith [hden2 θ₂])
  have hk_id : ((ζ₁ - p₀.1) / (ζ₁ - p.1)) * ((ζ₂ - p₀.2) / (ζ₂ - p.2)) - 1 =
      ((p.1 - p₀.1) * (ζ₂ - p₀.2) + (ζ₁ - p.1) * (p.2 - p₀.2)) /
        ((ζ₁ - p.1) * (ζ₂ - p.2)) := by
    field_simp [hne1, hne2]
    ring
  have hζ₁p_le : ‖ζ₁ - p.1‖ ≤ 3 / 2 * r := by
    have htri : ‖ζ₁ - p.1‖ ≤ ‖ζ₁ - p₀.1‖ + ‖p₀.1 - p.1‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (ζ₁ - p₀.1) (p₀.1 - p.1)
    rw [norm_sub_rev p₀.1 p.1] at htri
    linarith
  have hk_bound : ‖((ζ₁ - p₀.1) / (ζ₁ - p.1)) * ((ζ₂ - p₀.2) / (ζ₂ - p.2)) - 1‖ ≤
      (10 / r) * ‖p - p₀‖ := by
    rw [hk_id, norm_div, norm_mul]
    have hnum : ‖(p.1 - p₀.1) * (ζ₂ - p₀.2) + (ζ₁ - p.1) * (p.2 - p₀.2)‖ ≤
        5 / 2 * r * ‖p - p₀‖ := by
      have h1 := norm_add_le ((p.1 - p₀.1) * (ζ₂ - p₀.2)) ((ζ₁ - p.1) * (p.2 - p₀.2))
      rw [norm_mul, norm_mul, hζ₂_norm] at h1
      have ha : ‖p.1 - p₀.1‖ * r ≤ ‖p - p₀‖ * r := mul_le_mul_of_nonneg_right hp1_norm hr.le
      have hb : ‖ζ₁ - p.1‖ * ‖p.2 - p₀.2‖ ≤ (3 / 2 * r) * ‖p - p₀‖ :=
        mul_le_mul hζ₁p_le hp2_norm (norm_nonneg _) (by positivity)
      linarith
    have hden : (r / 2) * (r / 2) ≤ ‖ζ₁ - p.1‖ * ‖ζ₂ - p.2‖ :=
      mul_le_mul (hden1 θ₁) (hden2 θ₂) (by positivity) (by positivity)
    calc
      ‖(p.1 - p₀.1) * (ζ₂ - p₀.2) + (ζ₁ - p.1) * (p.2 - p₀.2)‖ /
          (‖ζ₁ - p.1‖ * ‖ζ₂ - p.2‖)
        ≤ (5 / 2 * r * ‖p - p₀‖) / ((r / 2) * (r / 2)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (10 / r) * ‖p - p₀‖ := by field_simp [hr.ne']; ring
  rw [norm_mul]
  calc
    ‖((ζ₁ - p₀.1) / (ζ₁ - p.1)) * ((ζ₂ - p₀.2) / (ζ₂ - p.2)) - 1‖ * ‖F (ζ₁, ζ₂)‖
      ≤ ((10 / r) * ‖p - p₀‖) * ((Real.pi * r ^ 2)⁻¹ * ‖f‖) :=
        mul_le_mul hk_bound hF_bound (norm_nonneg _) (by positivity)
    _ = (10 / (Real.pi * r ^ 3)) * ‖p - p₀‖ * ‖f‖ := by
        field_simp [hr.ne', Real.pi_pos.ne']

end TruthMines.LuQiKengBergmanZeros
