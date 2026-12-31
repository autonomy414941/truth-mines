module

public import TruthMines.Core.Probability.LogConcavity.Euclidean
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The strong-log-concavity variance inequality

The Maurey / Bobkov–Ledoux deduction from Prékopa–Leindler, specialized
to a constant positive lower bound on curvature. The interpolation
argument uses a quadratic remainder bound for the test function.
The infinitesimal step uses Mathlib's actual cumulant-generating function.
See Bobkov and Ledoux, *Geom. Funct. Anal.* 10 (2000), 1028–1052,
Proposition 2.1 (and the uniform convexity specialization in §3).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ProbabilityTheory NNReal

noncomputable section

namespace TruthMines.Core.Probability.LogConcavity

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem quadratic_remainder {f : E → ℝ} (hf : Differentiable ℝ f)
    {K : ℝ≥0} (hK : LipschitzWith K (fderiv ℝ f)) (z x : E) :
    |f x - f z - (fderiv ℝ f z) (x - z)| ≤ (K : ℝ) * ‖x - z‖ ^ 2 := by
  let D := fderiv ℝ f z
  let F (y : E) := f y - D y
  let S := Metric.closedBall z ‖x - z‖
  have hderiv (y : E) : HasFDerivAt F (fderiv ℝ f y - D) y :=
    (hf y).hasFDerivAt.sub D.hasFDerivAt
  have hbound (y : E) (hy : y ∈ S) : ‖fderiv ℝ f y - D‖ ≤ (K : ℝ) * ‖x - z‖ := by
    have h := hK.dist_le_mul y z
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa [S, Metric.mem_closedBall, dist_eq_norm] using hy) K.coe_nonneg)
  have hm := (convex_closedBall z ‖x - z‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ ↦ (hderiv y).hasFDerivWithinAt) hbound
    (show z ∈ S by simp [S]) (show x ∈ S by simp [S, Metric.mem_closedBall, dist_eq_norm])
  rw [Real.norm_eq_abs] at hm
  have he : F x - F z = f x - f z - D (x - z) := by simp only [F, map_sub]; ring
  rw [he] at hm
  simpa only [pow_two, mul_assoc] using hm

private theorem interpolation_bound {V f : E → ℝ} {ρ : ℝ}
    (hV : StrongConvexOn univ ρ V) (hf : Differentiable ℝ f)
    {K : ℝ≥0} (hK : LipschitzWith K (fderiv ℝ f))
    {t : ℝ} (ht : 0 < t) (hρt : 0 < ρ - 2 * t * K) (x y : E) :
    ((t * f x - V x) + (-t * f y - V y)) / 2 ≤
      (t ^ 2 / (2 * (ρ - 2 * t * K))) *
        ‖fderiv ℝ f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)‖ ^ 2 -
        V ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
  let z : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  let r := ‖x - z‖
  let D := fderiv ℝ f z
  have hx : x - z = (1 / 2 : ℝ) • (x - y) := by dsimp [z]; module
  have hy : y - z = -(x - z) := by dsimp [z]; module
  have hxr : r = (1 / 2 : ℝ) * ‖x - y‖ := by
    change ‖x - z‖ = _
    rw [hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hfx := (abs_le.mp (quadratic_remainder hf hK z x)).2
  have hfy := (abs_le.mp (quadratic_remainder hf hK z y)).1
  rw [hy, map_neg, norm_neg] at hfy
  change f x - f z - D (x - z) ≤ (K : ℝ) * r ^ 2 at hfx
  change -((K : ℝ) * r ^ 2) ≤ f y - f z - (-D (x - z)) at hfy
  have hD : D (x - z) ≤ ‖D‖ * r :=
    (le_abs_self _).trans (D.le_opNorm (x - z))
  have hfxy : f x - f y ≤ 2 * ‖D‖ * r + 2 * (K : ℝ) * r ^ 2 := by linarith
  obtain ⟨_, hV'⟩ := hV
  have hv := hV' (mem_univ x) (mem_univ y) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hv
  have hVxy : V x + V y - 2 * V z ≥ ρ * r ^ 2 := by rw [hxr]; dsimp [z]; linarith
  have hT := mul_le_mul_of_nonneg_left hfxy ht.le
  let c := ρ - 2 * t * (K : ℝ)
  have hc : 0 < c := hρt
  have hsq := sq_nonneg (c * r - t * ‖D‖)
  have hcomplete : 2 * t * ‖D‖ * r - c * r ^ 2 ≤ t ^ 2 / c * ‖D‖ ^ 2 := by
    rw [show t ^ 2 / c * ‖D‖ ^ 2 = (t ^ 2 * ‖D‖ ^ 2) / c by ring]
    apply (le_div_iff₀ hc).mpr
    nlinarith only [hsq]
  change _ / 2 ≤ t ^ 2 / (2 * c) * ‖D‖ ^ 2 - V z
  have he : t ^ 2 / (2 * c) * ‖D‖ ^ 2 = (t ^ 2 / c * ‖D‖ ^ 2) / 2 := by ring_nf
  rw [he]
  dsimp [c] at hcomplete
  linarith

end Calculus

section Cumulants

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem integrableExpSet_eq_univ_of_all {f : Ω → ℝ}
    (h : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * f x)) μ) :
    integrableExpSet f μ = univ := by
  ext t
  simp only [mem_univ, iff_true]
  exact h t

private theorem cgf_quadratic_limit {f : Ω → ℝ} (hf : AEMeasurable f μ)
    (hm : ∫ x, f x ∂μ = 0)
    (hExp : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * f x)) μ) :
    Tendsto (fun t : ℝ ↦ cgf f μ t / t ^ 2) (𝓝[>] 0) (𝓝 (Var[f; μ] / 2)) := by
  have hI : interior (integrableExpSet f μ) = univ := by rw [integrableExpSet_eq_univ_of_all hExp, interior_univ]
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet f μ) := by rw [hI]; trivial
  have hd0 : iteratedDeriv 2 (cgf f μ) 0 = Var[f; μ] := by
    rw [iteratedDeriv_two_cgf h0, deriv_cgf_zero h0, variance_of_integral_eq_zero hf hm]
    simp [hm]
  have hd : ContinuousAt (iteratedDeriv 2 (cgf f μ)) 0 := by
    rw [iteratedDeriv_eq_iterate]
    exact ((analyticOnNhd_cgf (X := f) (μ := μ)).iterated_deriv 2 0 h0).continuousAt
  refine Metric.tendsto_nhds.mpr (fun ε hε ↦ ?_)
  have hp : {u : ℝ | iteratedDeriv 2 (cgf f μ) u ∈ Metric.ball (Var[f; μ]) (2 * ε)} ∈ 𝓝 0 := by
    rw [← hd0]
    exact hd.tendsto (Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hp
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have hseg : Set.Icc 0 t ⊆ interior (integrableExpSet f μ) := by rw [hI]; exact subset_univ _
  obtain ⟨u, hu, hue⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul (X := f) (μ := μ) ht.1 hm hseg
  have hu' : u ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]
    exact hu.2.trans ht.2
  have hdu := hball hu'
  rw [mem_ofPred_eq, Metric.mem_ball, Real.dist_eq] at hdu
  rw [Real.dist_eq, hue, show iteratedDeriv 2 (cgf f μ) u * t ^ 2 / 2 / t ^ 2 =
      iteratedDeriv 2 (cgf f μ) u / 2 by field_simp [ht.1.ne']]
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private theorem cgf_linear_limit {f : Ω → ℝ}
    (hExp : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * f x)) μ) :
    Tendsto (fun t : ℝ ↦ cgf f μ t / t) (𝓝[>] 0) (𝓝 (∫ x, f x ∂μ)) := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet f μ) := by
    rw [integrableExpSet_eq_univ_of_all hExp, interior_univ]; trivial
  have hd := (analyticAt_cgf h0).differentiableAt.hasDerivAt
  rw [deriv_cgf_zero h0] at hd
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, div_one, cgf_zero, zero_add, sub_zero,
    smul_eq_mul, div_eq_inv_mul, inv_one, one_mul] using hd.tendsto_slope_zero_right

end Cumulants

section Gibbs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual Lebesgue Boltzmann measure. A normalized potential means precisely
that this measure has mass one. -/
def expPotentialMeasure (V : E → ℝ) : Measure E :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))

private theorem expPotential_integrable_iff {V : E → ℝ} (hV : Continuous V) (F : E → ℝ) :
    Integrable F (expPotentialMeasure V) ↔
      Integrable (fun x ↦ Real.exp (-V x) * F x) := by
  unfold expPotentialMeasure
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

private theorem expPotential_integral {V : E → ℝ} (hV : Continuous V) (F : E → ℝ) :
    ∫ x, F x ∂expPotentialMeasure V = ∫ x, Real.exp (-V x) * F x := by
  unfold expPotentialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

private theorem cgf_interpolation {V f : E → ℝ} (hVc : Continuous V) {ρ : ℝ}
    (hV : StrongConvexOn univ ρ V) (hf : Differentiable ℝ f)
    {K : ℝ≥0} (hK : LipschitzWith K (fderiv ℝ f))
    [IsProbabilityMeasure (expPotentialMeasure V)]
    {t : ℝ} (ht : 0 < t) (hρt : 0 < ρ - 2 * t * K)
    (hExp : ∀ u : ℝ, Integrable (fun x ↦ Real.exp (u * f x)) (expPotentialMeasure V))
    (hExpG : ∀ u : ℝ, Integrable (fun x ↦ Real.exp (u * ‖fderiv ℝ f x‖ ^ 2)) (expPotentialMeasure V)) :
    cgf f (expPotentialMeasure V) t + cgf (-f) (expPotentialMeasure V) t ≤
      2 * cgf (fun x ↦ ‖fderiv ℝ f x‖ ^ 2) (expPotentialMeasure V)
        (t ^ 2 / (2 * (ρ - 2 * t * K))) := by
  let a := t ^ 2 / (2 * (ρ - 2 * t * K))
  let G (x : E) := ‖fderiv ℝ f x‖ ^ 2
  let A (x : E) := Real.exp (-V x) * Real.exp (t * f x)
  let B (x : E) := Real.exp (-V x) * Real.exp ((-t) * f x)
  let C (x : E) := Real.exp (-V x) * Real.exp (a * G x)
  have hfc := hf.continuous
  have hAc : Continuous A := by dsimp [A]; fun_prop
  have hBc : Continuous B := by dsimp [B]; fun_prop
  have hCc : Continuous C :=
    (Real.continuous_exp.comp hVc.neg).mul
      (Real.continuous_exp.comp ((hK.continuous.norm.pow 2).const_mul a))
  have hAi : Integrable A := (expPotential_integrable_iff hVc _).mp (hExp t)
  have hBi : Integrable B := (expPotential_integrable_iff hVc _).mp (hExp (-t))
  have hCi : Integrable C := (expPotential_integrable_iff hVc _).mp (hExpG a)
  have hPL := prekopaLeindler hAc hBc hCc hAi hBi hCi
    (fun x ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (fun x ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (fun x ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (s := (1 / 2 : ℝ)) (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro x y
      simp only [A, B, C, ← Real.exp_add, ← Real.exp_mul]
      apply Real.exp_le_exp.mpr
      have h := interpolation_bound hV hf hK ht hρt x y
      dsimp [a, G]
      linarith)
  have hAeq : (∫ x, A x) = mgf f (expPotentialMeasure V) t :=
    (expPotential_integral hVc _).symm
  have hBeq : (∫ x, B x) = mgf (-f) (expPotentialMeasure V) t := by
    rw [mgf_neg]
    exact (expPotential_integral hVc _).symm
  have hCeq : (∫ x, C x) = mgf G (expPotentialMeasure V) a :=
    (expPotential_integral hVc _).symm
  rw [hAeq, hBeq, hCeq] at hPL
  have hpA := mgf_pos (hExp t)
  have hpB : 0 < mgf (-f) (expPotentialMeasure V) t := by rw [mgf_neg]; exact mgf_pos (hExp (-t))
  have hpC := mgf_pos (hExpG a)
  have hlog := (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hpA _) (Real.rpow_pos_of_pos hpB _))
    hpC).mpr hPL
  rw [Real.log_mul (Real.rpow_pos_of_pos hpA _).ne' (Real.rpow_pos_of_pos hpB _).ne',
    Real.log_rpow hpA, Real.log_rpow hpB] at hlog
  change Real.log (mgf f _ t) + Real.log (mgf (-f) _ t) ≤ 2 * Real.log (mgf G _ a)
  linarith

private theorem strongLogConcave_variance_centered {V f : E → ℝ} (hVc : Continuous V) {ρ : ℝ}
    (hρ : 0 < ρ) (hV : StrongConvexOn univ ρ V) (hf : Differentiable ℝ f)
    {K M : ℝ≥0} (hK : LipschitzWith K (fderiv ℝ f)) (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    [IsProbabilityMeasure (expPotentialMeasure V)]
    (hm : ∫ x, f x ∂expPotentialMeasure V = 0)
    (hExp : ∀ u : ℝ, Integrable (fun x ↦ Real.exp (u * f x)) (expPotentialMeasure V)) :
    Var[f; expPotentialMeasure V] ≤ (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂expPotentialMeasure V) / ρ := by
  let μ := expPotentialMeasure V
  let G (x : E) := ‖fderiv ℝ f x‖ ^ 2
  let d (t : ℝ) := ρ - 2 * t * (K : ℝ)
  let a (t : ℝ) := t ^ 2 / (2 * d t)
  have hExpNeg (u : ℝ) : Integrable (fun x ↦ Real.exp (u * (-f) x)) μ := by
    simpa only [Pi.neg_apply, mul_neg, neg_mul] using hExp (-u)
  have hExpG (u : ℝ) : Integrable (fun x ↦ Real.exp (u * G x)) μ := by
    refine (integrable_const (Real.exp (|u| * (M : ℝ) ^ 2))).mono'
      ((Real.continuous_exp.comp ((hK.continuous.norm.pow 2).const_mul u)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ |u| * G x := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM x) 2) (abs_nonneg _)
  have hD : Tendsto d (𝓝[>] 0) (𝓝 ρ) := by
    have hc : Continuous d := by dsimp [d]; fun_prop
    simpa only [d, mul_zero, zero_mul, sub_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hDpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < d t := hD.eventually (eventually_gt_nhds hρ)
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have ha : Tendsto a (𝓝[>] 0) (𝓝 0) := by
    have hN : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hh : Continuous (fun t : ℝ ↦ t ^ 2) := by fun_prop
      simpa using (hh.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hh := hN.div (hD.const_mul 2) (show 2 * ρ ≠ 0 by positivity)
    rw [zero_div] at hh
    exact hh.congr (fun _ ↦ rfl)
  have haPos : Tendsto a (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha (by
    filter_upwards [hDpos, htpos] with t hd ht
    exact div_pos (by positivity) (by positivity))
  have hR := ((cgf_linear_limit hExpG).comp haPos).div hD hρ.ne'
  have hmn : ∫ x, (-f) x ∂μ = 0 := by
    simp only [Pi.neg_apply, integral_neg, hm, neg_zero, μ]
  have hLf := cgf_quadratic_limit hf.continuous.aemeasurable hm hExp
  have hLn := cgf_quadratic_limit hf.continuous.neg.aemeasurable hmn hExpNeg
  have hL := hLf.add hLn
  rw [variance_neg, show Var[f; μ] / 2 + Var[f; μ] / 2 = Var[f; μ] by ring] at hL
  have hevent : (fun t : ℝ ↦ cgf f μ t / t ^ 2 + cgf (-f) μ t / t ^ 2) ≤ᶠ[𝓝[>] 0]
      (fun t : ℝ ↦ (cgf G μ (a t) / a t) / d t) := by
    filter_upwards [hDpos, htpos] with t hd ht
    have h := cgf_interpolation hVc hV hf hK ht hd hExp hExpG
    have h0 : t ^ 2 ≠ 0 := pow_ne_zero _ ht.ne'
    have h1 : (cgf G μ (a t) / a t) / d t = 2 * cgf G μ (a t) / t ^ 2 := by
      dsimp [a]
      field_simp [h0, hd.ne']
    rw [h1, ← add_div]
    exact div_le_div_of_nonneg_right h (sq_nonneg _)
  exact le_of_tendsto_of_tendsto hL hR hevent

/-- Sharp Poincaré inequality for a strongly log-concave probability density.
The potential has a constant positive curvature lower bound in Mathlib's
`StrongConvexOn` sense. The test is differentiable with bounded Lipschitz
derivative, and has finite exponential moments. This applies to nonlinear smooth score functions only when their derivative
bounds and exponential moments have been established (and to their centered
or linear-subtracted versions under the same hypotheses).
The right-hand side uses the actual squared norm of the Fréchet derivative. -/
theorem strongLogConcave_variance {V f : E → ℝ} (hVc : Continuous V) {ρ : ℝ}
    (hρ : 0 < ρ) (hV : StrongConvexOn univ ρ V) (hf : Differentiable ℝ f)
    {K M : ℝ≥0} (hK : LipschitzWith K (fderiv ℝ f)) (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    [IsProbabilityMeasure (expPotentialMeasure V)]
    (hExp : ∀ u : ℝ, Integrable (fun x ↦ Real.exp (u * f x)) (expPotentialMeasure V)) :
    Var[f; expPotentialMeasure V] ≤ (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂expPotentialMeasure V) / ρ := by
  let μ := expPotentialMeasure V
  let m := ∫ x, f x ∂μ
  let F (x : E) := f x - m
  have hDf : fderiv ℝ F = fderiv ℝ f :=
    funext fun x ↦ ((hf x).hasFDerivAt.sub_const m).fderiv
  have hFc : Differentiable ℝ F := hf.sub_const _
  have hFi : Integrable f μ := integrable_of_mem_interior_integrableExpSet (by
    rw [integrableExpSet_eq_univ_of_all hExp, interior_univ]; trivial)
  have hFm : ∫ x, F x ∂μ = 0 := by
    rw [show F = fun x ↦ f x - m from rfl, integral_sub hFi (integrable_const m)]
    simp [m]
  have hFE (u : ℝ) : Integrable (fun x ↦ Real.exp (u * F x)) μ := by
    have he (x : E) : Real.exp (u * F x) = Real.exp (-(u * m)) * Real.exp (u * f x) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [F]
      ring
    simpa only [he] using (hExp u).const_mul (Real.exp (-(u * m)))
  have h := strongLogConcave_variance_centered hVc hρ hV hFc
    (by rw [hDf]; exact hK) (by rw [hDf]; exact hM) hFm hFE
  rw [hDf, show Var[F; μ] = Var[f; μ] from variance_sub_const hf.continuous.aestronglyMeasurable m] at h
  exact h

end Gibbs

end TruthMines.Core.Probability.LogConcavity
