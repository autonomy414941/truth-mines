module

public import TruthMines.Core.Probability.LogConcavity.Normalized
public import Mathlib.Probability.Moments.Basic
import all TruthMines.Core.Probability.LogConcavity.Variance
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The uniformly convex log-Sobolev inequality

The non-symmetric Prékopa–Leindler argument of Bobkov and Ledoux,
*Geom. Funct. Anal.* 10 (2000), Proposition 3.1 and (3.1)–(3.3).
The logarithmic Sobolev bound is derived using the actual exponential
tilt, cumulant generating function and Fréchet derivative. No diffusion
generator or semigroup existence assumption enters this proof.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ProbabilityTheory Topology

noncomputable section

namespace TruthMines.Core.Probability.LogConcavity

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem lsi_interpolation {V f : E → ℝ} {ρ : ℝ}
    (hV : StrongConvexOn univ ρ V) (hf : Differentiable ℝ f)
    {K : ℝ≥0} (hK : LipschitzWith K (fderiv ℝ f))
    {η : ℝ} (hη : 0 < η) (hρ : 0 < ρ - 2 * η * K)
    (x y : E) :
    (1 + η)⁻¹ * (-(V x) + (1 + η) * f x) + (η / (1 + η)) * (-(V y)) ≤
      -(V ((1 + η)⁻¹ • x + (η / (1 + η)) • y)) +
      f ((1 + η)⁻¹ • x + (η / (1 + η)) • y) +
      η / (2 * (ρ - 2 * η * K)) *
        ‖fderiv ℝ f ((1 + η)⁻¹ • x + (η / (1 + η)) • y)‖ ^ 2 := by
  let a : ℝ := (1 + η)⁻¹
  let b : ℝ := η / (1 + η)
  have hden : 0 < 1 + η := by linarith
  have ha : 0 < a := inv_pos.mpr hden
  have hb : 0 < b := div_pos hη hden
  have hab : a + b = 1 := by dsimp [a, b]; field_simp
  have hba : b = η * a := rfl
  let z : E := a • x + b • y
  let r : ℝ := ‖z - y‖
  let D := fderiv ℝ f z
  have hx : x - z = b • (x - y) := by
    dsimp [z]
    rw [show a = 1 - b by linarith]
    module
  have hy : z - y = a • (x - y) := by
    dsimp [z]
    rw [show b = 1 - a by linarith]
    module
  have hxy : x - z = η • (z - y) := by rw [hx, hy, smul_smul, ← hba]
  have hr : r = a * ‖x - y‖ := by
    change ‖z - y‖ = _
    rw [hy, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  have hxnorm : ‖x - z‖ = η * r := by rw [hxy, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
  have hfx := (abs_le.mp (quadratic_remainder hf hK z x)).2
  rw [hxnorm] at hfx
  have hD : D (x - z) ≤ ‖D‖ * (η * r) := by
    rw [← hxnorm]
    exact (le_abs_self _).trans (D.le_opNorm (x - z))
  change f x - f z - D (x - z) ≤ (K : ℝ) * (η * r) ^ 2 at hfx
  have hf' : f x - f z ≤ η * ‖D‖ * r + (K : ℝ) * (η * r) ^ 2 := by
    linarith only [hfx, hD]
  obtain ⟨_, hV'⟩ := hV
  have hv := hV' (mem_univ x) (mem_univ y) ha.le hb.le hab
  simp only [smul_eq_mul] at hv
  have hv' : V z ≤ a * V x + b * V y - ρ / 2 * η * r ^ 2 := by
    have he : a * b * (ρ / 2 * ‖x - y‖ ^ 2) = ρ / 2 * η * r ^ 2 := by
      rw [hba, hr]
      ring
    rw [he] at hv
    exact hv
  let c := ρ - 2 * η * (K : ℝ)
  have hc : 0 < c := hρ
  have hcomplete : η * ‖D‖ * r - η * c / 2 * r ^ 2 ≤ η / (2 * c) * ‖D‖ ^ 2 := by
    rw [show η / (2 * c) * ‖D‖ ^ 2 = (η * ‖D‖ ^ 2) / (2 * c) by ring_nf]
    apply (le_div_iff₀ (show 0 < 2 * c by positivity)).mpr
    nlinarith only [mul_nonneg hη.le (sq_nonneg (c * r - ‖D‖))]
  change a * (-V x + (1 + η) * f x) + b * (-V y) ≤
    -V z + f z + η / (2 * c) * ‖D‖ ^ 2
  have hcancel : a * (1 + η) = 1 := inv_mul_cancel₀ hden.ne'
  have he : a * (-V x + (1 + η) * f x) = -a * V x + f x := by
    rw [mul_add, ← mul_assoc, hcancel, one_mul]; ring
  rw [he]
  dsimp [c] at hcomplete ⊢
  linarith only [hf', hv', hcomplete]

end Calculus

section Gibbs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem tilted_exp_bounded {μ : Measure E} [IsProbabilityMeasure μ]
    {G : E → ℝ} (hG : Continuous G) {L : ℝ} (hL : ∀ x, 0 ≤ G x ∧ G x ≤ L)
    (u : ℝ) : Integrable (fun x ↦ Real.exp (u * G x)) μ := by
  refine (integrable_const (Real.exp (|u| * L))).mono'
    (Real.continuous_exp.comp (hG.const_mul u)).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_right (le_abs_self _) (hL x).1).trans
      (mul_le_mul_of_nonneg_left (hL x).2 (abs_nonneg _)))

private theorem lsi_cgf_interp {V f : E → ℝ} (hVc : Continuous V) {ρ : ℝ}
    (hV : StrongConvexOn univ ρ V) (hf : Differentiable ℝ f)
    {K M : ℝ≥0} (hK : LipschitzWith K (fderiv ℝ f)) (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    [IsProbabilityMeasure (expPotentialMeasure V)]
    (hExp : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * f x)) (expPotentialMeasure V))
    {η : ℝ} (hη : 0 < η) (hρη : 0 < ρ - 2 * η * K) :
    cgf f (expPotentialMeasure V) (1 + η) / (1 + η) ≤
      cgf f (expPotentialMeasure V) 1 +
        cgf (fun x ↦ ‖fderiv ℝ f x‖ ^ 2) ((expPotentialMeasure V).tilted f)
          (η / (2 * (ρ - 2 * η * K))) := by
  let μ := expPotentialMeasure V
  let G (x : E) := ‖fderiv ℝ f x‖ ^ 2
  let q := η / (2 * (ρ - 2 * η * (K : ℝ)))
  let a := (1 + η)⁻¹
  let b := η / (1 + η)
  have hden : 0 < 1 + η := by linarith
  have ha : 0 < a := inv_pos.mpr hden
  have hb : 0 < b := div_pos hη hden
  have hab : a + b = 1 := by dsimp [a, b]; field_simp
  have hq : 0 < q := div_pos hη (by positivity)
  let A (x : E) := Real.exp (-V x) * Real.exp ((1 + η) * f x)
  let B (x : E) := Real.exp (-V x)
  let C (x : E) := Real.exp (-V x) * Real.exp (f x + q * G x)
  have hfc := hf.continuous
  have hGc : Continuous G := hK.continuous.norm.pow 2
  have hAc : Continuous A := by dsimp [A]; fun_prop
  have hBc : Continuous B := Real.continuous_exp.comp hVc.neg
  have hCc : Continuous C := by dsimp only [C]; fun_prop
  have hAi : Integrable A := (expPotential_integrable_iff hVc _).mp (hExp (1 + η))
  have hBi : Integrable B := by
    have hi := (expPotential_integrable_iff hVc (fun _ ↦ (1 : ℝ))).mp (integrable_const 1)
    simpa only [B, mul_one] using hi
  have hGbd (x : E) : 0 ≤ G x ∧ G x ≤ (M : ℝ) ^ 2 :=
    ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (hM _) 2⟩
  have hCμ : Integrable (fun x ↦ Real.exp (f x + q * G x)) μ := by
    refine ((hExp 1).const_mul (Real.exp (q * (M : ℝ) ^ 2))).mono'
      (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left (hGbd x).2 hq.le]
  have hCi : Integrable C := (expPotential_integrable_iff hVc _).mp hCμ
  have hPL := prekopaLeindler hAc hBc hCc hAi hBi hCi
    (fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (fun _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) ha hb hab (by
      intro x y
      simp only [A, B, C, ← Real.exp_add, ← Real.exp_mul]
      apply Real.exp_le_exp.mpr
      have h := lsi_interpolation hV hf hK hη hρη x y
      dsimp [a, b, q, G]
      linarith)
  have hAeq : (∫ x, A x) = mgf f μ (1 + η) :=
    (expPotential_integral hVc _).symm
  have hBeq : (∫ x, B x) = 1 := by
    calc
      _ = ∫ x, Real.exp (-V x) * 1 := by congr 1; funext x; simp [B]
      _ = ∫ x, (1 : ℝ) ∂μ := (expPotential_integral hVc _).symm
      _ = 1 := by simp [μ]
  have : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted (by simpa using hExp 1)
  have hmgf : 0 < mgf f μ 1 := mgf_pos (hExp 1)
  have hCg : (∫ x, C x) = mgf f μ 1 * mgf G (μ.tilted f) q := by
    rw [show mgf G (μ.tilted f) q = ∫ x, Real.exp (q * G x) ∂μ.tilted f from rfl,
      integral_exp_tilted f (fun x ↦ q * G x)]
    have he : (∫ x, Real.exp (f x) ∂μ) = mgf f μ 1 := by simp [mgf]
    rw [he, ← mul_div_assoc, mul_div_cancel_left₀ _ hmgf.ne']
    exact (expPotential_integral hVc _).symm
  rw [hAeq, hBeq, hCg, Real.one_rpow, mul_one] at hPL
  have hpA := mgf_pos (hExp (1 + η))
  have hpC := mgf_pos (tilted_exp_bounded hGc hGbd q (μ := μ.tilted f))
  have hlo := (Real.log_le_log_iff (Real.rpow_pos_of_pos hpA _) (mul_pos hmgf hpC)).mpr hPL
  rw [Real.log_rpow hpA, Real.log_mul hmgf.ne' hpC.ne'] at hlo
  change cgf f μ (1 + η) / (1 + η) ≤ cgf f μ 1 + cgf G (μ.tilted f) q
  simpa only [a, cgf, div_eq_inv_mul] using hlo

/-- The logarithmic Sobolev bound in logarithmic moment-generating function
form, for a normalized strongly convex potential. The tilted expectation
on the right is the actual Mathlib exponential tilt. -/
theorem logSobolev_cgf {V f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hVc : Continuous V) (hV : StrongConvexOn univ ρ V)
    (hf : Differentiable ℝ f) {K M : ℝ≥0}
    (hK : LipschitzWith K (fderiv ℝ f)) (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    [IsProbabilityMeasure (expPotentialMeasure V)]
    (hExp : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * f x)) (expPotentialMeasure V)) :
    deriv (cgf f (expPotentialMeasure V)) 1 - cgf f (expPotentialMeasure V) 1 ≤
      (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂((expPotentialMeasure V).tilted f)) / (2 * ρ) := by
  let μ := expPotentialMeasure V
  let G (x : E) := ‖fderiv ℝ f x‖ ^ 2
  let q (η : ℝ) := η / (2 * (ρ - 2 * η * (K : ℝ)))
  let F (η : ℝ) := cgf f μ (1 + η) / (1 + η)
  let R (η : ℝ) := cgf f μ 1 + cgf G (μ.tilted f) (q η)
  have hprob : IsProbabilityMeasure (μ.tilted f) :=
    isProbabilityMeasure_tilted (by simpa using hExp 1)
  have hGbd (x : E) : 0 ≤ G x ∧ G x ≤ (M : ℝ) ^ 2 :=
    ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (hM _) 2⟩
  have hGc : Continuous G := hK.continuous.norm.pow 2
  have hExpG : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * G x)) (μ.tilted f) :=
    tilted_exp_bounded hGc hGbd
  have h₁ : (1 : ℝ) ∈ interior (integrableExpSet f μ) := by
    rw [integrableExpSet_eq_univ_of_all hExp, interior_univ]; trivial
  have h₀ : (0 : ℝ) ∈ interior (integrableExpSet G (μ.tilted f)) := by
    rw [integrableExpSet_eq_univ_of_all hExpG, interior_univ]; trivial
  have hdF : HasDerivAt F (deriv (cgf f μ) 1 - cgf f μ 1) 0 := by
    have hi : HasDerivAt (fun η : ℝ ↦ 1 + η) 1 0 := by
      simpa only [id_eq] using (hasDerivAt_id (0 : ℝ)).const_add 1
    have h := (analyticAt_cgf h₁).differentiableAt.hasDerivAt
    have hh : HasDerivAt (fun η : ℝ ↦ cgf f μ (1 + η)) (deriv (cgf f μ) 1) 0 := by
      have h' := HasDerivAt.comp_of_eq (x := (0 : ℝ)) h hi (by norm_num : (1 : ℝ) = 1 + 0)
      simp only [mul_one] at h'
      exact h'.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hh' := hh.div hi (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simp only [add_zero, one_pow, mul_one, div_one] at hh'
    exact hh'.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hdq : HasDerivAt q (1 / (2 * ρ)) 0 := by
    have hd : HasDerivAt (fun η : ℝ ↦ 2 * (ρ - 2 * η * (K : ℝ))) (-4 * (K : ℝ)) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (K : ℝ)).const_sub ρ
      have h' := h.const_mul 2
      convert h' using 1
      · funext η; rfl
      · ring
    have h := (hasDerivAt_id (0 : ℝ)).div hd (by simpa using (show 2 * ρ ≠ 0 by positivity))
    convert h using 1
    · funext η; rfl
    · simp only [id_eq, mul_zero, zero_mul, sub_zero, one_mul]
      field_simp [hρ.ne']
  have hdR : HasDerivAt R ((∫ x, G x ∂μ.tilted f) / (2 * ρ)) 0 := by
    have hd := (analyticAt_cgf h₀).differentiableAt.hasDerivAt
    rw [deriv_cgf_zero h₀, measureReal_def, measure_univ, ENNReal.toReal_one, div_one] at hd
    have hh : q 0 = 0 := by simp [q]
    have h := HasDerivAt.comp_of_eq (x := (0 : ℝ)) hd hdq hh.symm
    simpa only [R, Function.comp_apply, mul_one_div] using h.const_add (cgf f μ 1)
  have hFR : F 0 = R 0 := by simp [F, R, q, cgf_zero]
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  have hρt : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < ρ - 2 * η * K := by
    have hc : Continuous (fun η : ℝ ↦ ρ - 2 * η * K) := by fun_prop
    have ht : Tendsto (fun η : ℝ ↦ ρ - 2 * η * K) (𝓝[>] 0) (𝓝 ρ) := by
      simpa only [mul_zero, zero_mul, sub_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact ht.eventually (eventually_gt_nhds hρ)
  have hi : (fun η : ℝ ↦ η⁻¹ • (F (0 + η) - F 0)) ≤ᶠ[𝓝[>] 0]
      (fun η : ℝ ↦ η⁻¹ • (R (0 + η) - R 0)) := by
    filter_upwards [hpos, hρt] with η hη hd
    have h := lsi_cgf_interp hVc hV hf hK hM hExp hη hd
    change F η ≤ R η at h
    simp only [zero_add, smul_eq_mul]
    change η⁻¹ * (F η - F 0) ≤ η⁻¹ * (R η - R 0)
    rw [hFR]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right h _) (inv_nonneg.mpr hη.le)
  exact le_of_tendsto_of_tendsto hdF.tendsto_slope_zero_right hdR.tendsto_slope_zero_right hi

/-- Real-valued functional entropy on the domain of nonnegative functions
`F` with both `F` and `F * log F` integrable under a probability measure.
Uses the convention `log 0 = 0`. This is not extended-valued entropy:
outside that domain Bochner integrals need not have an entropy meaning. -/
def functionalEntropy (μ : Measure E) (F : E → ℝ) : ℝ :=
  (∫ x, F x * Real.log (F x) ∂μ) -
    (∫ x, F x ∂μ) * Real.log (∫ x, F x ∂μ)

/-- Exponential form of the uniform-curvature logarithmic Sobolev
inequality with coefficient `1/(2ρ)`, for a normalized strongly convex
potential. No entropy inequality is assumed. -/
theorem logSobolev_exp {V f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hVc : Continuous V) (hV : StrongConvexOn univ ρ V)
    (hf : Differentiable ℝ f) {K M : ℝ≥0}
    (hK : LipschitzWith K (fderiv ℝ f)) (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    [IsProbabilityMeasure (expPotentialMeasure V)]
    (hExp : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * f x)) (expPotentialMeasure V)) :
    functionalEntropy (expPotentialMeasure V) (fun x ↦ Real.exp (f x)) ≤
      (∫ x, Real.exp (f x) * ‖fderiv ℝ f x‖ ^ 2 ∂expPotentialMeasure V) / (2 * ρ) := by
  let μ := expPotentialMeasure V
  let Z := ∫ x, Real.exp (f x) ∂μ
  let Y := ∫ x, f x * Real.exp (f x) ∂μ
  let G (x : E) := ‖fderiv ℝ f x‖ ^ 2
  let U := ∫ x, Real.exp (f x) * G x ∂μ
  have hi : (1 : ℝ) ∈ interior (integrableExpSet f μ) := by
    rw [integrableExpSet_eq_univ_of_all hExp, interior_univ]; trivial
  have hZ : 0 < Z := integral_exp_pos (by simpa using hExp 1)
  have h := logSobolev_cgf hρ hVc hV hf hK hM hExp
  rw [deriv_cgf hi, cgf] at h
  simp only [mgf, one_mul] at h
  have hG : (∫ x, G x ∂μ.tilted f) = U / Z := by
    rw [integral_tilted]
    simp only [smul_eq_mul]
    have he (x : E) : (Real.exp (f x) / Z) * G x = (Real.exp (f x) * G x) / Z := by ring
    change (∫ x, (Real.exp (f x) / Z) * G x ∂μ) = _
    simp_rw [he, integral_div]
    rfl
  change Y / Z - Real.log Z ≤ (∫ x, G x ∂μ.tilted f) / (2 * ρ) at h
  rw [hG] at h
  have h' : (Y - Z * Real.log Z) / Z ≤ (U / (2 * ρ)) / Z := by
    convert h using 1 <;> field_simp [hZ.ne', hρ.ne']
  have h'' := (div_le_div_iff_of_pos_right hZ).mp h'
  simpa only [functionalEntropy, Real.log_exp, mul_comm, Y, Z, U, G] using h''

/-- Uniform-curvature logarithmic Sobolev inequality in exponential form,
for the actual normalized Mathlib tilt. In the exponential test
`exp f`, the bound is `1/(2ρ)` times the weighted gradient energy.
The test has bounded Lipschitz derivative; no separate moment or
probability-normalization premise is imposed. -/
theorem logSobolev_exp_normalized {V f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hVc : Continuous V) (hV : StrongConvexOn univ ρ V) (hD : DifferentiableAt ℝ V 0)
    (hf : Differentiable ℝ f) {K M : ℝ≥0}
    (hK : LipschitzWith K (fderiv ℝ f)) (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M) :
    functionalEntropy ((volume : Measure E).tilted (fun x ↦ -V x)) (fun x ↦ Real.exp (f x)) ≤
      (∫ x, Real.exp (f x) * ‖fderiv ℝ f x‖ ^ 2 ∂((volume : Measure E).tilted (fun x ↦ -V x))) / (2 * ρ) := by
  let W (x : E) := V x + Real.log (∫ y, Real.exp (-V y))
  have hWc : Continuous W := hVc.add continuous_const
  have hWD : DifferentiableAt ℝ W 0 := hD.add_const _
  have hW : StrongConvexOn univ ρ W := by
    obtain ⟨_, hcv⟩ := hV
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := hcv hx hy ha hb hab
    simp only [W, smul_eq_mul] at h ⊢
    have he : a * Real.log (∫ y, Real.exp (-V y)) + b * Real.log (∫ y, Real.exp (-V y)) =
        Real.log (∫ y, Real.exp (-V y)) := by rw [← add_mul, hab, one_mul]
    linarith only [h, he]
  have hi := strongConvex_integrable_density hρ hVc hV hD
  have he : (volume : Measure E).tilted (fun x ↦ -V x) = expPotentialMeasure W :=
    tilted_eq_expPotentialMeasure_shift hi
  have : IsProbabilityMeasure (expPotentialMeasure W) := by rw [← he]; exact isProbabilityMeasure_tilted hi
  rw [he]
  exact logSobolev_exp hρ hWc hW hf hK hM (strongConvex_integrable_exp_tilt hρ hWc hW hWD hf hM)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem compact_continuous_bound {F : Type*} [NormedAddCommGroup F] {g : E → F}
    (hg : Continuous g) (hs : HasCompactSupport g) :
    ∃ M : ℝ≥0, ∀ x, ‖g x‖ ≤ (M : ℝ) := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hg
  exact ⟨M.toNNReal, fun x ↦ (hM x).trans (Real.le_coe_toNNReal M)⟩

private theorem compact_C1_derivative_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → Y} (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) :
    ∃ M : ℝ≥0, ∀ x, ‖fderiv ℝ g x‖ ≤ (M : ℝ) :=
  compact_continuous_bound (contDiff_one_iff_fderiv.mp hg).2 (HasCompactSupport.fderiv ℝ hs)

private theorem compact_test_first_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → ℝ} (hg : ContDiff ℝ 2 g) (hs : HasCompactSupport g) :
    ∃ M : ℝ≥0, ∀ x, ‖fderiv ℝ g x‖ ≤ (M : ℝ) :=
  compact_C1_derivative_bound (hg.of_le (by norm_num)) hs

private theorem compact_test_second_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → ℝ} (hg : ContDiff ℝ 2 g) (hs : HasCompactSupport g) :
    ∃ K : ℝ≥0, ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ (K : ℝ) := by
  have hc : ContDiff ℝ (1 + 1) g := hg
  exact compact_C1_derivative_bound (contDiff_succ_iff_fderiv.mp hc).2.2 (HasCompactSupport.fderiv ℝ hs)

private theorem lipschitz_of_norm_fderiv_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {K : ℝ≥0} (hf : Differentiable ℝ f) (hK : ∀ x, ‖fderiv ℝ f x‖ ≤ (K : ℝ)) :
    LipschitzWith K f := by
  apply lipschitzWith_of_nnnorm_fderiv_le hf
  intro x
  exact NNReal.coe_le_coe.mp (hK x)

private theorem compact_test_derivative_lipschitz {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → ℝ} (hg : ContDiff ℝ 2 g) (hs : HasCompactSupport g) :
    ∃ K : ℝ≥0, LipschitzWith K (fderiv ℝ g) := by
  have hc : ContDiff ℝ (1 + 1) g := hg
  have h1 : ContDiff ℝ 1 (fderiv ℝ g) := (contDiff_succ_iff_fderiv.mp hc).2.2
  have hd : Differentiable ℝ (fderiv ℝ g) := h1.differentiable (by norm_num)
  obtain ⟨K, hK⟩ := compact_test_second_bound hg hs
  exact ⟨K, lipschitz_of_norm_fderiv_bound hd hK⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem continuousAt_entropy_square_add {g : E → ℝ} (hg : Continuous g)
    (hs : HasCompactSupport g) (μ : Measure E) [IsProbabilityMeasure μ] :
    ContinuousAt (fun ε : ℝ ↦ functionalEntropy μ (fun x ↦ g x ^ 2 + ε)) 0 := by
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hg
  have hsq (x : E) : g x ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (g x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB x) _
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := B ^ 2 + 1)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  have h1 : ContinuousAt (fun ε : ℝ ↦ ∫ x, (g x ^ 2 + ε) * Real.log (g x ^ 2 + ε) ∂μ) 0 := by
    apply continuousAt_of_dominated (bound := fun _ : E ↦ C)
    · exact Eventually.of_forall fun ε ↦ (Real.continuous_mul_log.comp (hg.pow 2 |>.add continuous_const)).aestronglyMeasurable
    · filter_upwards [show Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) from mem_of_superset (Ioo_mem_nhds (by norm_num) (by norm_num)) Ioo_subset_Icc_self] with ε hε
      exact Eventually.of_forall fun x ↦ hC _ ⟨by linarith [sq_nonneg (g x), hε.1], by linarith [hsq x, hε.2]⟩
    · exact integrable_const _
    · exact Eventually.of_forall fun x ↦ (Real.continuous_mul_log.comp (continuous_const.add continuous_id)).continuousAt
  have hi : Integrable (fun x ↦ g x ^ 2) μ := by
    refine (integrable_const (B ^ 2)).mono' (hg.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hsq x
  have he (ε : ℝ) : (∫ x, g x ^ 2 + ε ∂μ) = (∫ x, g x ^ 2 ∂μ) + ε := by
    rw [integral_add hi (integrable_const ε)]
    simp
  have h2 : ContinuousAt (fun ε : ℝ ↦ ∫ x, g x ^ 2 + ε ∂μ) 0 := by
    simp_rw [he]
    fun_prop
  exact h1.sub (Real.continuous_mul_log.continuousAt.comp h2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem log_square_gradient_bound {g : E → ℝ} (hg : Differentiable ℝ g)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    (g x ^ 2 + ε) * ‖fderiv ℝ (fun y ↦ Real.log (g y ^ 2 + ε)) x‖ ^ 2 ≤
      4 * ‖fderiv ℝ g x‖ ^ 2 := by
  let a := g x
  let d := fderiv ℝ g x
  let u := a ^ 2 + ε
  have hu : 0 < u := by dsimp [u]; positivity
  have hd := (hg x).hasFDerivAt
  have hf := (((hd.mul hd).add_const ε).log (show g x * g x + ε ≠ 0 by rw [← sq]; exact hu.ne')).fderiv
  simp only [← sq] at hf
  have he : a • d + a • d = (2 * a) • d := by rw [← add_smul, two_mul]
  change fderiv ℝ (fun y ↦ Real.log (g y ^ 2 + ε)) x = u⁻¹ • (a • d + a • d) at hf
  rw [hf, he]
  change u * ‖u⁻¹ • (2 * a) • d‖ ^ 2 ≤ 4 * ‖d‖ ^ 2
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
    abs_of_pos hu, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hfrac : a ^ 2 / u ≤ 1 := (div_le_one hu).mpr (by dsimp [u]; linarith)
  calc
    _ = 4 * (a ^ 2 / u) * ‖d‖ ^ 2 := by
      rw [← sq_abs a]
      field_simp [hu.ne']
      ring
    _ ≤ _ := by gcongr; linarith only [hfrac]

/-- Bakry–Émery's logarithmic Sobolev bound on squared compactly supported
`C²` tests. The Gibbs probability is the actual normalized volume tilt.
The constant is `2/ρ` for potential curvature bounded below by `ρ>0`.
Zeros of the test are allowed, by logarithmic regularization. -/
theorem logSobolev_normalized {V g : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hVc : Continuous V) (hV : StrongConvexOn univ ρ V) (hD : DifferentiableAt ℝ V 0)
    (hg : ContDiff ℝ 2 g) (hs : HasCompactSupport g) :
    functionalEntropy ((volume : Measure E).tilted (fun x ↦ -V x)) (fun x ↦ g x ^ 2) ≤
      2 / ρ * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂((volume : Measure E).tilted (fun x ↦ -V x)) := by
  let μ := (volume : Measure E).tilted (fun x ↦ -V x)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_tilted (strongConvex_integrable_density hρ hVc hV hD)
  change functionalEntropy μ (fun x ↦ g x ^ 2) ≤ 2 / ρ * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ
  obtain ⟨K, hK⟩ := compact_test_derivative_lipschitz hg hs
  obtain ⟨M, hM⟩ := compact_test_first_bound hg hs
  have hi : Integrable (fun x ↦ ‖fderiv ℝ g x‖ ^ 2) μ := by
    refine (integrable_const ((M : ℝ) ^ 2)).mono' (hK.continuous.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM _) _
  have hreg (ε : ℝ) (hε : 0 < ε) :
      functionalEntropy μ (fun x ↦ g x ^ 2 + ε) ≤
        2 / ρ * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ := by
    let u (x : E) := Real.log (g x ^ 2 + ε)
    let w (x : E) := u x - Real.log ε
    have hpos (x : E) : 0 < g x ^ 2 + ε := by positivity
    have huc : ContDiff ℝ 2 u := (hg.pow 2 |>.add contDiff_const).log (fun x ↦ (hpos x).ne')
    have hwc : ContDiff ℝ 2 w := huc.sub contDiff_const
    have hws : HasCompactSupport w := by
      rw [hasCompactSupport_iff_eventuallyEq] at hs ⊢
      exact hs.mono fun x hx ↦ by simp [w, u, hx]
    have hdu : fderiv ℝ u = fderiv ℝ w := by
      funext x
      exact (((huc.differentiable (by norm_num) x).hasFDerivAt).sub_const _).fderiv.symm
    obtain ⟨Ku, hKu⟩ := compact_test_derivative_lipschitz hwc hws
    obtain ⟨Mu, hMu⟩ := compact_test_first_bound hwc hws
    rw [← hdu] at hKu hMu
    have hLS := logSobolev_exp_normalized hρ hVc hV hD (huc.differentiable (by norm_num)) hKu hMu
    change functionalEntropy μ (fun x ↦ Real.exp (u x)) ≤
      (∫ x, Real.exp (u x) * ‖fderiv ℝ u x‖ ^ 2 ∂μ) / (2 * ρ) at hLS
    have hexp (x : E) : Real.exp (u x) = g x ^ 2 + ε := Real.exp_log (hpos x)
    simp_rw [hexp] at hLS
    refine hLS.trans ?_
    have hpoint (x : E) :
        (g x ^ 2 + ε) * ‖fderiv ℝ u x‖ ^ 2 ≤ 4 * ‖fderiv ℝ g x‖ ^ 2 :=
      log_square_gradient_bound (hg.differentiable (by norm_num)) hε x
    have hfi : Integrable (fun x ↦ (g x ^ 2 + ε) * ‖fderiv ℝ u x‖ ^ 2) μ := by
      refine (hi.const_mul 4).mono' (((hg.continuous.pow 2).add continuous_const).mul (hKu.continuous.norm.pow 2)).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hpos x).le (sq_nonneg _))]
      exact hpoint x
    have h := integral_mono hfi (hi.const_mul 4) hpoint
    rw [integral_const_mul] at h
    calc
      _ ≤ (4 * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ) / (2 * ρ) :=
        div_le_div_of_nonneg_right h (by positivity)
      _ = _ := by ring
  have ht := (continuousAt_entropy_square_add hg.continuous hs μ).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h := le_of_tendsto ht (show ∀ᶠ ε : ℝ in 𝓝[>] 0,
      functionalEntropy μ (fun x ↦ g x ^ 2 + ε) ≤ 2 / ρ * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ from
    (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).mono fun ε hε ↦ hreg ε hε)
  simpa only [add_zero] using h

end Gibbs

end TruthMines.Core.Probability.LogConcavity
