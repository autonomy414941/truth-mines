module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A Gaussian Cauchy filter for finite spectral expansions
-/

@[expose] public section

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.ImaginaryTime.GaussianFilter

open Set MeasureTheory
open scoped ComplexConjugate

private theorem gaussian_cauchy_laplace {α b : ℝ} (hα : 0 < α) (hb : 0 < b) (ω : ℝ) :
    (∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
      Complex.exp ((-α * t ^ 2 : ℝ) : ℂ) * ((b : ℂ) - Complex.I * (t : ℂ))⁻¹) =
    (Real.sqrt (Real.pi / α) : ℂ) *
      ∫ u : ℝ in Ioi 0, Complex.exp ((-b * u - (u - ω) ^ 2 / (4 * α) : ℝ) : ℂ) := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let C : ℝ → ℂ := fun t =>
    Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * Complex.exp ((-α * t ^ 2 : ℝ) : ℂ)
  let F : ℝ → ℝ → ℂ := fun t u =>
    Complex.exp (Complex.I * ((u : ℂ) - (ω : ℂ)) * (t : ℂ)) *
      Complex.exp ((-α * t ^ 2 : ℝ) : ℂ) * Complex.exp ((-b * u : ℝ) : ℂ)
  have hbr : (-(b : ℂ)).re < 0 := by simpa using neg_lt_zero.mpr hb
  have hu : Integrable (fun u : ℝ => Real.exp (-b * u)) ν := by
    have hv := (integrableOn_exp_mul_complex_Ioi hbr 0).norm
    simpa [ν, Complex.norm_exp, Complex.mul_re] using hv
  have hprod : Integrable (Function.uncurry F) (volume.prod ν) := by
    have hc : Continuous (Function.uncurry F) := by
      dsimp [F, Function.uncurry]
      fun_prop
    apply ((integrable_exp_neg_mul_sq hα).mul_prod hu).mono' hc.aestronglyMeasurable
    filter_upwards [] with p
    have hpow (x : ℝ) : ((x : ℂ) ^ 2).re = x ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    simp [F, Function.uncurry, Complex.norm_exp, Complex.mul_re, Complex.mul_im, hpow]
  have hIu (t : ℝ) : (∫ u, F t u ∂ν) = C t * ((b : ℂ) - Complex.I * (t : ℂ))⁻¹ := by
    let z : ℂ := -(b : ℂ) + Complex.I * (t : ℂ)
    have hz : z.re < 0 := by simpa [z, Complex.mul_re] using hbr
    have hpoint (u : ℝ) : F t u = C t * Complex.exp (z * (u : ℂ)) := by
      dsimp [F, C, z]
      simp only [← Complex.exp_add]
      congr 1
      push_cast
      ring_nf
    simp_rw [hpoint, MeasureTheory.integral_const_mul]
    have hZ : z = -((b : ℂ) - Complex.I * (t : ℂ)) := by dsimp [z]; ring_nf
    change C t * (∫ u : ℝ in Ioi 0, Complex.exp (z * (u : ℂ))) = _
    rw [integral_exp_mul_complex_Ioi hz 0, hZ]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]
  have hIt (u : ℝ) : (∫ t, F t u) =
      (Real.sqrt (Real.pi / α) : ℂ) *
        Complex.exp ((-b * u - (u - ω) ^ 2 / (4 * α) : ℝ) : ℂ) := by
    have ha : 0 < (α : ℂ).re := by simpa using hα
    have hp (t : ℝ) : F t u =
        (Complex.exp (Complex.I * ((u - ω : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2)) * Complex.exp ((-b * u : ℝ) : ℂ) := by
      dsimp [F]
      push_cast; rfl
    have hc : ((Real.pi : ℂ) / α) ^ (1 / 2 : ℂ) =
        (Real.sqrt (Real.pi / α) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hα.le)]
      push_cast
      norm_num
    have harg : -((u - ω : ℝ) : ℂ) ^ 2 / (4 * (α : ℂ)) =
        ((-(u - ω) ^ 2 / (4 * α) : ℝ) : ℂ) := by
      push_cast; rfl
    simp_rw [hp, MeasureTheory.integral_mul_const]
    rw [fourierIntegral_gaussian ha, hc, harg, mul_assoc, ← Complex.exp_add, ← Complex.ofReal_add]
    congr 2
    ring_nf
  calc
    _ = ∫ t : ℝ, ∫ u : ℝ, F t u ∂ν := by simp_rw [hIu, C]
    _ = ∫ u : ℝ, ∫ t : ℝ, F t u ∂volume ∂ν := integral_integral_swap hprod
    _ = _ := by simp_rw [hIt, ← MeasureTheory.integral_const_mul]; rfl

private theorem integral_Ioi_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (r s : ℝ) :
    (∫ v : ℝ in Ioi r, f (v + s)) = ∫ u : ℝ in Ioi (r + s), f u := by
  have hme : MeasurableEmbedding (fun v : ℝ => v + s) :=
    (Homeomorph.addRight s).isClosedEmbedding.measurableEmbedding
  have hp : (fun v : ℝ => v + s) ⁻¹' Ioi (r + s) = Ioi r := by
    ext x
    simp only [mem_preimage, mem_Ioi, add_lt_add_iff_right]
  simpa only [map_add_right_eq_self, hp] using
    (hme.setIntegral_map (μ := volume) f (Ioi (r + s))).symm

private theorem gaussian_tail (β s : ℝ) (hβ : 0 < β) (hs : 0 ≤ s) :
    (∫ v : ℝ in Ioi s, Real.exp (-β * v ^ 2)) ≤
      Real.exp (-β * s ^ 2) * (Real.sqrt (Real.pi / β) / 2) := by
  let f : ℝ → ℝ := fun v => Real.exp (-β * v ^ 2)
  have hf : Integrable f := integrable_exp_neg_mul_sq hβ
  have htranslate : Integrable (fun v : ℝ => f (v + s)) := by
    exact (measurePreserving_add_right (volume : Measure ℝ) s).integrable_comp_of_integrable hf
  have hm (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) : f (v + s) ≤ Real.exp (-β * s ^ 2) * f v := by
    dsimp [f]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hv' : 0 ≤ v := (mem_Ioi.mp hv).le
    nlinarith only [mul_nonneg (mul_nonneg hβ.le hv') hs]
  have h := setIntegral_mono_on htranslate.integrableOn
    (hf.const_mul (Real.exp (-β * s ^ 2))).integrableOn measurableSet_Ioi hm
  change (∫ v : ℝ in Ioi s, f v) ≤ _
  calc
    _ = ∫ v : ℝ in Ioi 0, f (v + s) := by
      simpa only [zero_add] using (integral_Ioi_translate f 0 s).symm
    _ ≤ _ := by simpa only [integral_const_mul, f, integral_gaussian_Ioi] using h

private theorem gaussian_complement (β s : ℝ) (hβ : 0 < β) :
    (∫ v : ℝ in Ioi (-s), Real.exp (-β * v ^ 2)) +
      (∫ v : ℝ in Ioi s, Real.exp (-β * v ^ 2)) = Real.sqrt (Real.pi / β) := by
  let f : ℝ → ℝ := fun v => Real.exp (-β * v ^ 2)
  have hf : Integrable f := integrable_exp_neg_mul_sq hβ
  have he (x : ℝ) : f (-x) = f x := by simp [f]
  have h := integral_add_compl (s := Ioi (-s)) measurableSet_Ioi hf
  rw [compl_Ioi, ← integral_comp_neg_Ioi s f] at h
  simp_rw [he] at h
  exact h.trans (integral_gaussian β)


private noncomputable def laplaceFilterMode (α b ω : ℝ) : ℂ :=
  Complex.exp ((-α * b ^ 2 : ℝ) : ℂ) / (2 * (Real.pi : ℂ)) *
    ∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
      Complex.exp ((-α * t ^ 2 : ℝ) : ℂ) * ((b : ℂ) - Complex.I * (t : ℂ))⁻¹

private theorem shifted_gaussian_multiplier {α b ω : ℝ} (hα : 0 < α) (hb : 0 < b) :
    laplaceFilterMode α b ω =
      ((Real.exp (-b * ω) *
        (∫ v : ℝ in Ioi (2 * α * b - ω), Real.exp (- (1 / (4 * α)) * v ^ 2)) /
          Real.sqrt (Real.pi / (1 / (4 * α))) : ℝ) : ℂ) := by
  unfold laplaceFilterMode
  rw [gaussian_cauchy_laplace hα hb]
  let β : ℝ := 1 / (4 * α)
  let c : ℝ := Real.sqrt (Real.pi / α) / (2 * Real.pi)
  let f : ℝ → ℝ := fun v => Real.exp (-β * v ^ 2)
  let g : ℝ → ℂ := fun u => Complex.exp ((-b * u - (u - ω) ^ 2 / (4 * α) : ℝ) : ℂ)
  let d : ℝ := 2 * α * b - ω
  have hpβ : 0 < β := by dsimp [β]; positivity
  have hs : 0 < Real.sqrt (Real.pi / β) := by positivity
  have hprod : Real.pi / α * (Real.pi / β) = (2 * Real.pi) ^ 2 := by
    dsimp [β]
    field_simp
    ring_nf
  have hc : c = (Real.sqrt (Real.pi / β))⁻¹ := by
    rw [inv_eq_one_div]
    apply (eq_div_iff hs.ne').2
    calc
      _ = (Real.sqrt (Real.pi / α) * Real.sqrt (Real.pi / β)) / (2 * Real.pi) := by
        dsimp [c]
        ring_nf
      _ = 1 := by
        rw [← Real.sqrt_mul (div_nonneg Real.pi_pos.le hα.le), hprod, Real.sqrt_sq_eq_abs,
          abs_of_pos (by positivity : 0 < 2 * Real.pi), div_self (by positivity)]
  have hpoint (u : ℝ) : Complex.exp ((-α * b ^ 2 : ℝ) : ℂ) * g u =
      (Real.exp (-b * ω) : ℂ) * (f (u + d) : ℂ) := by
    rw [Complex.ofReal_exp]
    dsimp [g, f]
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.ofReal_add,
      ← Complex.ofReal_add]
    congr 2
    dsimp [β, d]
    field_simp
    ring_nf
  change _ * (_ * (∫ u : ℝ in Ioi 0, g u)) = _
  calc
    _ = (c : ℂ) * (Complex.exp ((-α * b ^ 2 : ℝ) : ℂ) * ∫ u : ℝ in Ioi 0, g u) := by
      dsimp [c]
      push_cast
      ring_nf
    _ = (c : ℂ) * ((Real.exp (-b * ω) : ℂ) * (∫ v : ℝ in Ioi d, f v : ℝ)) := by
      congr 1
      rw [← integral_const_mul]
      simp_rw [hpoint, integral_const_mul]
      apply congrArg (fun z : ℂ => (Real.exp (-b * ω) : ℂ) * z)
      calc
        _ = (((∫ x : ℝ in Ioi 0, f (x + d)) : ℝ) : ℂ) := integral_complex_ofReal
        _ = _ := by rw [integral_Ioi_translate f 0 d, zero_add]
    _ = _ := by
      rw [hc]
      change _ = ((Real.exp (-b * ω) * (∫ v : ℝ in Ioi d, f v) /
        (Real.sqrt (Real.pi / β)) : ℝ) : ℂ)
      push_cast
      ring_nf


private theorem weighted_gaussian_tail {α b ω r : ℝ} (hα : 0 < α) (hr : 0 ≤ r)
    (hr2 : r ^ 2 = (2 * α * b - ω) ^ 2) :
    Real.exp (-b * ω) *
      (∫ v : ℝ in Ioi r, Real.exp (- (1 / (4 * α)) * v ^ 2)) /
        Real.sqrt (Real.pi / (1 / (4 * α))) ≤
      1 / 2 * Real.exp (-ω ^ 2 / (4 * α) - α * b ^ 2) := by
  let β : ℝ := 1 / (4 * α)
  let S : ℝ := Real.sqrt (Real.pi / β)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have htail := gaussian_tail β r hβ hr
  have hexp : -b * ω + -β * r ^ 2 = -ω ^ 2 / (4 * α) - α * b ^ 2 := by
    rw [hr2]
    dsimp [β]
    field_simp
    ring_nf
  change Real.exp (-b * ω) * _ / S ≤ _
  calc
    _ ≤ Real.exp (-b * ω) * (Real.exp (-β * r ^ 2) * (S / 2)) / S :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le) hS.le
    _ = (1 / 2) * (Real.exp (-b * ω) * Real.exp (-β * r ^ 2)) := by
      field_simp
    _ = _ := by rw [← Real.exp_add, hexp]

private theorem positive_frequency_loss {α b ω : ℝ} (hα : 0 < α) (hb : 0 < b)
    (hω : 2 * α * b ≤ ω) :
    ‖laplaceFilterMode α b ω - Complex.exp ((-b * ω : ℝ) : ℂ)‖ ≤
      1 / 2 * Real.exp (-ω ^ 2 / (4 * α) - α * b ^ 2) := by
  let β : ℝ := 1 / (4 * α)
  let S : ℝ := Real.sqrt (Real.pi / β)
  let r : ℝ := ω - 2 * α * b
  let f : ℝ → ℝ := fun v => Real.exp (-β * v ^ 2)
  let T : ℝ := ∫ v : ℝ in Ioi r, f v
  have hβ : 0 < β := by dsimp [β]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hr : 0 ≤ r := sub_nonneg.mpr hω
  have hr2 : r ^ 2 = (2 * α * b - ω) ^ 2 := by dsimp [r]; ring_nf
  have hc : (∫ v : ℝ in Ioi (2 * α * b - ω), f v) = S - T := by
    apply eq_sub_of_add_eq
    simpa only [r, neg_sub] using gaussian_complement β r hβ
  have ht : 0 ≤ T := integral_nonneg (fun _ => (Real.exp_pos _).le)
  rw [shifted_gaussian_multiplier hα hb, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real]
  change |Real.exp (-b * ω) * (∫ v : ℝ in Ioi (2 * α * b - ω), f v) / S -
    Real.exp (-b * ω)| ≤ _
  rw [hc, show Real.exp (-b * ω) * (S - T) / S - Real.exp (-b * ω) =
    -(Real.exp (-b * ω) * T / S) by field_simp; ring_nf, abs_neg, abs_of_nonneg (by positivity)]
  exact weighted_gaussian_tail hα hr hr2

private theorem negative_frequency_leakage {α b ω : ℝ} (hα : 0 < α) (hb : 0 < b)
    (hω : ω ≤ 2 * α * b) :
    ‖laplaceFilterMode α b ω‖ ≤ 1 / 2 * Real.exp (-ω ^ 2 / (4 * α) - α * b ^ 2) := by
  let β : ℝ := 1 / (4 * α)
  let f : ℝ → ℝ := fun v => Real.exp (-β * v ^ 2)
  let r : ℝ := 2 * α * b - ω
  let T : ℝ := ∫ v : ℝ in Ioi r, f v
  have hβ : 0 < β := by dsimp [β]; positivity
  have ht : 0 ≤ T := integral_nonneg (fun _ => (Real.exp_pos _).le)
  rw [shifted_gaussian_multiplier hα hb, Complex.norm_real]
  change |Real.exp (-b * ω) * T / Real.sqrt (Real.pi / β)| ≤ _
  rw [abs_of_nonneg (by positivity)]
  exact weighted_gaussian_tail hα (sub_nonneg.mpr hω) rfl


private noncomputable def planeWaveIntegrand (α b w : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (w : ℂ) * (t : ℂ)) *
    Complex.exp ((-α * t ^ 2 : ℝ) : ℂ) * ((b : ℂ) - Complex.I * (t : ℂ))⁻¹

private theorem real_cauchy_denom_lower {b : ℝ} (hb : 0 < b) (t : ℝ) :
    b ≤ ‖(b : ℂ) - Complex.I * (t : ℂ)‖ := by
  simpa [Complex.mul_re, abs_of_pos hb] using
    Complex.abs_re_le_norm ((b : ℂ) - Complex.I * (t : ℂ))


/-- The real-time scalar phase has modulus one. -/
theorem plane_wave_norm (w t : ℝ) :
    ‖Complex.exp (-Complex.I * (w : ℂ) * (t : ℂ))‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem integrable_filter_integrand {α b M : ℝ} {c : ℝ → ℂ}
    (hα : 0 < α) (hb : 0 < b) (hM : 0 ≤ M) (hc : Continuous c) (hbound : ∀ t, ‖c t‖ ≤ M) :
    Integrable (fun t : ℝ =>
      c t * Complex.exp ((-α * t ^ 2 : ℝ) : ℂ) * ((b : ℂ) - Complex.I * (t : ℂ))⁻¹) := by
  let f : ℝ → ℂ := fun t => c t * Complex.exp ((-α * t ^ 2 : ℝ) : ℂ) *
    ((b : ℂ) - Complex.I * (t : ℂ))⁻¹
  have hf : Continuous f := by
    dsimp [f]
    exact (hc.mul (by fun_prop)).mul
      ((by fun_prop : Continuous (fun t : ℝ => (b : ℂ) - Complex.I * (t : ℂ))).inv₀
        (fun t => norm_pos_iff.mp (hb.trans_le (real_cauchy_denom_lower hb t))))
  change Integrable f
  apply ((integrable_exp_neg_mul_sq hα).const_mul (M * b⁻¹)).mono' hf.aestronglyMeasurable
  filter_upwards [] with t
  simp only [f, norm_mul, norm_inv, Complex.norm_exp, Complex.ofReal_re]
  calc
    _ ≤ (M * Real.exp (-α * t ^ 2)) * b⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hbound t) (Real.exp_pos _).le)
        (inv_anti₀ hb (real_cauchy_denom_lower hb t)) (by positivity) (by positivity)
    _ = _ := by ring_nf

private theorem integrable_planeWave {α b : ℝ} (hα : 0 < α) (hb : 0 < b) (w : ℝ) :
    Integrable (planeWaveIntegrand α b w) := by
  unfold planeWaveIntegrand
  exact integrable_filter_integrand hα hb zero_le_one (by fun_prop) (fun t => (plane_wave_norm w t).le)

/-- The Gaussian-regularized Cauchy integral for positive imaginary time. -/
noncomputable def gaussianExpectation (α b : ℝ) (c : ℝ → ℂ) : ℂ :=
  Complex.exp ((-α * b ^ 2 : ℝ) : ℂ) / (2 * (Real.pi : ℂ)) *
    ∫ t : ℝ, c t * Complex.exp ((-α * t ^ 2 : ℝ) : ℂ) * ((b : ℂ) - Complex.I * (t : ℂ))⁻¹

private theorem filter_finite_frequencies {n : Type*} [Fintype n] {α b : ℝ}
    (hα : 0 < α) (hb : 0 < b) (ω : n → ℝ) (p q : n → ℂ) :
    gaussianExpectation α b (fun t =>
      (∑ j : n, p j * Complex.exp (-Complex.I * (ω j : ℂ) * (t : ℂ))) -
        (∑ j : n, q j * Complex.exp (-Complex.I * ((-ω j : ℝ) : ℂ) * (t : ℂ)))) =
      (∑ j : n, p j * laplaceFilterMode α b (ω j)) -
        (∑ j : n, q j * laplaceFilterMode α b (-ω j)) := by
  have hP (j : n) : Integrable (fun t => p j * planeWaveIntegrand α b (ω j) t) :=
    (integrable_planeWave hα hb _).const_mul _
  have hQ (j : n) : Integrable (fun t => q j * planeWaveIntegrand α b (-ω j) t) :=
    (integrable_planeWave hα hb _).const_mul _
  have hpoint (t : ℝ) :
      ((∑ j : n, p j * Complex.exp (-Complex.I * (ω j : ℂ) * (t : ℂ))) -
        (∑ j : n, q j * Complex.exp (-Complex.I * ((-ω j : ℝ) : ℂ) * (t : ℂ)))) *
          Complex.exp ((-α * t ^ 2 : ℝ) : ℂ) * ((b : ℂ) - Complex.I * (t : ℂ))⁻¹ =
      (∑ j : n, p j * planeWaveIntegrand α b (ω j) t) -
        (∑ j : n, q j * planeWaveIntegrand α b (-ω j) t) := by
    simp only [sub_mul, Finset.sum_mul, planeWaveIntegrand, mul_assoc]
  unfold gaussianExpectation
  simp_rw [hpoint]
  rw [integral_sub (integrable_finsetSum Finset.univ (fun j _ => hP j))
    (integrable_finsetSum Finset.univ (fun j _ => hQ j)),
    integral_finsetSum Finset.univ (fun j _ => hP j),
    integral_finsetSum Finset.univ (fun j _ => hQ j), mul_sub]
  simp_rw [integral_const_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold laplaceFilterMode planeWaveIntegrand
    ring_nf
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold laplaceFilterMode planeWaveIntegrand
    ring_nf

/-- A finite gapped frequency expansion is recovered from the Cauchy integral up to the Gaussian tail error. -/
theorem finite_filter_error {n : Type*} [Fintype n] {α b γ N : ℝ}
    (hα : 0 < α) (hb : 0 < b) (hγ : 0 < γ) (hcut : 2 * α * b ≤ γ)
    (ω : n → ℝ) (p q : n → ℂ) (hg : ∀ j, ω j = 0 ∨ γ ≤ ω j)
    (h0 : ∀ j, ω j = 0 → p j = 0 ∧ q j = 0)
    (hp : (∑ j : n, ‖p j‖) ≤ N) (hq : (∑ j : n, ‖q j‖) ≤ N) :
    ‖(∑ j : n, p j * (Real.exp (-b * ω j) : ℂ)) -
        gaussianExpectation α b (fun t =>
          (∑ j : n, p j * Complex.exp (-Complex.I * (ω j : ℂ) * (t : ℂ))) -
            (∑ j : n, q j * Complex.exp (-Complex.I * ((-ω j : ℝ) : ℂ) * (t : ℂ))))‖
      ≤ N * Real.exp (-γ ^ 2 / (4 * α) - α * b ^ 2) := by
  let ε : ℝ := (1 / 2) * Real.exp (-γ ^ 2 / (4 * α) - α * b ^ 2)
  let E : ℝ → ℂ := fun w => (Real.exp (-b * w) : ℂ)
  let M : ℝ → ℂ := laplaceFilterMode α b
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have he (w : ℝ) (hw : γ ≤ w) :
      1 / 2 * Real.exp (-w ^ 2 / (4 * α) - α * b ^ 2) ≤ ε := by
    dsimp [ε]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hs : γ ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hγ.le hw _
    exact sub_le_sub_right (div_le_div_of_nonneg_right (neg_le_neg hs) (by positivity)) _
  have hP (j : n) : ‖p j * (E (ω j) - M (ω j))‖ ≤ ‖p j‖ * ε := by
    rcases hg j with h | h
    · simp [(h0 j h).1]
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      dsimp [E, M]
      rw [norm_sub_rev, Complex.ofReal_exp]
      exact (positive_frequency_loss hα hb (hcut.trans h)).trans (he _ h)
  have hQ (j : n) : ‖q j * M (-ω j)‖ ≤ ‖q j‖ * ε := by
    rcases hg j with h | h
    · simp [(h0 j h).2]
    · have hneg : -ω j ≤ 2 * α * b :=
        (neg_nonpos.mpr (hγ.le.trans h)).trans (by positivity)
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine le_trans ?_ (he (ω j) h)
      simpa only [M, neg_sq] using negative_frequency_leakage hα hb hneg
  rw [filter_finite_frequencies hα hb]
  change ‖(∑ j : n, p j * E (ω j)) -
    ((∑ j : n, p j * M (ω j)) - (∑ j : n, q j * M (-ω j)))‖ ≤ _
  have hsub :
      (∑ j : n, p j * E (ω j)) -
        ((∑ j : n, p j * M (ω j)) - (∑ j : n, q j * M (-ω j))) =
      ((∑ j : n, p j * E (ω j)) - (∑ j : n, p j * M (ω j))) +
        (∑ j : n, q j * M (-ω j)) := by ring_nf
  rw [hsub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ‖∑ j : n, p j * (E (ω j) - M (ω j))‖ + ‖∑ j : n, q j * M (-ω j)‖ := norm_add_le _ _
    _ ≤ (∑ j : n, ‖p j * (E (ω j) - M (ω j))‖) + (∑ j : n, ‖q j * M (-ω j)‖) :=
      add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ (∑ j : n, ‖p j‖) * ε + (∑ j : n, ‖q j‖) * ε := by
      simp only [Finset.sum_mul]
      exact add_le_add (Finset.sum_le_sum (fun j _ => hP j)) (Finset.sum_le_sum (fun j _ => hQ j))
    _ ≤ N * ε + N * ε := add_le_add (mul_le_mul_of_nonneg_right hp hε)
      (mul_le_mul_of_nonneg_right hq hε)
    _ = _ := by dsimp [ε]; ring_nf


private theorem exp_increment_le (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
  nlinarith only [hm]

private theorem symmetric_exp_integral (κ T : ℝ) (hT : 0 ≤ T) :
    (∫ t : ℝ in Icc (-T) T, κ * Real.exp (κ * |t|)) = 2 * (Real.exp (κ * T) - 1) := by
  let f : ℝ → ℝ := fun t => κ * Real.exp (κ * |t|)
  let g : ℝ → ℝ := fun t => κ * Real.exp (κ * t)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hle : -T ≤ T := by linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hf.intervalIntegrable (-T) 0)
    (hf.intervalIntegrable 0 T)
  have hsym : (∫ t in (-T)..0, f t) = ∫ t in 0..T, f t := by
    calc
      _ = ∫ t in (0 : ℝ)..T, f (-t) := by
        simpa only [neg_zero] using (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T) f).symm
      _ = _ := by simp only [f, abs_neg]
  have hpos : (∫ t in (0 : ℝ)..T, f t) = ∫ t in 0..T, g t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT]
    intro r hr
    simp only [f, g, abs_of_nonneg hr.1]
  have hd (r : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (κ * t)) (g r) r := by
    have hin : HasDerivAt (fun t : ℝ => κ * t) κ r := hasDerivAt_const_mul κ
    simpa only [g, mul_comm] using hin.exp
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (hg.intervalIntegrable 0 T)
  change (∫ t : ℝ in Icc (-T) T, f t) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle, ← hsplit,
    hsym, hpos, hFTC]
  simp only [mul_zero, Real.exp_zero]
  ring_nf

private theorem symmetric_gaussian_tail {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    (∫ t : ℝ in (Icc (-T) T)ᶜ, Real.exp (-α * t ^ 2)) ≤
      Real.sqrt (Real.pi / α) * Real.exp (-α * T ^ 2) := by
  let f : ℝ → ℝ := fun v => Real.exp (-α * v ^ 2)
  have hf : Integrable f := integrable_exp_neg_mul_sq hα
  have hdis : Disjoint (Iio (-T)) (Ioi T) := by
    refine Set.disjoint_left.mpr fun r hr hs => ?_
    have hr' : r < -T := hr
    have hs' : T < r := hs
    linarith
  have he : (∫ v : ℝ in Iio (-T), f v) = ∫ v : ℝ in Ioi T, f v := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi T f]
    simp only [f, neg_sq]
  have htail := gaussian_tail α T hα hT
  change (∫ t : ℝ in (Icc (-T) T)ᶜ, f t) ≤ _
  have hcompl : (Icc (-T) T)ᶜ = Iio (-T) ∪ Ioi T := by
    ext r
    simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  rw [hcompl, setIntegral_union hdis measurableSet_Ioi hf.integrableOn hf.integrableOn, he]
  calc
    _ ≤ Real.exp (-α * T ^ 2) * (Real.sqrt (Real.pi / α) / 2) +
          Real.exp (-α * T ^ 2) * (Real.sqrt (Real.pi / α) / 2) := add_le_add htail htail
    _ = _ := by ring_nf

private theorem imag_cauchy_denom_lower (b t : ℝ) :
    |t| ≤ ‖(b : ℂ) - Complex.I * (t : ℂ)‖ := by
  simpa [Complex.mul_im] using Complex.abs_im_le_norm ((b : ℂ) - Complex.I * (t : ℂ))

/-- Local growth and a global norm bound give the near and far estimates for the filtered integral. -/
theorem gaussian_filter_near_far {α b T κ D N : ℝ} {c : ℝ → ℂ}
    (hα : 0 < α) (hb : 0 < b) (hT : 0 < T) (hκ : 0 ≤ κ) (hD : 0 ≤ D) (hN : 0 ≤ N)
    (hc : Continuous c) (hglobal : ∀ t, ‖c t‖ ≤ 2 * N)
    (hlocal : ∀ t, |t| ≤ T → ‖c t‖ ≤ D * (Real.exp (κ * |t|) - 1)) :
    ‖gaussianExpectation α b c‖ ≤ Real.exp (-α * b ^ 2) / (2 * Real.pi) *
      (2 * D * (Real.exp (κ * T) - 1) +
        (2 * N / T) * (Real.sqrt (Real.pi / α) * Real.exp (-α * T ^ 2))) := by
  let f : ℝ → ℂ := fun t => c t * Complex.exp ((-α * t ^ 2 : ℝ) : ℂ) *
    ((b : ℂ) - Complex.I * (t : ℂ))⁻¹
  let u : ℝ → ℝ := fun t => κ * Real.exp (κ * |t|)
  let g : ℝ → ℝ := fun t => Real.exp (-α * t ^ 2)
  let d : ℝ → ℝ := fun t => ‖(b : ℂ) - Complex.I * (t : ℂ)‖
  let I := Icc (-T) T
  have hd (t : ℝ) : 0 < d t := hb.trans_le (real_cauchy_denom_lower hb t)
  have hfn (t : ℝ) : ‖f t‖ = ‖c t‖ * g t / d t := by
    simp only [f, g, d, norm_mul, norm_inv, Complex.norm_exp, Complex.ofReal_re, div_eq_mul_inv]
  have hg : Integrable g := integrable_exp_neg_mul_sq hα
  have hf : Integrable f := integrable_filter_integrand hα hb (by positivity) hc hglobal
  have hnear (t : ℝ) (ht : t ∈ I) : ‖f t‖ ≤ D * u t := by
    have hgt : g t ≤ 1 := by
      dsimp [g]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (sq_nonneg t))
    have ht' : |t| ≤ T := abs_le.mpr ht
    have hn : ‖c t‖ * g t ≤ (D * u t) * d t := by
      calc
        _ ≤ ‖c t‖ := mul_le_of_le_one_right (norm_nonneg _) hgt
        _ ≤ D * (Real.exp (κ * |t|) - 1) := hlocal t ht'
        _ ≤ D * ((κ * |t|) * Real.exp (κ * |t|)) :=
          mul_le_mul_of_nonneg_left (exp_increment_le _) hD
        _ = (D * u t) * |t| := by dsimp [u]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_left (imag_cauchy_denom_lower b t) (by dsimp [u]; positivity)
    rw [hfn, div_le_iff₀ (hd t)]
    exact hn
  have hfar (t : ℝ) (ht : t ∈ Iᶜ) : ‖f t‖ ≤ (2 * N / T) * g t := by
    have ht' : T ≤ |t| := le_of_lt (lt_of_not_ge (fun hh => ht (abs_le.mp hh)))
    rw [hfn]
    calc
      _ ≤ (2 * N * g t) / d t :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hglobal t) (Real.exp_pos _).le)
          (hd t).le
      _ ≤ (2 * N * g t) / T := div_le_div_of_nonneg_left (by dsimp [g]; positivity) hT
        (ht'.trans (imag_cauchy_denom_lower b t))
      _ = _ := by ring_nf
  have hI : MeasurableSet I := measurableSet_Icc
  have huc : Continuous u := by dsimp [u]; fun_prop
  have hnI : (∫ t : ℝ in I, ‖f t‖) ≤ 2 * D * (Real.exp (κ * T) - 1) := by
    calc
      _ ≤ ∫ t : ℝ in I, D * u t :=
        setIntegral_mono_on hf.norm.integrableOn
          (ContinuousOn.integrableOn_Icc (continuous_const.mul huc).continuousOn) hI hnear
      _ = _ := by rw [integral_const_mul, symmetric_exp_integral κ T hT.le]; ring_nf
  have hfI : (∫ t : ℝ in Iᶜ, ‖f t‖) ≤
      (2 * N / T) * (Real.sqrt (Real.pi / α) * Real.exp (-α * T ^ 2)) := by
    calc
      _ ≤ ∫ t : ℝ in Iᶜ, (2 * N / T) * g t :=
        setIntegral_mono_on hf.norm.integrableOn (hg.const_mul (2 * N / T)).integrableOn hI.compl hfar
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (symmetric_gaussian_tail hα hT.le) (by positivity)
  unfold gaussianExpectation
  change ‖_ * (∫ t : ℝ, f t)‖ ≤ _
  rw [norm_mul, show ‖Complex.exp ((-α * b ^ 2 : ℝ) : ℂ) / (2 * (Real.pi : ℂ))‖ =
    Real.exp (-α * b ^ 2) / (2 * Real.pi) by
      have hpow : ((b : ℂ) ^ 2).re = b ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
      simp [Complex.norm_exp, abs_of_pos Real.pi_pos, hpow]]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_integral_le_integral_norm f).trans <|
    (integral_add_compl hI hf.norm).symm.le.trans (add_le_add hnI hfI)

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.ImaginaryTime.GaussianFilter
