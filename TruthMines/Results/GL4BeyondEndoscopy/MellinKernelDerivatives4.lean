-- SPDX-License-Identifier: MIT
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TruthMines.Results.GL4BeyondEndoscopy.MellinKernelDecay4

/-! # Logarithmic derivatives of the two exact Mellin cutoffs

Differentiation in the log-radius variable is used instead of estimates of ordinary
derivatives at the origin. Every order of differentiation is justified by a common
integrable Gaussian majorant on a neighborhood of the log-radius. The existing
contour shift then supplies rapid decay of every derivative, without a new contour
shift for each derivative.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.GL4BeyondEndoscopy

open Complex Filter MeasureTheory Set Polynomial
open scoped BigOperators Topology

noncomputable section

def verticalArg4 (σ t : ℝ) : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)

private def mellinEnvelopeCoeff4 (σ : ℝ) : ℝ :=
  (2 * (2 * Real.pi) ^ (-σ) * Real.Gamma σ) ^ 3 *
    (Real.exp (σ ^ 2) / σ) * Real.exp (9 * Real.pi ^ 2 / 8)

private lemma mellinEnvelopeCoeff4_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < mellinEnvelopeCoeff4 σ := by
  unfold mellinEnvelopeCoeff4
  have h := Real.Gamma_pos_of_pos hσ
  positivity

private def gaussianMomentEnvelope4 (σ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ((n.factorial : ℝ) * Real.exp (σ + 1)) * Real.exp (-(1 / 4 : ℝ) * t ^ 2)

private lemma gaussianMomentEnvelope4_nonneg (σ : ℝ) (n : ℕ) (t : ℝ) :
    0 ≤ gaussianMomentEnvelope4 σ n t := by
  unfold gaussianMomentEnvelope4
  positivity

private lemma gaussianMomentEnvelope4_integrable (σ : ℝ) (n : ℕ) :
    Integrable (gaussianMomentEnvelope4 σ n) volume := by
  unfold gaussianMomentEnvelope4
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _

private lemma norm_verticalArg_pow_gaussian_le (σ : ℝ) (hσ : 0 ≤ σ) (n : ℕ) (t : ℝ) :
    ‖verticalArg4 σ t‖ ^ n * Real.exp (-(1 / 2 : ℝ) * t ^ 2) ≤
      gaussianMomentEnvelope4 σ n t := by
  have hnorm : ‖verticalArg4 σ t‖ ≤ σ + |t| := by
    simpa [verticalArg4, abs_of_nonneg hσ] using
      Complex.norm_le_abs_re_add_abs_im (verticalArg4 σ t)
  have hfact : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hp := (div_le_iff₀ hfact).mp
    (Real.pow_div_factorial_le_exp ‖verticalArg4 σ t‖ (norm_nonneg _) n)
  have habs : |t| ^ 2 = t ^ 2 := sq_abs t
  have hcomplete : ‖verticalArg4 σ t‖ - t ^ 2 / 2 ≤ σ + 1 - t ^ 2 / 4 := by
    nlinarith [sq_nonneg (|t| - 2), habs, hnorm]
  calc
    _ ≤ (Real.exp ‖verticalArg4 σ t‖ * (n.factorial : ℝ)) *
          Real.exp (-(1 / 2 : ℝ) * t ^ 2) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = (n.factorial : ℝ) * Real.exp (‖verticalArg4 σ t‖ - t ^ 2 / 2) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ (n.factorial : ℝ) * Real.exp (σ + 1 - t ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcomplete) hfact.le
    _ = gaussianMomentEnvelope4 σ n t := by
      unfold gaussianMomentEnvelope4
      rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
      congr 2
      ring

/-- The exact log-Mellin integrand after multiplying by the spectral parameter
`(-u)^n` for the n-th logarithmic derivative. -/
def dualArchLogIntegrand4 (r₂ : ℕ) (σ : ℝ) (n : ℕ) (x t : ℝ) : ℂ :=
  let u := verticalArg4 σ t
  ((-u) ^ n * (quarticYunGamma r₂ u / quarticYunGamma r₂ (1 - u)) *
    gaussianMellinTilde u) * Complex.exp ((-u) * (x : ℂ))

private lemma cexp_logRadius_cpow (x : ℝ) (u : ℂ) :
    ((Real.exp x : ℝ) : ℂ) ^ (-u) = Complex.exp ((-u) * (x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
  congr 1
  ring

lemma dualArchLogIntegrand4_eq (r₂ : ℕ) (σ : ℝ) (n : ℕ) (x t : ℝ) :
    dualArchLogIntegrand4 r₂ σ n x t =
      (-verticalArg4 σ t) ^ n *
        dualArchComplexIntegrand4 r₂ (Real.exp x) (verticalArg4 σ t) := by
  unfold dualArchLogIntegrand4 dualArchComplexIntegrand4
  rw [cexp_logRadius_cpow]
  ring

private lemma norm_dualArchLogIntegrand4_le (r₂ : ℕ) (hr₂ : r₂ ≤ 3)
    {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (x t : ℝ) :
    ‖dualArchLogIntegrand4 r₂ σ n x t‖ ≤
      (mellinEnvelopeCoeff4 σ * Real.exp (-σ * x)) *
        gaussianMomentEnvelope4 σ n t := by
  rw [dualArchLogIntegrand4_eq, norm_mul, norm_pow, norm_neg]
  have hu : 0 < (verticalArg4 σ t).re := by simpa [verticalArg4] using hσ
  have hb := norm_dualArchComplexIntegrand4_le r₂ hr₂ (Real.exp_pos x) hu
  have hpower : (Real.exp x) ^ (-σ) = Real.exp (-σ * x) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp]
    congr 1
    ring
  have hb' : ‖dualArchComplexIntegrand4 r₂ (Real.exp x) (verticalArg4 σ t)‖ ≤
      (mellinEnvelopeCoeff4 σ * Real.exp (-σ * x)) *
        Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    simpa [verticalArg4, mellinEnvelopeCoeff4, hpower] using hb
  calc
    _ ≤ ‖verticalArg4 σ t‖ ^ n *
      ((mellinEnvelopeCoeff4 σ * Real.exp (-σ * x)) *
        Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
      mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = (mellinEnvelopeCoeff4 σ * Real.exp (-σ * x)) *
      (‖verticalArg4 σ t‖ ^ n * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_verticalArg_pow_gaussian_le σ hσ.le n t)
      (mul_nonneg (mellinEnvelopeCoeff4_pos hσ).le (Real.exp_pos _).le)

private lemma measurable_dualArchLogIntegrand4 (r₂ : ℕ) (hr₂ : r₂ ≤ 3)
    {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (x : ℝ) :
    AEStronglyMeasurable (dualArchLogIntegrand4 r₂ σ n x) volume := by
  change AEStronglyMeasurable (fun t => dualArchLogIntegrand4 r₂ σ n x t) volume
  simp_rw [dualArchLogIntegrand4_eq]
  have hc : Continuous (fun t : ℝ => (-verticalArg4 σ t) ^ n) := by
    unfold verticalArg4
    fun_prop
  exact hc.aestronglyMeasurable.mul
    (integrable_dualArchVertical4 r₂ hr₂ (Real.exp_pos x) hσ).aestronglyMeasurable

private lemma integrable_dualArchLogIntegrand4 (r₂ : ℕ) (hr₂ : r₂ ≤ 3)
    {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (x : ℝ) :
    Integrable (dualArchLogIntegrand4 r₂ σ n x) volume :=
  ((gaussianMomentEnvelope4_integrable σ n).const_mul
    (mellinEnvelopeCoeff4 σ * Real.exp (-σ * x))).mono'
    (measurable_dualArchLogIntegrand4 r₂ hr₂ hσ n x)
    (Eventually.of_forall (norm_dualArchLogIntegrand4_le r₂ hr₂ hσ n x))

private lemma hasDerivAt_dualArchLogIntegrand4 (r₂ : ℕ) (σ : ℝ) (n : ℕ) (x t : ℝ) :
    HasDerivAt (fun y => dualArchLogIntegrand4 r₂ σ n y t)
      (dualArchLogIntegrand4 r₂ σ (n + 1) x t) x := by
  let u := verticalArg4 σ t
  let K := (-u) ^ n * (quarticYunGamma r₂ u / quarticYunGamma r₂ (1 - u)) *
    gaussianMellinTilde u
  have h := (((hasDerivAt_id' x).ofReal_comp.const_mul (-u)).cexp).const_mul K
  convert h using 1
  · funext y
    rfl
  · simp [dualArchLogIntegrand4, K, u, pow_succ]
    ring

/-- The vertical integral representing a logarithmic derivative of any order. -/
def dualArchLogMoment4 (r₂ : ℕ) (σ : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, dualArchLogIntegrand4 r₂ σ n x t

theorem hasDerivAt_dualArchLogMoment4 (r₂ : ℕ) (hr₂ : r₂ ≤ 3)
    {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (x : ℝ) :
    HasDerivAt (dualArchLogMoment4 r₂ σ n) (dualArchLogMoment4 r₂ σ (n + 1) x) x := by
  let F := dualArchLogIntegrand4 r₂ σ n
  let G := dualArchLogIntegrand4 r₂ σ (n + 1)
  let B (t : ℝ) := (mellinEnvelopeCoeff4 σ * Real.exp (-σ * (x - 1))) *
    gaussianMomentEnvelope4 σ (n + 1) t
  have hB : Integrable B volume :=
    (gaussianMomentEnvelope4_integrable σ (n + 1)).const_mul _
  have hbound (t y : ℝ) (hy : y ∈ Metric.ball x 1) : ‖G y t‖ ≤ B t := by
    have hy' : |y - x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    have hlow : x - 1 ≤ y := by linarith [(abs_lt.mp hy').1]
    have hexp : Real.exp (-σ * y) ≤ Real.exp (-σ * (x - 1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlow (neg_nonpos.mpr hσ.le))
    exact (norm_dualArchLogIntegrand4_le r₂ hr₂ hσ (n + 1) y t).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp (mellinEnvelopeCoeff4_pos hσ).le)
        (gaussianMomentEnvelope4_nonneg σ (n + 1) t))
  obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := G) (bound := B)
    (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall (measurable_dualArchLogIntegrand4 r₂ hr₂ hσ n))
    (integrable_dualArchLogIntegrand4 r₂ hr₂ hσ n x)
    (measurable_dualArchLogIntegrand4 r₂ hr₂ hσ (n + 1) x)
    (Eventually.of_forall hbound) hB
    (Eventually.of_forall fun t y _ => hasDerivAt_dualArchLogIntegrand4 r₂ σ n y t)
  exact hd.const_mul ((2 * Real.pi : ℝ) : ℂ)⁻¹

/-- The n-th derivative of the true kernel in logarithmic coordinates is exactly the
vertical log-Mellin moment at any admissible abscissa. -/
theorem iteratedDeriv_dualArchLogKernel4 (r₂ : ℕ) (hr₂ : r₂ ≤ 3)
    {σ : ℝ} (hσ : (1 : ℝ) / 4 ≤ σ) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => dualArchKernel4 r₂ (Real.exp x)) =
      dualArchLogMoment4 r₂ σ n := by
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    funext x
    rw [dualArchKernel4_eq_shifted r₂ hr₂ (Real.exp_pos x) hσ, dualArchLogMoment4]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      rw [dualArchLogIntegrand4_eq, pow_zero, one_mul]
      rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (hasDerivAt_dualArchLogMoment4 r₂ hr₂ (by linarith) n x).deriv

theorem contDiff_dualArchLogKernel4 (r₂ : ℕ) (hr₂ : r₂ ≤ 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => dualArchKernel4 r₂ (Real.exp x)) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [iteratedDeriv_dualArchLogKernel4 r₂ hr₂ (σ := 1 / 4) (by norm_num) n]
  exact fun x => (hasDerivAt_dualArchLogMoment4 r₂ hr₂ (by norm_num) n x).differentiableAt

/-- Uniform arbitrary-order decay of every logarithmic derivative, with the same
free contour abscissa that gives rapid decay of the original kernel. -/
theorem exists_iteratedDeriv_dualArchLogKernel4_decay (r₂ : ℕ) (hr₂ : r₂ ≤ 3)
    {σ : ℝ} (hσ : (1 : ℝ) / 4 ≤ σ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      ‖iteratedDeriv n (fun y : ℝ => dualArchKernel4 r₂ (Real.exp y)) x‖ ≤
        C * Real.exp (-σ * x) := by
  have hσp : 0 < σ := by linarith
  let E := gaussianMomentEnvelope4 σ n
  let C := (2 * Real.pi)⁻¹ * mellinEnvelopeCoeff4 σ * (∫ t : ℝ, E t) + 1
  have hE : 0 ≤ ∫ t : ℝ, E t := integral_nonneg (gaussianMomentEnvelope4_nonneg σ n)
  have hK : 0 < mellinEnvelopeCoeff4 σ := mellinEnvelopeCoeff4_pos hσp
  refine ⟨C, by dsimp [C]; positivity, fun x => ?_⟩
  rw [iteratedDeriv_dualArchLogKernel4 r₂ hr₂ hσ n, dualArchLogMoment4,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  have hdom := (gaussianMomentEnvelope4_integrable σ n).const_mul
    (mellinEnvelopeCoeff4 σ * Real.exp (-σ * x))
  have hint := (norm_integral_le_integral_norm _).trans
    (integral_mono (integrable_dualArchLogIntegrand4 r₂ hr₂ hσp n x).norm hdom
      (norm_dualArchLogIntegrand4_le r₂ hr₂ hσp n x))
  rw [integral_const_mul] at hint
  calc
    _ ≤ (2 * Real.pi)⁻¹ * ((mellinEnvelopeCoeff4 σ * Real.exp (-σ * x)) *
        ∫ t : ℝ, E t) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ ≤ C * Real.exp (-σ * x) := by dsimp [C]; nlinarith [Real.exp_pos (-σ * x)]

/-- The derivative of the Gaussian cutoff in the logarithmic radius coordinate. -/
theorem hasDerivAt_gaussianLogCutoff4 (x : ℝ) :
    HasDerivAt (fun y : ℝ => gaussianCutoffF (Real.exp y))
      (-(2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-(x ^ 2 / 4))) x := by
  let f : ℝ → ℝ := fun w => Real.exp (-(w ^ 2))
  have hf : Continuous f := by unfold f; fun_prop
  have hi : Integrable f volume := by
    simpa [f, neg_one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have ht : (fun a : ℝ => ∫ w in Ioi a, f w) =
      fun a => (∫ w in Ioi (0 : ℝ), f w) - ∫ w in (0 : ℝ)..a, f w := by
    funext a
    have h := intervalIntegral.integral_Ioi_sub_Ioi' (a := 0) (b := a)
      hi.integrableOn hi.integrableOn
    linarith
  have hd : HasDerivAt (fun a : ℝ => ∫ w in Ioi a, f w) (-f (x / 2)) (x / 2) := by
    rw [ht]
    have hi : HasDerivAt (fun a : ℝ => ∫ w in (0 : ℝ)..a, f w)
        (f (x / 2)) (x / 2) :=
      intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 (x / 2))
        hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    exact hi.const_sub (∫ w in Ioi (0 : ℝ), f w)
  have hcomp := hd.comp x ((hasDerivAt_id' x).div_const 2)
  have hcomp' := hcomp.const_mul (Real.sqrt Real.pi)⁻¹
  convert hcomp' using 1
  · funext y
    simp [gaussianCutoffF, f, Real.exp_pos, Real.log_exp]
  · have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    dsimp [f]
    field_simp
    congr 1
    ring

/-- Polynomial multiplier for the successive derivatives of the Gaussian cutoff. -/
def gaussianLogPoly4 : ℕ → ℝ[X]
  | 0 => Polynomial.C (-(2 * Real.sqrt Real.pi)⁻¹)
  | n + 1 => (gaussianLogPoly4 n).derivative -
      Polynomial.C ((1 : ℝ) / 2) * Polynomial.X * gaussianLogPoly4 n

private lemma hasDerivAt_gaussianLogPolyTimes4 (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => (gaussianLogPoly4 n).eval y * Real.exp (-(y ^ 2 / 4)))
      ((gaussianLogPoly4 (n + 1)).eval x * Real.exp (-(x ^ 2 / 4))) x := by
  have h := ((gaussianLogPoly4 n).hasDerivAt x).mul
    ((((hasDerivAt_id' x).pow 2).div_const 4).neg.exp)
  convert h using 1
  simp [gaussianLogPoly4]
  ring

theorem iteratedDeriv_gaussianLogCutoff4_succ (n : ℕ) :
    iteratedDeriv (n + 1) (fun x : ℝ => gaussianCutoffF (Real.exp x)) =
      fun x => (gaussianLogPoly4 n).eval x * Real.exp (-(x ^ 2 / 4)) := by
  induction n with
  | zero =>
    rw [Nat.zero_add, iteratedDeriv_one]
    funext x
    simpa [gaussianLogPoly4] using (hasDerivAt_gaussianLogCutoff4 x).deriv
  | succ n ih =>
    rw [show n + 1 + 1 = (n + 1) + 1 by rfl, iteratedDeriv_succ, ih]
    funext x
    exact (hasDerivAt_gaussianLogPolyTimes4 n x).deriv

theorem contDiff_gaussianLogCutoff4 :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => gaussianCutoffF (Real.exp x)) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  cases n with
  | zero =>
    rw [iteratedDeriv_zero]
    exact fun x => (hasDerivAt_gaussianLogCutoff4 x).differentiableAt
  | succ n =>
    rw [iteratedDeriv_gaussianLogCutoff4_succ]
    exact fun x => (hasDerivAt_gaussianLogPolyTimes4 n x).differentiableAt

private lemma exists_polynomial_gaussian_decay (P : ℝ[X]) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      |P.eval x * Real.exp (-(x ^ 2 / 4))| ≤ C * Real.exp (-(N : ℝ) * x) := by
  let S : ℝ := ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * (i.factorial : ℝ)
  let C := (S + 1) * Real.exp (((N : ℝ) + 1) ^ 2)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨C, by dsimp [C]; positivity, fun x hx => ?_⟩
  have hsum : |P.eval x| ≤ S * Real.exp x := by
    rw [Polynomial.eval_eq_sum_range]
    calc
      _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i * x ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1),
          (|P.coeff i| * (i.factorial : ℝ)) * Real.exp x := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hfact : 0 < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
        have hpow := (div_le_iff₀ hfact).mp (Real.pow_div_factorial_le_exp x hx i)
        rw [abs_mul, abs_of_nonneg (pow_nonneg hx _), mul_assoc]
        exact mul_le_mul_of_nonneg_left (by rwa [mul_comm]) (abs_nonneg _)
      _ = S * Real.exp x := by rw [Finset.sum_mul]
  rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  have hcomplete : x - x ^ 2 / 4 ≤ ((N : ℝ) + 1) ^ 2 - (N : ℝ) * x := by
    nlinarith [sq_nonneg (x / 2 - ((N : ℝ) + 1))]
  calc
    _ ≤ (S * Real.exp x) * Real.exp (-(x ^ 2 / 4)) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = S * Real.exp (x - x ^ 2 / 4) := by rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
    _ ≤ S * Real.exp (((N : ℝ) + 1) ^ 2 - (N : ℝ) * x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcomplete) hS
    _ ≤ C * Real.exp (-(N : ℝ) * x) := by
      rw [sub_eq_add_neg, Real.exp_add, neg_mul]
      change S * (Real.exp (((N : ℝ) + 1) ^ 2) * Real.exp (-(↑N * x))) ≤
        ((S + 1) * Real.exp (((N : ℝ) + 1) ^ 2)) * Real.exp (-(↑N * x))
      rw [← mul_assoc]
      gcongr
      linarith

/-- Every logarithmic derivative of the Gaussian cutoff is rapidly decreasing
as the positive log-radius tends to infinity. -/
theorem exists_iteratedDeriv_gaussianLogCutoff4_decay (n N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      |iteratedDeriv n (fun y : ℝ => gaussianCutoffF (Real.exp y)) x| ≤
        C * Real.exp (-(N : ℝ) * x) := by
  cases n with
  | zero =>
    rw [iteratedDeriv_zero]
    obtain ⟨C, hC, h⟩ := exists_gaussianCutoffF_rapid_decay N
    refine ⟨C, hC, fun x hx => ?_⟩
    have hE : 1 ≤ Real.exp x := Real.one_le_exp_iff.mpr hx
    have h := h (Real.exp x) hE
    rwa [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp, mul_comm x] at h
  | succ n =>
    rw [iteratedDeriv_gaussianLogCutoff4_succ]
    exact exists_polynomial_gaussian_decay (gaussianLogPoly4 n) N

end
end TruthMines.Results.GL4BeyondEndoscopy
