-- SPDX-License-Identifier: MIT
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import TruthMines.Results.GL4BeyondEndoscopy.Statement

/-!
# Analytic Mellin–Barnes Contour Shift and Rapid Decay of `gaussianCutoffF` and `dualArchKernel4`

Establishes the analytic smoothing and arbitrary-order rapid-decay estimates for the canonical
primary cutoff `gaussianCutoffF` and dual Mellin–Barnes kernel `dualArchKernel4 r₂` across all
three real quartic signatures `r₂ ∈ {0, 1, 2}`:

1. **Pole-free inverse Gamma factor**: `fun s => (quarticYunGamma r₂ s)⁻¹` is entire on `ℂ`, and
   `quarticYunGamma r₂` is holomorphic and non-vanishing on `{s : ℂ | 0 < s.re}`.
2. **Euler–Deligne reflection on `0 < u.re`**:
   `quarticYunGamma r₂ u / quarticYunGamma r₂ (1 - u) = (Γ_ℂ(u) cos(π u / 2))^{3 - r₂} (Γ_ℂ(u) sin(π u / 2))^{r₂}`,
   yielding uniform vertical strip bounds `≤ C(σ) e^{(3π / 2) |t|}` without Stirling lower bounds,
   dominated by `|gaussianMellinTilde (σ + i t)| ≤ (e^{σ²} / |σ|) e^{-t²}`.
3. **Cauchy rectangle contour shift & arbitrary polynomial decay**: For every `σ ≥ 1/4` and `y > 0`,
   shifting `dualArchKernel4 r₂ y` from `Re(u) = 1/4` to `Re(u) = σ` proves the shifted integral
   representation and uniform rapid decay `‖dualArchKernel4 r₂ y‖ ≤ C_σ y^{-σ}`.
4. **Gaussian primary cutoff decay**: `0 ≤ gaussianCutoffF x ≤ 1` for all `x : ℝ`, and for every
   `N : ℕ` there exists `C_N > 0` such that `|gaussianCutoffF x| ≤ C_N x^{-N}` for all `x ≥ 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.GL4BeyondEndoscopy

open Filter MeasureTheory Set
open scoped BigOperators Classical Real Topology

noncomputable section

/-! ## 1. Entirety of `(quarticYunGamma r₂ s)⁻¹` and Holomorphicity on `{0 < Re(s)}` -/

/-- The reciprocal `s ↦ (quarticYunGamma r₂ s)⁻¹` is entire on `ℂ` for every `r₂ : ℕ`, so the
denominator `quarticYunGamma r₂ (1 - u)` of `dualArchKernel4` introduces zero poles anywhere on `ℂ`. -/
theorem differentiable_quarticYunGamma_inv (r₂ : ℕ) :
    Differentiable ℂ (fun s : ℂ => (quarticYunGamma r₂ s)⁻¹) := by
  have h0 : Differentiable ℂ (fun s : ℂ => (Complex.Gammaℝ s)⁻¹) :=
    Complex.differentiable_Gammaℝ_inv
  have h1 : Differentiable ℂ (fun s : ℂ => (Complex.Gammaℝ (s + 1))⁻¹) :=
    h0.comp (differentiable_id.add (differentiable_const 1))
  have heq : (fun s : ℂ => (quarticYunGamma r₂ s)⁻¹) =
      fun s : ℂ => ((Complex.Gammaℝ s)⁻¹) ^ (3 - r₂) *
        ((Complex.Gammaℝ (s + 1))⁻¹) ^ r₂ := by
    funext s
    unfold quarticYunGamma
    rw [mul_inv, inv_pow, inv_pow]
  rw [heq]
  exact (h0.pow (3 - r₂)).mul (h1.pow r₂)

/-- `Complex.Gammaℝ` is complex-differentiable at every `s : ℂ` with `0 < s.re`. -/
lemma differentiableAt_Gammaℝ_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlin1 : DifferentiableAt ℂ (fun z : ℂ => -z / 2) s :=
    (differentiableAt_id.neg).div_const 2
  have hlin2 : DifferentiableAt ℂ (fun z : ℂ => z / 2) s :=
    differentiableAt_id.div_const 2
  have hcpow : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s :=
    hlin1.const_cpow (Or.inl hpi_ne)
  have hno_pole : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m hm
    have hre : (s / 2).re = (-(m : ℂ)).re := congrArg Complex.re hm
    have hs2 : 0 < (s / 2).re := by
      rw [Complex.div_ofNat_re]; linarith
    have hm_re : (-(m : ℂ)).re = -(m : ℝ) := by simp
    rw [hm_re] at hre
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hgam : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma (s / 2) hno_pole).comp s hlin2
  exact hcpow.mul hgam

/-- `quarticYunGamma r₂` is non-vanishing at every `s : ℂ` with `0 < s.re`. -/
theorem quarticYunGamma_ne_zero_of_re_pos (r₂ : ℕ) {s : ℂ} (hs : 0 < s.re) :
    quarticYunGamma r₂ s ≠ 0 := by
  unfold quarticYunGamma
  have hs1 : 0 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]; linarith
  exact mul_ne_zero
    (pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos hs))
    (pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos hs1))

/-- `quarticYunGamma r₂` is complex-differentiable at every `s : ℂ` with `0 < s.re`. -/
theorem differentiableAt_quarticYunGamma_of_re_pos (r₂ : ℕ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (quarticYunGamma r₂) s := by
  unfold quarticYunGamma
  have hs1 : 0 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]; linarith
  have hd0 : DifferentiableAt ℂ Complex.Gammaℝ s := differentiableAt_Gammaℝ_of_re_pos hs
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gammaℝ (z + 1)) s :=
    (differentiableAt_Gammaℝ_of_re_pos hs1).comp s (differentiableAt_id.add (differentiableAt_const 1))
  exact (hd0.pow (3 - r₂)).mul (hd1.pow r₂)

/-! ## 2. Euler–Deligne Reflection Identity and Uniform Vertical Strip Bounds -/

/-- Exact Euler–Deligne reflection identity on `{0 < Re(u)}`:
`Γ_{Yun, r₂}(u) / Γ_{Yun, r₂}(1 - u) = (Γ_ℂ(u) cos(π u / 2))^{3 - r₂} (Γ_ℂ(u) sin(π u / 2))^{r₂}`. -/
theorem quarticYunGamma_ratio_eq_of_re_pos (r₂ : ℕ) {u : ℂ} (hu : 0 < u.re) :
    quarticYunGamma r₂ u / quarticYunGamma r₂ (1 - u) =
      (Complex.Gammaℂ u * Complex.cos ((Real.pi : ℂ) * u / 2)) ^ (3 - r₂) *
        (Complex.Gammaℂ u * Complex.sin ((Real.pi : ℂ) * u / 2)) ^ r₂ := by
  have hu_ne : ∀ n : ℕ, u ≠ -(n : ℂ) := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp at hre
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hgu0 : Complex.Gammaℝ u ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hu
  have hgu1 : Complex.Gammaℝ (u + 1) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; linarith)
  have href1 : Complex.Gammaℝ u / Complex.Gammaℝ (1 - u) =
      Complex.Gammaℂ u * Complex.cos ((Real.pi : ℂ) * u / 2) := by
    rw [div_eq_mul_inv, Complex.inv_Gammaℝ_one_sub hu_ne]
    calc Complex.Gammaℝ u * (Complex.Gammaℂ u * Complex.cos ((Real.pi : ℂ) * u / 2) *
          (Complex.Gammaℝ u)⁻¹)
        = (Complex.Gammaℂ u * Complex.cos ((Real.pi : ℂ) * u / 2)) *
            (Complex.Gammaℝ u * (Complex.Gammaℝ u)⁻¹) := by ring
      _ = Complex.Gammaℂ u * Complex.cos ((Real.pi : ℂ) * u / 2) := by
            rw [mul_inv_cancel₀ hgu0, mul_one]
  have href2 : Complex.Gammaℝ (u + 1) / Complex.Gammaℝ ((1 - u) + 1) =
      Complex.Gammaℂ u * Complex.sin ((Real.pi : ℂ) * u / 2) := by
    rw [show (1 - u) + 1 = 2 - u by ring, div_eq_mul_inv,
        Complex.inv_Gammaℝ_two_sub hu_ne]
    calc Complex.Gammaℝ (u + 1) * (Complex.Gammaℂ u * Complex.sin ((Real.pi : ℂ) * u / 2) *
          (Complex.Gammaℝ (u + 1))⁻¹)
        = (Complex.Gammaℂ u * Complex.sin ((Real.pi : ℂ) * u / 2)) *
            (Complex.Gammaℝ (u + 1) * (Complex.Gammaℝ (u + 1))⁻¹) := by ring
      _ = Complex.Gammaℂ u * Complex.sin ((Real.pi : ℂ) * u / 2) := by
            rw [mul_inv_cancel₀ hgu1, mul_one]
  unfold quarticYunGamma
  rw [← div_mul_div_comm, ← div_pow, ← div_pow, href1, href2]

/-- Triangle-inequality bound `‖Γ(u)‖ ≤ Γ(Re u)` on the right half-plane `0 < Re u`
(no Stirling asymptotic needed). -/
lemma norm_Gamma_le_Gamma_re {u : ℂ} (hu : 0 < u.re) :
    ‖Complex.Gamma u‖ ≤ Real.Gamma u.re := by
  rw [Complex.Gamma_eq_integral hu, Complex.GammaIntegral, Real.Gamma_eq_integral hu]
  have hInt : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (u.re - 1)) (Ioi 0) volume := by
    simpa only [sub_add_cancel] using Real.GammaIntegral_convergent hu
  have hInt_norm : IntegrableOn
      (fun x : ℝ => ‖((Real.exp (-x) : ℝ) : ℂ) * ((x : ℂ) ^ (u - 1))‖) (Ioi 0) volume := by
    refine hInt.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx' : 0 < x := mem_Ioi.mp hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_cpow_eq_rpow_re_of_pos hx', Complex.sub_re, Complex.one_re]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (setIntegral_mono_on hInt_norm hInt measurableSet_Ioi fun x hx => ?_).trans_eq rfl
  have hx' : 0 < x := mem_Ioi.mp hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos hx', Complex.sub_re, Complex.one_re]

/-- Vertical-line bound `‖Γ_ℂ(u)‖ ≤ 2 (2π)^{-Re u} Γ(Re u)` for `0 < Re u`. -/
lemma norm_Gammaℂ_le_of_re_pos {u : ℂ} (hu : 0 < u.re) :
    ‖Complex.Gammaℂ u‖ ≤ 2 * (2 * Real.pi) ^ (-u.re) * Real.Gamma u.re := by
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [Complex.Gammaℂ_def, norm_mul, norm_mul, hnorm2]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hcpow : ‖((2 : ℂ) * (Real.pi : ℂ)) ^ (-u)‖ = (2 * Real.pi) ^ (-u.re) := by
    rw [show ((2 : ℂ) * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, Complex.neg_re]
  rw [hcpow]
  exact mul_le_mul_of_nonneg_left (norm_Gamma_le_Gamma_re hu) (by positivity)

/-- Elementary exponential upper bound `‖cos z‖ ≤ exp |Im z|` for all `z : ℂ`. -/
lemma norm_cos_le_exp_abs_im (z : ℂ) :
    ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [Complex.cos, norm_div, hnorm2]
  have h1 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im]
    ring_nf
  have h2 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im]
    ring_nf
  have hle1 : Real.exp (-z.im) ≤ Real.exp |z.im| :=
    Real.exp_le_exp.mpr (neg_le_abs z.im)
  have hle2 : Real.exp z.im ≤ Real.exp |z.im| :=
    Real.exp_le_exp.mpr (le_abs_self z.im)
  calc ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ / 2
      ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ = (Real.exp (-z.im) + Real.exp z.im) / 2 := by rw [h1, h2]
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by linarith
    _ = Real.exp |z.im| := by ring

/-- Elementary exponential upper bound `‖sin z‖ ≤ exp |Im z|` for all `z : ℂ`. -/
lemma norm_sin_le_exp_abs_im (z : ℂ) :
    ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, hnorm2]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im]
    ring_nf
  have h2 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im]
    ring_nf
  have hle1 : Real.exp z.im ≤ Real.exp |z.im| :=
    Real.exp_le_exp.mpr (le_abs_self z.im)
  have hle2 : Real.exp (-z.im) ≤ Real.exp |z.im| :=
    Real.exp_le_exp.mpr (neg_le_abs z.im)
  calc ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2
      ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
    _ = (Real.exp z.im + Real.exp (-z.im)) / 2 := by rw [h1, h2]
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by linarith
    _ = Real.exp |z.im| := by ring

/-- Pointwise vertical bound on `Γ_{Yun, r₂}(u) / Γ_{Yun, r₂}(1 - u)` for `r₂ ≤ 3` and `0 < u.re`:
`‖Γ_{Yun, r₂}(u) / Γ_{Yun, r₂}(1 - u)‖ ≤ (2 (2π)^{-Re u} Γ(Re u))^3 exp((3π / 2) |Im u|)`. -/
theorem norm_quarticYunGamma_ratio_le_of_re_pos (r₂ : ℕ) (hr₂ : r₂ ≤ 3)
    {u : ℂ} (hu : 0 < u.re) :
    ‖quarticYunGamma r₂ u / quarticYunGamma r₂ (1 - u)‖ ≤
      (2 * (2 * Real.pi) ^ (-u.re) * Real.Gamma u.re) ^ 3 *
        Real.exp ((3 * Real.pi / 2) * |u.im|) := by
  rw [quarticYunGamma_ratio_eq_of_re_pos r₂ hu, norm_mul, norm_pow, norm_pow, norm_mul, norm_mul]
  let G : ℝ := 2 * (2 * Real.pi) ^ (-u.re) * Real.Gamma u.re
  let E : ℝ := Real.exp ((Real.pi / 2) * |u.im|)
  have hG_nn : 0 ≤ G := by
    dsimp [G]
    have hgam_pos : 0 < Real.Gamma u.re := Real.Gamma_pos_of_pos hu
    positivity
  have hE_nn : 0 ≤ E := Real.exp_nonneg _
  have him_eq : |((Real.pi : ℂ) * u / 2).im| = (Real.pi / 2) * |u.im| := by
    have h1 : ((Real.pi : ℂ) * u / 2).im = (Real.pi / 2) * u.im := by
      rw [Complex.div_ofNat_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h1, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
  have hcos : ‖Complex.cos ((Real.pi : ℂ) * u / 2)‖ ≤ E := by
    dsimp [E]; rw [← him_eq]; exact norm_cos_le_exp_abs_im _
  have hsin : ‖Complex.sin ((Real.pi : ℂ) * u / 2)‖ ≤ E := by
    dsimp [E]; rw [← him_eq]; exact norm_sin_le_exp_abs_im _
  have hf1 : ‖Complex.Gammaℂ u‖ * ‖Complex.cos ((Real.pi : ℂ) * u / 2)‖ ≤ G * E :=
    mul_le_mul (norm_Gammaℂ_le_of_re_pos hu) hcos (norm_nonneg _) hG_nn
  have hf2 : ‖Complex.Gammaℂ u‖ * ‖Complex.sin ((Real.pi : ℂ) * u / 2)‖ ≤ G * E :=
    mul_le_mul (norm_Gammaℂ_le_of_re_pos hu) hsin (norm_nonneg _) hG_nn
  have hpow1 : (‖Complex.Gammaℂ u‖ * ‖Complex.cos ((Real.pi : ℂ) * u / 2)‖) ^ (3 - r₂) ≤
      (G * E) ^ (3 - r₂) :=
    pow_le_pow_left₀ (by positivity) hf1 (3 - r₂)
  have hpow2 : (‖Complex.Gammaℂ u‖ * ‖Complex.sin ((Real.pi : ℂ) * u / 2)‖) ^ r₂ ≤
      (G * E) ^ r₂ :=
    pow_le_pow_left₀ (by positivity) hf2 r₂
  calc (‖Complex.Gammaℂ u‖ * ‖Complex.cos ((Real.pi : ℂ) * u / 2)‖) ^ (3 - r₂) *
        (‖Complex.Gammaℂ u‖ * ‖Complex.sin ((Real.pi : ℂ) * u / 2)‖) ^ r₂
      ≤ (G * E) ^ (3 - r₂) * (G * E) ^ r₂ :=
        mul_le_mul hpow1 hpow2 (by positivity) (pow_nonneg (mul_nonneg hG_nn hE_nn) _)
    _ = (G * E) ^ ((3 - r₂) + r₂) := (pow_add (G * E) (3 - r₂) r₂).symm
    _ = G ^ 3 * E ^ 3 := by rw [Nat.sub_add_cancel hr₂, mul_pow]
    _ = G ^ 3 * Real.exp ((3 * Real.pi / 2) * |u.im|) := by
        congr 1
        dsimp [E]
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring

/-- Super-exponential Gaussian vertical decay `‖gaussianMellinTilde u‖ ≤ (exp((Re u)²) / |Re u|) exp(-(Im u)²)`
whenever `Re u ≠ 0`. -/
theorem norm_gaussianMellinTilde_le {u : ℂ} (hu : u.re ≠ 0) :
    ‖gaussianMellinTilde u‖ ≤
      (Real.exp (u.re ^ 2) / |u.re|) * Real.exp (-(u.im ^ 2)) := by
  unfold gaussianMellinTilde
  rw [norm_div, Complex.norm_exp]
  have hre : (u ^ 2).re = u.re ^ 2 - u.im ^ 2 := by
    rw [sq, Complex.mul_re]; ring
  rw [hre, sub_eq_add_neg, Real.exp_add]
  have hre_le_norm : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
  have habs_pos : 0 < |u.re| := abs_pos.mpr hu
  calc (Real.exp (u.re ^ 2) * Real.exp (-(u.im ^ 2))) / ‖u‖
      ≤ (Real.exp (u.re ^ 2) * Real.exp (-(u.im ^ 2))) / |u.re| :=
        div_le_div_of_nonneg_left (by positivity) habs_pos hre_le_norm
    _ = (Real.exp (u.re ^ 2) / |u.re|) * Real.exp (-(u.im ^ 2)) := by ring

/-! ## 3. Holomorphic Mellin Integrand, Cauchy Rectangle Shift, and Rapid Decay of `dualArchKernel4` -/

/-- Complex Mellin–Barnes integrand of `dualArchKernel4 r₂ y` at complex parameter `u : ℂ`. -/
def dualArchComplexIntegrand4 (r₂ : ℕ) (y : ℝ) (u : ℂ) : ℂ :=
  (quarticYunGamma r₂ u / quarticYunGamma r₂ (1 - u)) *
    ((y : ℂ) ^ (-u)) *
    gaussianMellinTilde u

private lemma differentiableAt_dualArchComplexIntegrand4 (r₂ : ℕ) {y : ℝ} (hy : 0 < y)
    {u : ℂ} (hu : 0 < u.re) :
    DifferentiableAt ℂ (dualArchComplexIntegrand4 r₂ y) u := by
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hu_ne : u ≠ 0 := fun h0 => by simp [h0] at hu
  have hd_num : DifferentiableAt ℂ (quarticYunGamma r₂) u :=
    differentiableAt_quarticYunGamma_of_re_pos r₂ hu
  have hd_den_inv : DifferentiableAt ℂ (fun z : ℂ => (quarticYunGamma r₂ (1 - z))⁻¹) u :=
    ((differentiable_quarticYunGamma_inv r₂).comp
      ((differentiable_const (1 : ℂ)).sub differentiable_id)).differentiableAt
  have hd_cpow : DifferentiableAt ℂ (fun z : ℂ => (y : ℂ) ^ (-z)) u :=
    (differentiableAt_id.neg).const_cpow (Or.inl hy_ne)
  have hd_tilde : DifferentiableAt ℂ gaussianMellinTilde u := by
    unfold gaussianMellinTilde
    exact ((differentiableAt_id.pow 2).cexp).div differentiableAt_id hu_ne
  have heq : dualArchComplexIntegrand4 r₂ y =
      fun z : ℂ => (quarticYunGamma r₂ z * (quarticYunGamma r₂ (1 - z))⁻¹) *
        ((y : ℂ) ^ (-z)) * gaussianMellinTilde z := by
    funext z
    unfold dualArchComplexIntegrand4
    rw [div_eq_mul_inv]
  rw [heq]
  exact ((hd_num.mul hd_den_inv).mul hd_cpow).mul hd_tilde

private lemma exp_linear_sub_sq_le (t : ℝ) :
    Real.exp ((3 * Real.pi / 2) * |t| - t ^ 2) ≤
      Real.exp (9 * Real.pi ^ 2 / 8) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ (|t| - 3 * Real.pi / 2) ^ 2 := sq_nonneg _
  have habs : |t| ^ 2 = t ^ 2 := sq_abs t
  nlinarith

private lemma norm_dualArchComplexIntegrand4_le (r₂ : ℕ) (hr₂ : r₂ ≤ 3)
    {y : ℝ} (hy : 0 < y) {u : ℂ} (hu : 0 < u.re) :
    ‖dualArchComplexIntegrand4 r₂ y u‖ ≤
      ((2 * (2 * Real.pi) ^ (-u.re) * Real.Gamma u.re) ^ 3 *
        (Real.exp (u.re ^ 2) / u.re) *
        Real.exp (9 * Real.pi ^ 2 / 8)) *
      (y ^ (-u.re)) *
      Real.exp (-(1 / 2 : ℝ) * u.im ^ 2) := by
  unfold dualArchComplexIntegrand4
  rw [norm_mul, norm_mul]
  have h1 := norm_quarticYunGamma_ratio_le_of_re_pos r₂ hr₂ hu
  have h2 : ‖(y : ℂ) ^ (-u)‖ = y ^ (-u.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.neg_re]
  have h3 := norm_gaussianMellinTilde_le hu.ne'
  rw [abs_of_pos hu] at h3
  rw [h2]
  have hy_pos : 0 < y ^ (-u.re) := Real.rpow_pos_of_pos hy _
  have hgam_pos : 0 < Real.Gamma u.re := Real.Gamma_pos_of_pos hu
  have h13 :
      ‖quarticYunGamma r₂ u / quarticYunGamma r₂ (1 - u)‖ * ‖gaussianMellinTilde u‖ ≤
        ((2 * (2 * Real.pi) ^ (-u.re) * Real.Gamma u.re) ^ 3 *
          (Real.exp (u.re ^ 2) / u.re)) *
        Real.exp ((3 * Real.pi / 2) * |u.im| - u.im ^ 2) := by
    calc ‖quarticYunGamma r₂ u / quarticYunGamma r₂ (1 - u)‖ * ‖gaussianMellinTilde u‖
        ≤ ((2 * (2 * Real.pi) ^ (-u.re) * Real.Gamma u.re) ^ 3 *
            Real.exp ((3 * Real.pi / 2) * |u.im|)) *
          ((Real.exp (u.re ^ 2) / u.re) * Real.exp (-(u.im ^ 2))) :=
          mul_le_mul h1 h3 (norm_nonneg _) (by positivity)
      _ = ((2 * (2 * Real.pi) ^ (-u.re) * Real.Gamma u.re) ^ 3 *
            (Real.exp (u.re ^ 2) / u.re)) *
          (Real.exp ((3 * Real.pi / 2) * |u.im|) * Real.exp (-(u.im ^ 2))) := by ring
      _ = ((2 * (2 * Real.pi) ^ (-u.re) * Real.Gamma u.re) ^ 3 *
            (Real.exp (u.re ^ 2) / u.re)) *
          Real.exp ((3 * Real.pi / 2) * |u.im| - u.im ^ 2) := by
          rw [sub_eq_add_neg, Real.exp_add]
  calc ‖quarticYunGamma r₂ u / quarticYunGamma r₂ (1 - u)‖ * y ^ (-u.re) *
        ‖gaussianMellinTilde u‖
      = (‖quarticYunGamma r₂ u / quarticYunGamma r₂ (1 - u)‖ * ‖gaussianMellinTilde u‖) *
        y ^ (-u.re) := by ring
    _ ≤ (((2 * (2 * Real.pi) ^ (-u.re) * Real.Gamma u.re) ^ 3 *
          (Real.exp (u.re ^ 2) / u.re)) *
          Real.exp ((3 * Real.pi / 2) * |u.im| - u.im ^ 2)) * y ^ (-u.re) :=
        mul_le_mul_of_nonneg_right h13 hy_pos.le
    _ ≤ (((2 * (2 * Real.pi) ^ (-u.re) * Real.Gamma u.re) ^ 3 *
          (Real.exp (u.re ^ 2) / u.re)) *
          (Real.exp (9 * Real.pi ^ 2 / 8) * Real.exp (-(1 / 2 : ℝ) * u.im ^ 2))) *
          y ^ (-u.re) := by
        refine mul_le_mul_of_nonneg_right ?_ hy_pos.le
        exact mul_le_mul_of_nonneg_left (exp_linear_sub_sq_le u.im) (by positivity)
    _ = ((2 * (2 * Real.pi) ^ (-u.re) * Real.Gamma u.re) ^ 3 *
          (Real.exp (u.re ^ 2) / u.re) *
          Real.exp (9 * Real.pi ^ 2 / 8)) *
        (y ^ (-u.re)) *
        Real.exp (-(1 / 2 : ℝ) * u.im ^ 2) := by ring

/-- On every vertical line `u = σ + i t` with `σ > 0`, the Mellin–Barnes integrand of
`dualArchKernel4 r₂ y` (`r₂ ≤ 3`, `y > 0`) is Bochner integrable over `t ∈ ℝ`. -/
theorem integrable_dualArchVertical4 (r₂ : ℕ) (hr₂ : r₂ ≤ 3)
    {y : ℝ} (hy : 0 < y) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun t : ℝ =>
      dualArchComplexIntegrand4 r₂ y ((σ : ℂ) + Complex.I * (t : ℂ))) volume := by
  let Kσ : ℝ :=
    ((2 * (2 * Real.pi) ^ (-σ) * Real.Gamma σ) ^ 3 *
      (Real.exp (σ ^ 2) / σ) *
      Real.exp (9 * Real.pi ^ 2 / 8)) * (y ^ (-σ))
  have hdom : Integrable (fun t : ℝ => Kσ * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul Kσ
  have hcont : Continuous (fun t : ℝ =>
      dualArchComplexIntegrand4 r₂ y ((σ : ℂ) + Complex.I * (t : ℂ))) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hlin : DifferentiableAt ℂ (fun z : ℂ => (σ : ℂ) + Complex.I * z) (t : ℂ) :=
      (differentiableAt_const _).add (differentiableAt_id.const_mul Complex.I)
    have hre : 0 < ((σ : ℂ) + Complex.I * (t : ℂ)).re := by
      simp [hσ]
    have hdiff := (differentiableAt_dualArchComplexIntegrand4 r₂ hy hre).comp (t : ℂ) hlin
    exact hdiff.continuousAt.comp Complex.continuous_ofReal.continuousAt
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have hre : ((σ : ℂ) + Complex.I * (t : ℂ)).re = σ := by simp
  have him : ((σ : ℂ) + Complex.I * (t : ℂ)).im = t := by simp
  have hre_pos : 0 < ((σ : ℂ) + Complex.I * (t : ℂ)).re := by rw [hre]; exact hσ
  have hb := norm_dualArchComplexIntegrand4_le r₂ hr₂ hy hre_pos
  simpa only [Kσ, hre, him] using hb

/-- **Cauchy rectangle contour shift for `dualArchKernel4 r₂ y`**:
For every `r₂ ≤ 3`, `y > 0`, and shifted abscissa `σ ≥ 1/4`, `dualArchKernel4 r₂ y` equals the
vertical Mellin–Barnes integral along `Re(u) = σ`. -/
theorem dualArchKernel4_eq_shifted (r₂ : ℕ) (hr₂ : r₂ ≤ 3)
    {y : ℝ} (hy : 0 < y) {σ : ℝ} (hσ : (1 : ℝ) / 4 ≤ σ) :
    dualArchKernel4 r₂ y =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, dualArchComplexIntegrand4 r₂ y ((σ : ℂ) + Complex.I * (t : ℂ)) := by
  have hσ_pos : 0 < σ := by linarith
  have hquarter_pos : (0 : ℝ) < (1 : ℝ) / 4 := by norm_num
  -- Rewrite `dualArchKernel4 r₂ y` at `Re(u) = 1/4` in terms of `dualArchComplexIntegrand4`
  have horig : dualArchKernel4 r₂ y =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ,
          dualArchComplexIntegrand4 r₂ y ((((1 : ℝ) / 4 : ℝ) : ℂ) + Complex.I * (t : ℂ)) := by
    unfold dualArchKernel4 dualArchComplexIntegrand4
    rw [ite_eq_left hy]
    congr 2
    funext t
    have h1 : (((3 : ℝ) / 4 : ℂ) - Complex.I * (t : ℂ)) =
        1 - ((((1 : ℝ) / 4 : ℝ) : ℂ) + Complex.I * (t : ℂ)) := by
      push_cast; ring
    have h2 : ((((1 : ℝ) / 4 : ℝ) : ℂ) + Complex.I * (t : ℂ)) =
        (((1 : ℝ) / 4 : ℂ) + Complex.I * (t : ℂ)) := by
      push_cast; rfl
    rw [h1, h2]
  rw [horig]
  congr 1
  -- Show the two vertical integrals at `1/4` and `σ` are equal via `[-T, T]` Cauchy rectangles
  let F := dualArchComplexIntegrand4 r₂ y
  have hV1 : Tendsto (fun T : ℝ => ∫ t : ℝ in (-T)..T, F ((((1 : ℝ) / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 (∫ t : ℝ, F ((((1 : ℝ) / 4 : ℝ) : ℂ) + Complex.I * (t : ℂ)))) := by
    have heq : (fun t : ℝ => F ((((1 : ℝ) / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        (fun t : ℝ => F ((((1 : ℝ) / 4 : ℝ) : ℂ) + Complex.I * (t : ℂ))) := by
      funext t; rw [mul_comm (t : ℂ) Complex.I]
    simp_rw [heq]
    exact intervalIntegral_tendsto_integral
      (integrable_dualArchVertical4 r₂ hr₂ hy hquarter_pos)
      tendsto_neg_atTop_atBot tendsto_id
  have hV2 : Tendsto (fun T : ℝ => ∫ t : ℝ in (-T)..T, F ((σ : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 (∫ t : ℝ, F ((σ : ℂ) + Complex.I * (t : ℂ)))) := by
    have heq : (fun t : ℝ => F ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        (fun t : ℝ => F ((σ : ℂ) + Complex.I * (t : ℂ))) := by
      funext t; rw [mul_comm (t : ℂ) Complex.I]
    simp_rw [heq]
    exact intervalIntegral_tendsto_integral
      (integrable_dualArchVertical4 r₂ hr₂ hy hσ_pos)
      tendsto_neg_atTop_atBot tendsto_id
  -- Uniform continuous upper bound on the compact horizontal segment `x ∈ [1/4, σ]`
  let B_horiz : ℝ → ℝ := fun x =>
    ((2 * (2 * Real.pi) ^ (-x) * Real.Gamma x) ^ 3 *
      (Real.exp (x ^ 2) / x) *
      Real.exp (9 * Real.pi ^ 2 / 8)) * (y ^ (-x))
  have hB_cont : ContinuousOn B_horiz (Icc ((1 : ℝ) / 4) σ) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hquarter_pos hx.1
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have h_rpow_cont (c : ℝ) (hc : 0 < c) : ContinuousAt (fun t : ℝ => c ^ (-t)) x := by
      have heq_c : (fun t : ℝ => c ^ (-t)) = fun t : ℝ => Real.exp (Real.log c * (-t)) :=
        funext fun t => Real.rpow_def_of_pos hc (-t)
      rw [heq_c]
      exact Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id.neg)
    have hc1 : ContinuousAt (fun t : ℝ => (2 * Real.pi) ^ (-t)) x := h_rpow_cont _ h2pi_pos
    have hc2 : ContinuousAt Real.Gamma x := by
      refine (Real.differentiableAt_Gamma fun m => ?_).continuousAt
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hc3 : ContinuousAt (fun t : ℝ => Real.exp (t ^ 2) / t) x :=
      ((Real.continuous_exp.continuousAt.comp (continuousAt_id.pow 2)).div continuousAt_id hx_pos.ne')
    have hc4 : ContinuousAt (fun t : ℝ => y ^ (-t)) x := h_rpow_cont y hy
    exact (((((continuousAt_const.mul hc1).mul hc2).pow 3).mul hc3).mul continuousAt_const |>.mul hc4).continuousWithinAt
  have hIcc_nonempty : (Icc ((1 : ℝ) / 4) σ).Nonempty := nonempty_Icc.mpr hσ
  obtain ⟨x_max, _, hx_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_nonempty hB_cont
  let M₀ : ℝ := max (B_horiz x_max) 0
  have hHoriz_tendsto (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
      Tendsto (fun T : ℝ => ∫ x : ℝ in ((1 : ℝ) / 4)..σ, F ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hzero : Tendsto (fun T : ℝ => (M₀ * |σ - (1 : ℝ) / 4|) * Real.exp (-(1 / 2 : ℝ) * T ^ 2))
        atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun T : ℝ => Real.exp (-(1 / 2 : ℝ) * T ^ 2)) atTop (𝓝 0) := by
        have hneg : Tendsto (fun T : ℝ => (1 / 2 : ℝ) * T ^ 2) atTop atTop :=
          Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by norm_num))
        refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hneg)).congr fun T => ?_
        dsimp only [Function.comp]
        rw [neg_mul]
      simpa using hexp0.const_mul (M₀ * |σ - (1 : ℝ) / 4|)
    refine squeeze_zero_norm' (Filter.Eventually.of_forall fun T => ?_) hzero
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hbound_pt : ∀ x ∈ uIoc ((1 : ℝ) / 4) σ,
        ‖F ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
          M₀ * Real.exp (-(1 / 2 : ℝ) * T ^ 2) := by
      intro x hx
      rw [uIoc_of_le hσ] at hx
      have hx_Icc : x ∈ Icc ((1 : ℝ) / 4) σ := Ioc_subset_Icc_self hx
      have hx_pos : 0 < x := lt_of_lt_of_le hquarter_pos hx_Icc.1
      have hre : ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I).re = x := by simp
      have him : ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I).im = sgn * T := by simp
      have hre_pos : 0 < ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I).re := by
        rw [hre]; exact hx_pos
      have hb := norm_dualArchComplexIntegrand4_le r₂ hr₂ hy hre_pos
      have him_sq : ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I).im ^ 2 = T ^ 2 := by
        rw [him, mul_pow, hsgn, one_mul]
      rw [hre, him_sq] at hb
      have hBx : B_horiz x ≤ M₀ := (hx_max hx_Icc).trans (le_max_left _ _)
      calc ‖F ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖
          ≤ B_horiz x * Real.exp (-(1 / 2 : ℝ) * T ^ 2) := by
            simpa only [B_horiz, mul_assoc] using hb
        _ ≤ M₀ * Real.exp (-(1 / 2 : ℝ) * T ^ 2) :=
            mul_le_mul_of_nonneg_right hBx (Real.exp_nonneg _)
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hbound_pt
    calc ‖∫ x : ℝ in ((1 : ℝ) / 4)..σ, F ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖
        ≤ (M₀ * Real.exp (-(1 / 2 : ℝ) * T ^ 2)) * |σ - (1 : ℝ) / 4| := hnorm_int
      _ = (M₀ * |σ - (1 : ℝ) / 4|) * Real.exp (-(1 / 2 : ℝ) * T ^ 2) := by ring
  -- Apply `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` on `[1/4, σ] × [-T, T]`
  have hRect : ∀ T : ℝ, 0 < T →
      (∫ t : ℝ in (-T)..T, F ((σ : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t : ℝ in (-T)..T, F ((((1 : ℝ) / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      Complex.I⁻¹ *
        ((∫ x : ℝ in ((1 : ℝ) / 4)..σ, F ((x : ℂ) + ((1 * T : ℝ) : ℂ) * Complex.I)) -
         (∫ x : ℝ in ((1 : ℝ) / 4)..σ, F ((x : ℂ) + (((-1) * T : ℝ) : ℂ) * Complex.I))) := by
    intro T _hT
    let z₀ : ℂ := (((1 : ℝ) / 4 : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
    let w₀ : ℂ := (σ : ℂ) + (T : ℂ) * Complex.I
    have hz_re : z₀.re = (1 : ℝ) / 4 := by simp [z₀]
    have hz_im : z₀.im = -T := by simp [z₀]
    have hw_re : w₀.re = σ := by simp [w₀]
    have hw_im : w₀.im = T := by simp [w₀]
    have hDiff : DifferentiableOn ℂ F (uIcc z₀.re w₀.re ×ℂ uIcc z₀.im w₀.im) := by
      intro u hu
      have hu_re_mem : u.re ∈ uIcc z₀.re w₀.re := hu.1
      rw [hz_re, hw_re, uIcc_of_le hσ] at hu_re_mem
      have hu_pos : 0 < u.re := lt_of_lt_of_le hquarter_pos hu_re_mem.1
      exact (differentiableAt_dualArchComplexIntegrand4 r₂ hy hu_pos).differentiableWithinAt
    have hC := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z₀ w₀ hDiff
    rw [hz_re, hz_im, hw_re, hw_im] at hC
    simp only [smul_eq_mul, one_mul, neg_one_mul] at hC ⊢
    have hlin : Complex.I *
        ((∫ t : ℝ in (-T)..T, F ((σ : ℂ) + (t : ℂ) * Complex.I)) -
         (∫ t : ℝ in (-T)..T, F ((((1 : ℝ) / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) =
        (∫ x : ℝ in ((1 : ℝ) / 4)..σ, F ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)) -
        (∫ x : ℝ in ((1 : ℝ) / 4)..σ, F ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) := by
      linear_combination hC
    rw [← hlin, inv_mul_cancel_left₀ Complex.I_ne_zero]
  have hDiff_tendsto_zero :
      Tendsto (fun T : ℝ =>
        (∫ t : ℝ in (-T)..T, F ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t : ℝ in (-T)..T, F ((((1 : ℝ) / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
        atTop (𝓝 0) := by
    have hR : Tendsto (fun T : ℝ =>
        Complex.I⁻¹ *
          ((∫ x : ℝ in ((1 : ℝ) / 4)..σ, F ((x : ℂ) + ((1 * T : ℝ) : ℂ) * Complex.I)) -
           (∫ x : ℝ in ((1 : ℝ) / 4)..σ, F ((x : ℂ) + (((-1) * T : ℝ) : ℂ) * Complex.I))))
        atTop (𝓝 0) := by
      simpa using ((hHoriz_tendsto 1 (by norm_num)).sub
        (hHoriz_tendsto (-1) (by norm_num))).const_mul Complex.I⁻¹
    refine hR.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with T hT
    exact (hRect T hT).symm
  have hSub_lim := hV2.sub hV1
  have hZero_eq := tendsto_nhds_unique hDiff_tendsto_zero hSub_lim
  exact (sub_eq_zero.mp hZero_eq.symm).symm

/-- **Uniform rapid polynomial decay of `dualArchKernel4 r₂ y`**:
For every `r₂ ≤ 3` and `σ ≥ 1/4`, there exists `C > 0` independent of `y` such that
`‖dualArchKernel4 r₂ y‖ ≤ C * y ^ (-σ)` for all `y > 0`. -/
theorem exists_dualArchKernel4_decay_of_ge_quarter (r₂ : ℕ) (hr₂ : r₂ ≤ 3)
    {σ : ℝ} (hσ : (1 : ℝ) / 4 ≤ σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y → ‖dualArchKernel4 r₂ y‖ ≤ C * y ^ (-σ) := by
  have hσ_pos : 0 < σ := by linarith
  let Aσ : ℝ :=
    (2 * Real.pi)⁻¹ *
      (((2 * (2 * Real.pi) ^ (-σ) * Real.Gamma σ) ^ 3 *
        (Real.exp (σ ^ 2) / σ) *
        Real.exp (9 * Real.pi ^ 2 / 8)) *
        (∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2)))
  have hgauss_pos : 0 < ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    rw [integral_gaussian (1 / 2 : ℝ)]
    positivity
  have hgam_pos : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ_pos
  have hAσ_pos : 0 < Aσ := by
    dsimp [Aσ]; positivity
  refine ⟨Aσ, hAσ_pos, fun y hy => ?_⟩
  rw [dualArchKernel4_eq_shifted r₂ hr₂ hy hσ, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  have hdom : Integrable (fun t : ℝ =>
      (((2 * (2 * Real.pi) ^ (-σ) * Real.Gamma σ) ^ 3 *
        (Real.exp (σ ^ 2) / σ) *
        Real.exp (9 * Real.pi ^ 2 / 8)) * (y ^ (-σ))) *
        Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have hInt_norm :
      ‖∫ t : ℝ, dualArchComplexIntegrand4 r₂ y ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
        (((2 * (2 * Real.pi) ^ (-σ) * Real.Gamma σ) ^ 3 *
          (Real.exp (σ ^ 2) / σ) *
          Real.exp (9 * Real.pi ^ 2 / 8)) * (y ^ (-σ))) *
          (∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
    calc ‖∫ t : ℝ, dualArchComplexIntegrand4 r₂ y ((σ : ℂ) + Complex.I * (t : ℂ))‖
        ≤ ∫ t : ℝ, ‖dualArchComplexIntegrand4 r₂ y ((σ : ℂ) + Complex.I * (t : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ,
            (((2 * (2 * Real.pi) ^ (-σ) * Real.Gamma σ) ^ 3 *
              (Real.exp (σ ^ 2) / σ) *
              Real.exp (9 * Real.pi ^ 2 / 8)) * (y ^ (-σ))) *
              Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
          refine integral_mono
            (integrable_dualArchVertical4 r₂ hr₂ hy hσ_pos).norm hdom fun t => ?_
          have hre : ((σ : ℂ) + Complex.I * (t : ℂ)).re = σ := by simp
          have him : ((σ : ℂ) + Complex.I * (t : ℂ)).im = t := by simp
          have hre_pos : 0 < ((σ : ℂ) + Complex.I * (t : ℂ)).re := by rw [hre]; exact hσ_pos
          simpa only [hre, him] using norm_dualArchComplexIntegrand4_le r₂ hr₂ hy hre_pos
      _ = (((2 * (2 * Real.pi) ^ (-σ) * Real.Gamma σ) ^ 3 *
            (Real.exp (σ ^ 2) / σ) *
            Real.exp (9 * Real.pi ^ 2 / 8)) * (y ^ (-σ))) *
            (∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := integral_const_mul _ _
  calc (2 * Real.pi)⁻¹ *
        ‖∫ t : ℝ, dualArchComplexIntegrand4 r₂ y ((σ : ℂ) + Complex.I * (t : ℂ))‖
      ≤ (2 * Real.pi)⁻¹ *
          ((((2 * (2 * Real.pi) ^ (-σ) * Real.Gamma σ) ^ 3 *
            (Real.exp (σ ^ 2) / σ) *
            Real.exp (9 * Real.pi ^ 2 / 8)) * (y ^ (-σ))) *
            (∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2))) :=
        mul_le_mul_of_nonneg_left hInt_norm (by positivity)
    _ = Aσ * y ^ (-σ) := by dsimp [Aσ]; ring

/-- Arbitrary-order polynomial rapid decay of `dualArchKernel4 r₂ y` (`O_N(y^{-(N + 1/4)})` for
all `y > 0` and every `N : ℕ`). -/
theorem exists_dualArchKernel4_rapid_decay (r₂ : ℕ) (hr₂ : r₂ ≤ 3) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y →
      ‖dualArchKernel4 r₂ y‖ ≤ C * y ^ (-((N : ℝ) + (1 : ℝ) / 4)) :=
  exists_dualArchKernel4_decay_of_ge_quarter r₂ hr₂ (by
    have hnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith)

/-! ## 4. Uniform Bounds and Super-Polynomial Rapid Decay of `gaussianCutoffF` -/

/-- `0 ≤ gaussianCutoffF x ≤ 1` for every `x : ℝ`. -/
theorem gaussianCutoffF_nonneg_and_le_one (x : ℝ) :
    0 ≤ gaussianCutoffF x ∧ gaussianCutoffF x ≤ 1 := by
  unfold gaussianCutoffF
  split_ifs with hx
  · have hInt_all : Integrable (fun w : ℝ => Real.exp (-(w ^ 2))) volume := by
      simpa only [neg_one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    have hgauss1 : (∫ w : ℝ, Real.exp (-(w ^ 2))) = Real.sqrt Real.pi := by
      have h := integral_gaussian (1 : ℝ)
      simpa only [neg_one_mul, div_one] using h
    have hnn : 0 ≤ ∫ w in Ioi (Real.log x / 2), Real.exp (-(w ^ 2)) :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le
    have hle : (∫ w in Ioi (Real.log x / 2), Real.exp (-(w ^ 2))) ≤ Real.sqrt Real.pi := by
      rw [← hgauss1]
      exact setIntegral_le_integral hInt_all (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    refine ⟨mul_nonneg (by positivity) hnn, ?_⟩
    calc (Real.sqrt Real.pi)⁻¹ * ∫ w in Ioi (Real.log x / 2), Real.exp (-(w ^ 2))
        ≤ (Real.sqrt Real.pi)⁻¹ * Real.sqrt Real.pi :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  · exact ⟨le_rfl, zero_le_one⟩

/-- Super-polynomial rapid decay of `gaussianCutoffF x` as `x → +∞`:
for every `N : ℕ`, there exists `C > 0` such that `|gaussianCutoffF x| ≤ C * x ^ (-N)` for all `x ≥ 1`. -/
theorem exists_gaussianCutoffF_rapid_decay (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → |gaussianCutoffF x| ≤ C * x ^ (-(N : ℝ)) := by
  let C : ℝ := Real.sqrt 2 * Real.exp (2 * (N : ℝ) ^ 2)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun x hx => ?_⟩
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  obtain ⟨hF_nn, _⟩ := gaussianCutoffF_nonneg_and_le_one x
  rw [abs_of_nonneg hF_nn]
  unfold gaussianCutoffF
  rw [ite_eq_left hx_pos]
  let L : ℝ := Real.log x / 2
  have hL_nn : 0 ≤ L := div_nonneg (Real.log_nonneg hx) (by norm_num)
  have hdom : Integrable (fun w : ℝ => Real.exp (-(1 / 2 : ℝ) * L ^ 2) * Real.exp (-(1 / 2 : ℝ) * w ^ 2))
      volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have hInt1 : IntegrableOn (fun w : ℝ => Real.exp (-(w ^ 2))) (Ioi L) volume := by
    have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    simpa only [neg_one_mul] using h.integrableOn
  have hpt : ∀ w ∈ Ioi L,
      Real.exp (-(w ^ 2)) ≤ Real.exp (-(1 / 2 : ℝ) * L ^ 2) * Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by
    intro w hw
    have hw_gt : L < w := mem_Ioi.mp hw
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hint_le :
      (∫ w in Ioi L, Real.exp (-(w ^ 2))) ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ 2) * (Real.sqrt (2 * Real.pi)) := by
    calc (∫ w in Ioi L, Real.exp (-(w ^ 2)))
        ≤ ∫ w in Ioi L, Real.exp (-(1 / 2 : ℝ) * L ^ 2) * Real.exp (-(1 / 2 : ℝ) * w ^ 2) :=
          setIntegral_mono_on hInt1 hdom.integrableOn measurableSet_Ioi hpt
      _ ≤ ∫ w : ℝ, Real.exp (-(1 / 2 : ℝ) * L ^ 2) * Real.exp (-(1 / 2 : ℝ) * w ^ 2) :=
          setIntegral_le_integral hdom (Filter.Eventually.of_forall fun _ => by positivity)
      _ = Real.exp (-(1 / 2 : ℝ) * L ^ 2) * ∫ w : ℝ, Real.exp (-(1 / 2 : ℝ) * w ^ 2) :=
          integral_const_mul _ _
      _ = Real.exp (-(1 / 2 : ℝ) * L ^ 2) * Real.sqrt (2 * Real.pi) := by
          rw [integral_gaussian (1 / 2 : ℝ)]
          congr 2; ring
  have hsqrt_ratio : (Real.sqrt Real.pi)⁻¹ * Real.sqrt (2 * Real.pi) = Real.sqrt 2 := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (Real.sqrt 2), ← mul_assoc,
        inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos), one_mul]
  have hexp_log : Real.exp (-(1 / 2 : ℝ) * L ^ 2) ≤ Real.exp (2 * (N : ℝ) ^ 2) * x ^ (-(N : ℝ)) := by
    rw [Real.rpow_def_of_pos hx_pos, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [L]
    have hsq : 0 ≤ (Real.log x - 4 * (N : ℝ)) ^ 2 := sq_nonneg _
    nlinarith
  calc (Real.sqrt Real.pi)⁻¹ * ∫ w in Ioi L, Real.exp (-(w ^ 2))
      ≤ (Real.sqrt Real.pi)⁻¹ * (Real.exp (-(1 / 2 : ℝ) * L ^ 2) * Real.sqrt (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = Real.sqrt 2 * Real.exp (-(1 / 2 : ℝ) * L ^ 2) := by
        calc (Real.sqrt Real.pi)⁻¹ * (Real.exp (-(1 / 2 : ℝ) * L ^ 2) * Real.sqrt (2 * Real.pi))
            = ((Real.sqrt Real.pi)⁻¹ * Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * L ^ 2) := by ring
          _ = Real.sqrt 2 * Real.exp (-(1 / 2 : ℝ) * L ^ 2) := by rw [hsqrt_ratio]
    _ ≤ Real.sqrt 2 * (Real.exp (2 * (N : ℝ) ^ 2) * x ^ (-(N : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_log (by positivity)
    _ = C * x ^ (-(N : ℝ)) := by dsimp [C]; ring

end
end TruthMines.Results.GL4BeyondEndoscopy
