/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TruthMines.Core.NumberTheory.Automorphic.ArchimedeanWeil.Characters
public import TruthMines.Core.NumberTheory.Automorphic.ArchimedeanWeil.LocalFactors

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tate Archimedean Local Zeta Integrals and Functional Equation

This module defines the self-dual additive Haar measures, scaled Fourier
transforms, standard Gaussian-polynomial test functions, and multiplicative
local zeta integrals over `ℝ` and `ℂ`, and proves explicit Mellin–Gamma evaluations and
the local functional equation on the convergence strip following:

* J. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*
  (1950), Ch. XV, §2.5.
* J. Tate, *Number Theoretic Background*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), §2.2, §2.4, §3.2.
* P. Deligne, *Valeurs de fonctions `L` et périodes d'intégrales*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), §5.3.

Conventions:
* `ψ_ℝ(x) = e^{2πix}`, `ψ_ℂ(z) = e^{4πi Re(z)}`.
* `dμ_{ψ_{ℝ, a}}(x) = |a|^{1/2} dx`, `dμ_{ψ_{ℂ, a}}(z) = |a|_ℂ^{1/2} · 2 dx dy = 2‖a‖ dx dy`.
* `d×x = dx / |x|` on `ℝˣ`, `d×z = 2 dx dy / |z|²` on `ℂˣ`, so
  `Z(s, f_δ, η_{δ, t}) = Γ_ℝ(s + t + δ)` and `Z(s, f_n, χ_{n, t}) = π · Γ_ℂ(s + t + |n|/2)`.
-/

@[expose] public section

open scoped Topology ComplexConjugate ENNReal SchwartzMap FourierTransform
open MeasureTheory

namespace TruthMines.Core.NumberTheory.Automorphic.ArchimedeanWeil

/-! ### Self-dual additive Haar measures and scaled Fourier transforms -/

/-- Self-dual additive Haar measure `dμ_{ψ_{ℝ, a}}(x) = |a|^{1/2} dx` on `ℝ`. -/
noncomputable def selfDualAddR (a : ℝˣ) : Measure ℝ :=
  ENNReal.ofReal (Real.sqrt |(a : ℝ)|) • (volume : Measure ℝ)

/-- Self-dual additive Haar measure `dμ_{ψ_{ℂ, a}}(z) = |a|_ℂ^{1/2} · 2 dx dy = 2‖a‖ dx dy` on `ℂ`. -/
noncomputable def selfDualAddC (a : ℂˣ) : Measure ℂ :=
  ENNReal.ofReal (2 * ‖(a : ℂ)‖) • (volume : Measure ℂ)

/-- Scaled Fourier transform `f̂_{ψ_{ℝ, a}}(y) = ∫_ℝ f(x) ψ_{ℝ, a}(xy) dμ_{ψ_{ℝ, a}}(x)`. -/
noncomputable def fourierR (a : ℝˣ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ x : ℝ, f x * psiRScale a (x * y) ∂(selfDualAddR a)

/-- Scaled Fourier transform `f̂_{ψ_{ℂ, a}}(w) = ∫_ℂ f(z) ψ_{ℂ, a}(zw) dμ_{ψ_{ℂ, a}}(z)`. -/
noncomputable def fourierC (a : ℂˣ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∫ z : ℂ, f z * psiCScale a (z * w) ∂(selfDualAddC a)

lemma fourierR_eq_integral_volume (a : ℝˣ) (f : ℝ → ℂ) (y : ℝ) :
    fourierR a f y = (Real.sqrt |(a : ℝ)| : ℂ) *
      ∫ x : ℝ, f x * TruthMines.Core.NumberTheory.Arith.Thesis.phase ((a : ℝ) * x * y) := by
  rw [fourierR, selfDualAddR, integral_smul_measure (μ := (volume : Measure ℝ)),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Complex.real_smul]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [psiRScale_apply, show (a : ℝ) * (x * y) = (a : ℝ) * x * y by ring]

lemma fourierR_scale (a : ℝˣ) (f : ℝ → ℂ) (y : ℝ) :
    fourierR a f y = (Real.sqrt |(a : ℝ)| : ℂ) * fourierR 1 f ((a : ℝ) * y) := by
  rw [fourierR_eq_integral_volume a, fourierR_eq_integral_volume 1]
  simp only [Units.val_one, abs_one, Real.sqrt_one, Complex.ofReal_one, one_mul]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [show (a : ℝ) * x * y = x * ((a : ℝ) * y) by ring]

lemma fourierC_eq_integral_volume (a : ℂˣ) (f : ℂ → ℂ) (w : ℂ) :
    fourierC a f w = (‖(a : ℂ)‖ : ℂ) * (2 * ∫ z : ℂ, f z * psiC ((a : ℂ) * z * w)) := by
  have hsmul : ∫ z : ℂ, f z * psiCScale a (z * w) ∂(ENNReal.ofReal (2 * ‖(a : ℂ)‖) • (volume : Measure ℂ)) =
      (ENNReal.ofReal (2 * ‖(a : ℂ)‖)).toReal • ∫ z : ℂ, f z * psiCScale a (z * w) :=
    integral_smul_measure _ _
  rw [fourierC, selfDualAddC, hsmul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * ‖(a : ℂ)‖)]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have heq : (∫ z : ℂ, f z * psiCScale a (z * w)) = ∫ z : ℂ, f z * psiC ((a : ℂ) * z * w) :=
    integral_congr_ae (Filter.Eventually.of_forall fun z => by
      dsimp only; rw [psiCScale_apply, mul_assoc])
  rw [heq]; ring

lemma fourierC_scale (a : ℂˣ) (f : ℂ → ℂ) (w : ℂ) :
    fourierC a f w = (‖(a : ℂ)‖ : ℂ) * fourierC 1 f ((a : ℂ) * w) := by
  rw [fourierC_eq_integral_volume a, fourierC_eq_integral_volume 1]
  simp only [Units.val_one, norm_one, Complex.ofReal_one, one_mul]
  congr 2; refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [show (a : ℂ) * z * w = z * ((a : ℂ) * w) by ring]

/-! ### Standard Gaussian-polynomial test functions -/

/-- Standard real test function `f_δ(x) = x^δ e^{-π x²}` for `δ ∈ ZMod 2`. -/
noncomputable def stdTestR (δ : ZMod 2) (x : ℝ) : ℂ :=
  (x : ℂ) ^ δ.val * Complex.exp (-Real.pi * (x : ℂ) ^ 2)

/-- Standard complex test function `f_n(z) = z̄^n e^{-2π|z|²}` (`n ≥ 0`) or
`z^{-n} e^{-2π|z|²}` (`n < 0`). -/
noncomputable def stdTestC (n : ℤ) (z : ℂ) : ℂ :=
  (if 0 ≤ n then (conj z) ^ n.toNat else z ^ (-n).toNat) *
    Complex.exp (-2 * Real.pi * (Complex.normSq z : ℂ))

/-! ### Explicit Fourier transforms of `stdTestR` and `stdTestC` -/

/-- `∫_ℝ e^{-π x² + 2πi x y} dx = e^{-π y²}` (Tate 1950, §2.5; `δ = 0`). -/
theorem fourierR_stdTestR_zero (y : ℝ) :
    fourierR 1 (stdTestR 0) y = stdTestR 0 y := by
  rw [fourierR_eq_integral_volume]
  simp only [Units.val_one, abs_one, Real.sqrt_one, Complex.ofReal_one, one_mul,
    stdTestR, ZMod.val_zero, pow_zero]
  have hrew : (fun x : ℝ => Complex.exp (-Real.pi * (x : ℂ) ^ 2) *
        TruthMines.Core.NumberTheory.Arith.Thesis.phase (x * y)) =
      fun x : ℝ => Complex.exp (-Real.pi * (y : ℂ) ^ 2) *
        Complex.exp (-(Real.pi : ℂ) * ((x : ℂ) + (-y : ℝ) * Complex.I) ^ 2) := by
    ext x
    rw [TruthMines.Core.NumberTheory.Arith.Thesis.phase_def, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hrew, integral_const_mul,
    GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I (b := (Real.pi : ℂ))
      (by simpa using Real.pi_pos) (-y)]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp [mul_comm]

/-- `∫_ℝ x e^{-π x² + 2πi x y} dx = i y e^{-π y²}` (Tate 1950, §2.5; `δ = 1`). -/
theorem fourierR_stdTestR_one (y : ℝ) :
    fourierR 1 (stdTestR 1) y = Complex.I * stdTestR 1 y := by
  -- Differentiate `∫ e^{-π x² + 2πi x t} dx = e^{-π t²}` with respect to `t` at `y`.
  have hfun : ∀ t : ℝ, (∫ x : ℝ, Complex.exp (-Real.pi * (x : ℂ) ^ 2 + 2 * Real.pi * Complex.I * x * t)) =
      Complex.exp (-Real.pi * (t : ℂ) ^ 2) := fun t => by
    have h0 := fourierR_stdTestR_zero t
    rw [fourierR_eq_integral_volume] at h0
    simp only [Units.val_one, abs_one, Real.sqrt_one, Complex.ofReal_one, one_mul,
      stdTestR, ZMod.val_zero, pow_zero] at h0
    convert h0 using 2
    ext x; rw [TruthMines.Core.NumberTheory.Arith.Thesis.phase_def, ← Complex.exp_add]
    congr 1; push_cast; ring
  let F : ℝ → ℝ → ℂ := fun t x =>
    Complex.exp (-Real.pi * (x : ℂ) ^ 2 + 2 * Real.pi * Complex.I * x * t)
  let F' : ℝ → ℝ → ℂ := fun t x =>
    (2 * Real.pi * Complex.I * x) * F t x
  let bound : ℝ → ℝ := fun x => 2 * Real.pi * |x| * Real.exp (-Real.pi * x ^ 2)
  have hF_meas : ∀ᶠ t in 𝓝 y, AEStronglyMeasurable (F t) volume :=
    Filter.Eventually.of_forall fun t => (by fun_prop : Continuous (F t)).aestronglyMeasurable
  have hF_int : Integrable (F y) volume := by
    refine (integrable_exp_neg_mul_sq Real.pi_pos).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x => ?_)
    have hre : (-Real.pi * (x : ℂ) ^ 2 + 2 * Real.pi * Complex.I * x * y).re = -Real.pi * x ^ 2 := by
      have h1 : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (y : ℂ) =
          ((2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.add_re]
      simp [← Complex.ofReal_pow]
    rw [Complex.norm_exp, hre]
  have hF'_meas : AEStronglyMeasurable (F' y) volume := (by fun_prop : Continuous (F' y)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume, ∀ t ∈ (Set.univ : Set ℝ), ‖F' t x‖ ≤ bound x :=
    Filter.Eventually.of_forall fun x t _ => by
      have hre : (-Real.pi * (x : ℂ) ^ 2 + 2 * Real.pi * Complex.I * x * t).re = -Real.pi * x ^ 2 := by
        have h1 : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (t : ℂ) =
            ((2 * Real.pi * x * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h1, Complex.add_re]
        simp [← Complex.ofReal_pow]
      simp only [F', bound, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Real.norm_eq_abs]
      rw [Complex.norm_exp, hre]
  have hbound_int : Integrable bound volume := by
    have hmul : Integrable (fun x : ℝ => |x| * Real.exp (-Real.pi * x ^ 2)) volume := by
      have hhalf : Integrable (fun x : ℝ => Real.exp (-(Real.pi / 2) * x ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by linarith [Real.pi_pos])
      refine (hhalf.const_mul (Real.sqrt (2 / Real.pi))).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hlin : |x| ≤ Real.exp ((Real.pi / 2) * x ^ 2) * Real.sqrt (2 / Real.pi) := by
        have h1 : (Real.pi / 2) * x ^ 2 ≥ 0 := by positivity
        have hsq : |x| ^ 2 ≤ (2 / Real.pi) * (Real.exp ((Real.pi / 2) * x ^ 2)) ^ 2 := by
          have h2 := Real.add_one_le_exp (Real.pi * x ^ 2)
          rw [sq_abs, ← Real.exp_nat_mul]
          have hpi : 0 < Real.pi := Real.pi_pos
          have : Real.pi * x ^ 2 ≤ Real.exp (Real.pi * x ^ 2) := by linarith
          calc x ^ 2 = (1 / Real.pi) * (Real.pi * x ^ 2) := by field_simp
            _ ≤ (2 / Real.pi) * (Real.pi * x ^ 2) := by gcongr; norm_num
            _ ≤ (2 / Real.pi) * Real.exp (Real.pi * x ^ 2) := by gcongr
            _ = (2 / Real.pi) * Real.exp ((2 : ℕ) * (Real.pi / 2 * x ^ 2)) := by congr 2; push_cast; ring
        have hnn : 0 ≤ Real.exp ((Real.pi / 2) * x ^ 2) * Real.sqrt (2 / Real.pi) := by positivity
        nlinarith [abs_nonneg x, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]
      calc |x| * Real.exp (-Real.pi * x ^ 2)
          ≤ (Real.exp ((Real.pi / 2) * x ^ 2) * Real.sqrt (2 / Real.pi)) * Real.exp (-Real.pi * x ^ 2) := by gcongr
        _ = Real.sqrt (2 / Real.pi) * (Real.exp ((Real.pi / 2) * x ^ 2) * Real.exp (-Real.pi * x ^ 2)) := by ring
        _ = Real.sqrt (2 / Real.pi) * Real.exp (-(Real.pi / 2) * x ^ 2) := by
            rw [← Real.exp_add]; congr 2; ring
    simpa [bound, mul_assoc] using hmul.const_mul (2 * Real.pi)
  have hderiv_pt : ∀ᵐ x ∂volume, ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt (fun s => F s x) (F' t x) t :=
    Filter.Eventually.of_forall fun x t _ => by
      have h1 : HasDerivAt (fun s : ℝ => -Real.pi * (x : ℂ) ^ 2 + 2 * Real.pi * Complex.I * x * s)
          (2 * Real.pi * Complex.I * x) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
          (2 * Real.pi * Complex.I * x)).const_add (-Real.pi * (x : ℂ) ^ 2)
      simpa [F, F', mul_comm] using h1.cexp
  have hLHS : HasDerivAt (fun t : ℝ => ∫ x : ℝ, F t x) (∫ x : ℝ, F' y x) y :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      hF_meas hF_int hF'_meas hbound hbound_int hderiv_pt).2
  have hRHS : HasDerivAt (fun t : ℝ => Complex.exp (-Real.pi * (t : ℂ) ^ 2))
      ((-2 * Real.pi * (y : ℂ)) * Complex.exp (-Real.pi * (y : ℂ) ^ 2)) y := by
    have h1 : HasDerivAt (fun t : ℝ => -Real.pi * (t : ℂ) ^ 2) (-2 * Real.pi * (y : ℂ)) y := by
      have hp : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (y : ℂ)) y := by
        have := (Complex.ofRealCLM.hasDerivAt (x := y)).mul (Complex.ofRealCLM.hasDerivAt (x := y))
        convert this using 1
        · ext t; exact sq (t : ℂ)
        · simp [two_mul]
      simpa [mul_assoc, mul_comm, mul_left_comm] using hp.const_mul (-(Real.pi : ℂ))
    simpa [mul_comm] using h1.cexp
  have heq : (fun t : ℝ => ∫ x : ℝ, F t x) = (fun t : ℝ => Complex.exp (-Real.pi * (t : ℂ) ^ 2)) :=
    funext hfun
  rw [heq] at hLHS
  have hval := hLHS.unique hRHS
  have hfactor : ∫ x : ℝ, F' y x = (2 * Real.pi * Complex.I) * fourierR 1 (stdTestR 1) y := by
    rw [fourierR_eq_integral_volume]
    simp only [Units.val_one, abs_one, Real.sqrt_one, Complex.ofReal_one, one_mul,
      stdTestR, ZMod.val_one, pow_one, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [F', F, TruthMines.Core.NumberTheory.Arith.Thesis.phase_def]
    rw [show (x : ℂ) * Complex.exp (-Real.pi * (x : ℂ) ^ 2) *
        Complex.exp (((2 * Real.pi * (x * y) : ℝ) : ℂ) * Complex.I) =
        (x : ℂ) * Complex.exp (-Real.pi * (x : ℂ) ^ 2 + 2 * Real.pi * Complex.I * x * y) by
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring]
    ring
  rw [hfactor] at hval
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero) Complex.I_ne_zero
  apply mul_left_cancel₀ hc
  rw [hval]
  simp only [stdTestR, ZMod.val_one, pow_one]
  ring_nf; rw [Complex.I_sq]; ring

theorem fourierR_stdTestR (δ : ZMod 2) (y : ℝ) :
    fourierR 1 (stdTestR δ) y = Complex.I ^ δ.val * stdTestR δ y := by
  have hz : δ = 0 ∨ δ = 1 := by
    have h := ZMod.val_lt δ
    rcases (by omega : δ.val = 0 ∨ δ.val = 1) with h0 | h1
    · left; exact (ZMod.val_eq_zero δ).mp h0
    · right; have := ZMod.natCast_zmod_val δ; rw [h1] at this; exact this.symm
  rcases hz with rfl | rfl
  · simpa [ZMod.val_zero] using fourierR_stdTestR_zero y
  · simpa [ZMod.val_one] using fourierR_stdTestR_one y

/-- Helper: 1D Gaussian integral `∫_ℝ e^{-2π x² + 4πi x u} dx = (√2)⁻¹ e^{-2π u²}`. -/
private lemma integral_gauss2pi (u : ℝ) :
    ∫ x : ℝ, Complex.exp (-2 * Real.pi * (x : ℂ) ^ 2 + 4 * Real.pi * Complex.I * x * u) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp (-2 * Real.pi * (u : ℂ) ^ 2) := by
  have hrew : (fun x : ℝ => Complex.exp (-2 * Real.pi * (x : ℂ) ^ 2 + 4 * Real.pi * Complex.I * x * u)) =
      fun x : ℝ => Complex.exp (-2 * Real.pi * (u : ℂ) ^ 2) *
        Complex.exp (-(2 * Real.pi : ℂ) * ((x : ℂ) + (-u : ℝ) * Complex.I) ^ 2) := by
    ext x
    rw [← Complex.exp_add]
    congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hrew, integral_const_mul,
    GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I (b := (2 * Real.pi : ℂ))
      (by simpa using Real.pi_pos) (-u)]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsqrt : ((Real.pi : ℂ) / (2 * Real.pi)) ^ (1 / 2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [show (Real.pi : ℂ) / (2 * Real.pi) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; field_simp,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
      ← Real.sqrt_eq_rpow, Real.sqrt_inv]
    simp
  rw [hsqrt, mul_comm]

/-- Helper: `∫_ℂ z̄^k e^{-2π |z|²} e^{4πi Re(z w)} (2 dx dy) = i^k w^k e^{-2π |w|²}`. -/
private lemma fourierC_conj_pow (k : ℕ) (w : ℂ) :
    2 * ∫ z : ℂ, (conj z) ^ k * Complex.exp (-2 * Real.pi * (Complex.normSq z : ℂ)) * psiC (z * w) =
      Complex.I ^ k * w ^ k * Complex.exp (-2 * Real.pi * (Complex.normSq w : ℂ)) := by
  have hbase : ∀ (m : ℕ) (u v : ℝ),
      2 * ∫ p : ℝ × ℝ, ((p.1 : ℂ) - Complex.I * p.2) ^ m *
        Complex.exp (-2 * Real.pi * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) +
          4 * Real.pi * Complex.I * (p.1 * u - p.2 * v)) =
      Complex.I ^ m * ((u : ℂ) + Complex.I * v) ^ m *
        Complex.exp (-2 * Real.pi * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) := by
    intro m
    induction m with
    | zero =>
      intro u v
      simp only [pow_zero, one_mul]
      have hprod : (fun p : ℝ × ℝ =>
          Complex.exp (-2 * Real.pi * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) +
            4 * Real.pi * Complex.I * (p.1 * u - p.2 * v))) =
          fun p : ℝ × ℝ =>
            Complex.exp (-2 * Real.pi * (p.1 : ℂ) ^ 2 + 4 * Real.pi * Complex.I * p.1 * u) *
            Complex.exp (-2 * Real.pi * (p.2 : ℂ) ^ 2 + 4 * Real.pi * Complex.I * p.2 * (-v)) := by
        ext p; rw [← Complex.exp_add]; congr 1; ring
      rw [hprod, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        MeasureTheory.integral_prod_mul
          (f := fun x : ℝ => Complex.exp (-2 * Real.pi * (x : ℂ) ^ 2 + 4 * Real.pi * Complex.I * x * u))
          (g := fun y : ℝ => Complex.exp (-2 * Real.pi * (y : ℂ) ^ 2 + 4 * Real.pi * Complex.I * y * (-v))),
        integral_gauss2pi u]
      have hgv := integral_gauss2pi (-v)
      simp only [Complex.ofReal_neg] at hgv
      rw [hgv]
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      calc 2 * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp (-2 * Real.pi * (u : ℂ) ^ 2) *
              (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp (-2 * Real.pi * (-(v : ℂ)) ^ 2)))
          = 2 * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              (Complex.exp (-2 * Real.pi * (u : ℂ) ^ 2) * Complex.exp (-2 * Real.pi * (v : ℂ) ^ 2)) := by
              rw [neg_sq]; ring
        _ = Complex.exp (-2 * Real.pi * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) := by
              rw [hsq, ← Complex.exp_add]; norm_num; congr 1; ring
    | succ m ih =>
      intro u v
      -- Apply ∂_u + i ∂_v to the induction hypothesis!
      let G : ℝ → ℝ → ℝ × ℝ → ℂ := fun a b p =>
        ((p.1 : ℂ) - Complex.I * p.2) ^ m *
        Complex.exp (-2 * Real.pi * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) +
          4 * Real.pi * Complex.I * (p.1 * a - p.2 * b))
      let Gu : ℝ → ℝ → ℝ × ℝ → ℂ := fun a b p => (4 * Real.pi * Complex.I * p.1) * G a b p
      let Gv : ℝ → ℝ → ℝ × ℝ → ℂ := fun a b p => (-4 * Real.pi * Complex.I * p.2) * G a b p
      have hdom_int : Integrable (fun p : ℝ × ℝ =>
          (1 + ‖p.1‖ + ‖p.2‖) * (‖p.1‖ + ‖p.2‖) ^ m * Real.exp (-2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2))) volume := by
        have h1d : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k * Real.exp (-2 * Real.pi * x ^ 2)) volume := by
          intro k
          have hhalf := integrable_exp_neg_mul_sq (by linarith [Real.pi_pos] : 0 < Real.pi)
          -- Use simple bound: |x|^k ≤ k! * exp(|x|) ≤ k! * exp(π x² + 1/(4π))
          refine (hhalf.const_mul ((k.factorial : ℝ) * Real.exp (1 / (4 * Real.pi)))).mono'
            (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
          rw [Real.norm_of_nonneg (by positivity)]
          have h1 : |x| ^ k / (k.factorial : ℝ) ≤ Real.exp |x| :=
            Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k
          have h2 : |x| ≤ Real.pi * x ^ 2 + 1 / (4 * Real.pi) := by
            have hpi : 0 < Real.pi := Real.pi_pos
            have hsq : 0 ≤ (2 * Real.pi * |x| - 1) ^ 2 := sq_nonneg _
            have hdiv : 0 < 4 * Real.pi := by positivity
            have hexp : (2 * Real.pi * |x| - 1) ^ 2 =
                4 * Real.pi * (Real.pi * x ^ 2 - |x| + 1 / (4 * Real.pi)) := by
              rw [show (2 * Real.pi * |x| - 1) ^ 2 =
                4 * Real.pi ^ 2 * |x| ^ 2 - 4 * Real.pi * |x| + 1 by ring, sq_abs]
              field_simp
            nlinarith
          have h3 : |x| ^ k ≤ (k.factorial : ℝ) * Real.exp (Real.pi * x ^ 2 + 1 / (4 * Real.pi)) := by
            have hk : (0 : ℝ) < k.factorial := by positivity
            have h1' : |x| ^ k ≤ (k.factorial : ℝ) * Real.exp |x| := by
              have := (div_le_iff₀ hk).mp h1; linarith
            calc |x| ^ k ≤ (k.factorial : ℝ) * Real.exp |x| := h1'
              _ ≤ (k.factorial : ℝ) * Real.exp (Real.pi * x ^ 2 + 1 / (4 * Real.pi)) := by gcongr
          calc |x| ^ k * Real.exp (-2 * Real.pi * x ^ 2)
              ≤ (k.factorial : ℝ) * Real.exp (Real.pi * x ^ 2 + 1 / (4 * Real.pi)) *
                  Real.exp (-2 * Real.pi * x ^ 2) := by gcongr
            _ = (k.factorial : ℝ) * Real.exp (1 / (4 * Real.pi)) * Real.exp (-Real.pi * x ^ 2) := by
                  rw [mul_assoc, ← Real.exp_add,
                    show Real.pi * x ^ 2 + 1 / (4 * Real.pi) + -2 * Real.pi * x ^ 2 =
                      1 / (4 * Real.pi) + -Real.pi * x ^ 2 by ring,
                    Real.exp_add, mul_assoc]
        have hpoly : ∀ p : ℝ × ℝ,
            (1 + ‖p.1‖ + ‖p.2‖) * (‖p.1‖ + ‖p.2‖) ^ m * Real.exp (-2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2)) ≤
            ((2 : ℝ) ^ m * (1 + |p.1| + |p.2|) * (|p.1| ^ m + |p.2| ^ m)) *
              (Real.exp (-2 * Real.pi * p.1 ^ 2) * Real.exp (-2 * Real.pi * p.2 ^ 2)) := by
          intro p
          rw [← Real.exp_add, show -2 * Real.pi * p.1 ^ 2 + -2 * Real.pi * p.2 ^ 2 =
            -2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2) by ring]
          simp only [Real.norm_eq_abs]
          have hpow_le : (|p.1| + |p.2|) ^ m ≤ (2 : ℝ) ^ m * (|p.1| ^ m + |p.2| ^ m) := by
            have hle : |p.1| + |p.2| ≤ 2 * max |p.1| |p.2| := by
              linarith [le_max_left |p.1| |p.2|, le_max_right |p.1| |p.2|]
            calc (|p.1| + |p.2|) ^ m ≤ (2 * max |p.1| |p.2|) ^ m := by gcongr
              _ = 2 ^ m * (max |p.1| |p.2|) ^ m := mul_pow _ _ _
              _ ≤ 2 ^ m * (|p.1| ^ m + |p.2| ^ m) := by
                gcongr
                rcases le_total |p.1| |p.2| with h | h
                · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg p.1) m]
                · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg p.2) m]
          have hmul_le : (1 + |p.1| + |p.2|) * (|p.1| + |p.2|) ^ m ≤
              2 ^ m * (1 + |p.1| + |p.2|) * (|p.1| ^ m + |p.2| ^ m) := by
            have h1 : 0 ≤ 1 + |p.1| + |p.2| := by positivity
            nlinarith
          exact mul_le_mul_of_nonneg_right hmul_le (Real.exp_pos _).le
        have hsum_int : Integrable (fun p : ℝ × ℝ =>
            (2 : ℝ) ^ m * (1 + |p.1| + |p.2|) * (|p.1| ^ m + |p.2| ^ m) *
              (Real.exp (-2 * Real.pi * p.1 ^ 2) * Real.exp (-2 * Real.pi * p.2 ^ 2))) volume := by
          have hterm : ∀ j l : ℕ, Integrable (fun p : ℝ × ℝ =>
              (|p.1| ^ j * Real.exp (-2 * Real.pi * p.1 ^ 2)) *
              (|p.2| ^ l * Real.exp (-2 * Real.pi * p.2 ^ 2))) volume :=
            fun j l => (h1d j).mul_prod (h1d l)
          have hrew : (fun p : ℝ × ℝ =>
              (1 + |p.1| + |p.2|) * (|p.1| ^ m + |p.2| ^ m) *
                (Real.exp (-2 * Real.pi * p.1 ^ 2) * Real.exp (-2 * Real.pi * p.2 ^ 2))) =
              fun p : ℝ × ℝ =>
                (|p.1| ^ m * Real.exp (-2 * Real.pi * p.1 ^ 2)) * (|p.2| ^ 0 * Real.exp (-2 * Real.pi * p.2 ^ 2)) +
                (|p.1| ^ 0 * Real.exp (-2 * Real.pi * p.1 ^ 2)) * (|p.2| ^ m * Real.exp (-2 * Real.pi * p.2 ^ 2)) +
                (|p.1| ^ (m + 1) * Real.exp (-2 * Real.pi * p.1 ^ 2)) * (|p.2| ^ 0 * Real.exp (-2 * Real.pi * p.2 ^ 2)) +
                (|p.1| ^ 1 * Real.exp (-2 * Real.pi * p.1 ^ 2)) * (|p.2| ^ m * Real.exp (-2 * Real.pi * p.2 ^ 2)) +
                (|p.1| ^ m * Real.exp (-2 * Real.pi * p.1 ^ 2)) * (|p.2| ^ 1 * Real.exp (-2 * Real.pi * p.2 ^ 2)) +
                (|p.1| ^ 0 * Real.exp (-2 * Real.pi * p.1 ^ 2)) * (|p.2| ^ (m + 1) * Real.exp (-2 * Real.pi * p.2 ^ 2)) := by
            ext p; simp [pow_succ]; ring
          have hint1 : Integrable (fun p : ℝ × ℝ =>
              (1 + |p.1| + |p.2|) * (|p.1| ^ m + |p.2| ^ m) *
                (Real.exp (-2 * Real.pi * p.1 ^ 2) * Real.exp (-2 * Real.pi * p.2 ^ 2))) volume := by
            rw [hrew]
            exact (((((hterm m 0).add (hterm 0 m)).add (hterm (m + 1) 0)).add (hterm 1 m)).add
              (hterm m 1)).add (hterm 0 (m + 1))
          simpa [mul_assoc] using hint1.const_mul ((2 : ℝ) ^ m)
        exact hsum_int.mono' (by fun_prop) (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (by positivity)]; exact hpoly p)
      have hG_norm : ∀ a b p, ‖G a b p‖ ≤ (‖p.1‖ + ‖p.2‖) ^ m * Real.exp (-2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2)) := by
        intro a b p
        have hre : (-2 * Real.pi * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) +
            4 * Real.pi * Complex.I * (p.1 * a - p.2 * b)).re = -2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2) := by
          have h1 : 4 * (Real.pi : ℂ) * Complex.I * ((p.1 : ℂ) * a - (p.2 : ℂ) * b) =
              ((4 * Real.pi * (p.1 * a - p.2 * b) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [h1, Complex.add_re]
          simp [← Complex.ofReal_pow]
        simp only [G, norm_mul, norm_pow, Complex.norm_exp, hre]
        gcongr
        calc ‖(p.1 : ℂ) - Complex.I * (p.2 : ℂ)‖ ≤ ‖(p.1 : ℂ)‖ + ‖Complex.I * (p.2 : ℂ)‖ := norm_sub_le _ _
          _ = ‖p.1‖ + ‖p.2‖ := by simp
      have hGu_deriv : HasDerivAt (fun a : ℝ => 2 * ∫ p : ℝ × ℝ, G a v p) (2 * ∫ p : ℝ × ℝ, Gu u v p) u := by
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
          (Filter.Eventually.of_forall fun a => (by fun_prop : Continuous (G a v)).aestronglyMeasurable)
          (hdom_int.mono' (by fun_prop) (Filter.Eventually.of_forall fun p => by
            have h1 : 0 ≤ (‖p.1‖ + ‖p.2‖) ^ m * Real.exp (-2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2)) := by positivity
            have h2 : 1 ≤ 1 + ‖p.1‖ + ‖p.2‖ := by linarith [norm_nonneg p.1, norm_nonneg p.2]
            calc ‖G u v p‖ ≤ (‖p.1‖ + ‖p.2‖) ^ m * Real.exp (-2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2)) := hG_norm u v p
              _ = 1 * ((‖p.1‖ + ‖p.2‖) ^ m * Real.exp (-2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2))) := by ring
              _ ≤ (1 + ‖p.1‖ + ‖p.2‖) * ((‖p.1‖ + ‖p.2‖) ^ m * Real.exp (-2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2))) :=
                  mul_le_mul_of_nonneg_right h2 h1
              _ = (1 + ‖p.1‖ + ‖p.2‖) * (‖p.1‖ + ‖p.2‖) ^ m * Real.exp (-2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2)) := by ring))
          (by fun_prop : Continuous (Gu u v)).aestronglyMeasurable
          (bound := fun p : ℝ × ℝ => (4 * Real.pi) * ((1 + ‖p.1‖ + ‖p.2‖) * (‖p.1‖ + ‖p.2‖) ^ m *
            Real.exp (-2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2))))
          (F' := fun a p => Gu a v p)
          (Filter.Eventually.of_forall fun p a _ => by
            simp only [Gu, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
            calc 4 * Real.pi * ‖p.1‖ * ‖G a v p‖
                ≤ 4 * Real.pi * (1 + ‖p.1‖ + ‖p.2‖) *
                    ((‖p.1‖ + ‖p.2‖) ^ m * Real.exp (-2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2))) := by
                  have := hG_norm a v p; gcongr; linarith [norm_nonneg p.2]
              _ = (4 * Real.pi) * ((1 + ‖p.1‖ + ‖p.2‖) * (‖p.1‖ + ‖p.2‖) ^ m *
                    Real.exp (-2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2))) := by ring)
          (hdom_int.const_mul (4 * Real.pi))
          (Filter.Eventually.of_forall fun p a _ => by
            have h1 : HasDerivAt (fun s : ℝ => -2 * Real.pi * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) +
                4 * Real.pi * Complex.I * (p.1 * s - p.2 * v))
                (4 * Real.pi * Complex.I * p.1) a := by
              have hlin : HasDerivAt (fun s : ℝ => (p.1 : ℂ) * s - (p.2 : ℂ) * v) (p.1 : ℂ) a := by
                have h1 : HasDerivAt (fun s : ℝ => (p.1 : ℂ) * (s : ℂ)) (p.1 : ℂ) a := by
                  simpa [Complex.ofRealCLM_apply] using
                    (Complex.ofRealCLM.hasDerivAt (x := a)).const_mul (p.1 : ℂ)
                exact h1.sub_const ((p.2 : ℂ) * v)
              simpa [mul_assoc] using (hlin.const_mul (4 * Real.pi * Complex.I)).const_add
                (-2 * Real.pi * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2))
            simpa [G, Gu, mul_comm, mul_left_comm, mul_assoc] using
              h1.cexp.const_mul (((p.1 : ℂ) - Complex.I * p.2) ^ m))).2.const_mul 2
      have hGv_deriv : HasDerivAt (fun b : ℝ => 2 * ∫ p : ℝ × ℝ, G u b p) (2 * ∫ p : ℝ × ℝ, Gv u v p) v := by
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
          (Filter.Eventually.of_forall fun b => (by fun_prop : Continuous (G u b)).aestronglyMeasurable)
          (hdom_int.mono' (by fun_prop) (Filter.Eventually.of_forall fun p => by
            have h1 : 0 ≤ (‖p.1‖ + ‖p.2‖) ^ m * Real.exp (-2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2)) := by positivity
            have h2 : 1 ≤ 1 + ‖p.1‖ + ‖p.2‖ := by linarith [norm_nonneg p.1, norm_nonneg p.2]
            calc ‖G u v p‖ ≤ (‖p.1‖ + ‖p.2‖) ^ m * Real.exp (-2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2)) := hG_norm u v p
              _ = 1 * ((‖p.1‖ + ‖p.2‖) ^ m * Real.exp (-2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2))) := by ring
              _ ≤ (1 + ‖p.1‖ + ‖p.2‖) * ((‖p.1‖ + ‖p.2‖) ^ m * Real.exp (-2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2))) :=
                  mul_le_mul_of_nonneg_right h2 h1
              _ = (1 + ‖p.1‖ + ‖p.2‖) * (‖p.1‖ + ‖p.2‖) ^ m * Real.exp (-2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2)) := by ring))
          (by fun_prop : Continuous (Gv u v)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun p b _ => by
            simp only [Gv, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
            calc 4 * Real.pi * ‖p.2‖ * ‖G u b p‖
                ≤ 4 * Real.pi * (1 + ‖p.1‖ + ‖p.2‖) *
                    ((‖p.1‖ + ‖p.2‖) ^ m * Real.exp (-2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2))) := by
                  have := hG_norm u b p; gcongr; linarith [norm_nonneg p.1]
              _ = (4 * Real.pi) * ((1 + ‖p.1‖ + ‖p.2‖) * (‖p.1‖ + ‖p.2‖) ^ m *
                    Real.exp (-2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2))) := by ring)
          (hdom_int.const_mul (4 * Real.pi))
          (Filter.Eventually.of_forall fun p b _ => by
            have h1 : HasDerivAt (fun s : ℝ => -2 * Real.pi * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) +
                4 * Real.pi * Complex.I * (p.1 * u - p.2 * s))
                (-4 * Real.pi * Complex.I * p.2) b := by
              have hlin : HasDerivAt (fun s : ℝ => (p.1 : ℂ) * u - (p.2 : ℂ) * s) (-(p.2 : ℂ)) b := by
                have h1 : HasDerivAt (fun s : ℝ => (p.2 : ℂ) * (s : ℂ)) (p.2 : ℂ) b := by
                  simpa [Complex.ofRealCLM_apply] using
                    (Complex.ofRealCLM.hasDerivAt (x := b)).const_mul (p.2 : ℂ)
                exact h1.const_sub ((p.1 : ℂ) * u)
              simpa [mul_assoc, mul_neg, neg_mul] using (hlin.const_mul (4 * Real.pi * Complex.I)).const_add
                (-2 * Real.pi * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2))
            simpa [G, Gv, mul_comm, mul_left_comm, mul_assoc] using
              h1.cexp.const_mul (((p.1 : ℂ) - Complex.I * p.2) ^ m))).2.const_mul 2
      -- Compare with RHS derivatives using IH.
      let R : ℝ → ℝ → ℂ := fun a b =>
        Complex.I ^ m * ((a : ℂ) + Complex.I * b) ^ m *
          Complex.exp (-2 * Real.pi * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2))
      have hhasDeriv_pow : ∀ (f : ℝ → ℂ) (f' : ℂ) (x : ℝ), HasDerivAt f f' x →
          HasDerivAt (fun a => f a ^ m) ((m : ℂ) * f x ^ (m - 1) * f') x := fun f f' x hf => by
        simpa [Pi.pow_def] using hf.pow m
      have hRu : HasDerivAt (fun a : ℝ => R a v)
          (Complex.I ^ m * ((m : ℂ) * ((u : ℂ) + Complex.I * v) ^ (m - 1) -
            4 * Real.pi * u * ((u : ℂ) + Complex.I * v) ^ m) *
            Complex.exp (-2 * Real.pi * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2))) u := by
        have hp : HasDerivAt (fun a : ℝ => ((a : ℂ) + Complex.I * v) ^ m)
            ((m : ℂ) * ((u : ℂ) + Complex.I * v) ^ (m - 1)) u := by
          simpa using hhasDeriv_pow _ 1 u ((Complex.ofRealCLM.hasDerivAt (x := u)).add_const (Complex.I * v))
        have he : HasDerivAt (fun a : ℝ => Complex.exp (-2 * Real.pi * ((a : ℂ) ^ 2 + (v : ℂ) ^ 2)))
            ((-4 * (Real.pi : ℂ) * (u : ℂ)) * Complex.exp (-2 * Real.pi * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2))) u := by
          have hsq : HasDerivAt (fun a : ℝ => (a : ℂ) ^ 2) (2 * (u : ℂ)) u := by
            have := (Complex.ofRealCLM.hasDerivAt (x := u)).mul (Complex.ofRealCLM.hasDerivAt (x := u))
            convert this using 1
            · ext a; exact sq (a : ℂ)
            · simp [two_mul]
          have hq : HasDerivAt (fun a : ℝ => -2 * (Real.pi : ℂ) * ((a : ℂ) ^ 2 + (v : ℂ) ^ 2))
              (-4 * (Real.pi : ℂ) * (u : ℂ)) u := by
            convert (hsq.add_const ((v : ℂ) ^ 2)).const_mul (-2 * (Real.pi : ℂ)) using 1; ring
          simpa [mul_comm] using hq.cexp
        have hmul := (hp.const_mul (Complex.I ^ m)).mul he
        convert hmul using 1; ring
      have hRv : HasDerivAt (fun b : ℝ => R u b)
          (Complex.I ^ m * (Complex.I * (m : ℂ) * ((u : ℂ) + Complex.I * v) ^ (m - 1) -
            4 * Real.pi * v * ((u : ℂ) + Complex.I * v) ^ m) *
            Complex.exp (-2 * Real.pi * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2))) v := by
        have hp : HasDerivAt (fun b : ℝ => ((u : ℂ) + Complex.I * b) ^ m)
            ((m : ℂ) * ((u : ℂ) + Complex.I * v) ^ (m - 1) * Complex.I) v := by
          have hlin : HasDerivAt (fun b : ℝ => (u : ℂ) + Complex.I * (b : ℂ)) Complex.I v := by
            simpa [Complex.ofRealCLM_apply] using
              ((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul Complex.I).const_add (u : ℂ)
          exact hhasDeriv_pow _ Complex.I v hlin
        have he : HasDerivAt (fun b : ℝ => Complex.exp (-2 * Real.pi * ((u : ℂ) ^ 2 + (b : ℂ) ^ 2)))
            ((-4 * (Real.pi : ℂ) * (v : ℂ)) * Complex.exp (-2 * Real.pi * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2))) v := by
          have hsq : HasDerivAt (fun b : ℝ => (b : ℂ) ^ 2) (2 * (v : ℂ)) v := by
            have := (Complex.ofRealCLM.hasDerivAt (x := v)).mul (Complex.ofRealCLM.hasDerivAt (x := v))
            convert this using 1
            · ext b; exact sq (b : ℂ)
            · simp [two_mul]
          have hq : HasDerivAt (fun b : ℝ => -2 * (Real.pi : ℂ) * ((u : ℂ) ^ 2 + (b : ℂ) ^ 2))
              (-4 * (Real.pi : ℂ) * (v : ℂ)) v := by
            convert (hsq.const_add ((u : ℂ) ^ 2)).const_mul (-2 * (Real.pi : ℂ)) using 1; ring
          simpa [mul_comm] using hq.cexp
        have hmul := (hp.const_mul (Complex.I ^ m)).mul he
        convert hmul using 1; ring
      have hdu_eq : 2 * ∫ p : ℝ × ℝ, Gu u v p =
          Complex.I ^ m * ((m : ℂ) * ((u : ℂ) + Complex.I * v) ^ (m - 1) -
            4 * Real.pi * u * ((u : ℂ) + Complex.I * v) ^ m) *
            Complex.exp (-2 * Real.pi * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) := by
        rw [show (fun a : ℝ => 2 * ∫ p : ℝ × ℝ, G a v p) = fun a => R a v from
          funext fun a => ih a v] at hGu_deriv
        exact hGu_deriv.unique hRu
      have hdv_eq : 2 * ∫ p : ℝ × ℝ, Gv u v p =
          Complex.I ^ m * (Complex.I * (m : ℂ) * ((u : ℂ) + Complex.I * v) ^ (m - 1) -
            4 * Real.pi * v * ((u : ℂ) + Complex.I * v) ^ m) *
            Complex.exp (-2 * Real.pi * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) := by
        rw [show (fun b : ℝ => 2 * ∫ p : ℝ × ℝ, G u b p) = fun b => R u b from
          funext fun b => ih u b] at hGv_deriv
        exact hGv_deriv.unique hRv
      have hcomb : (2 * ∫ p : ℝ × ℝ, Gu u v p) + Complex.I * (2 * ∫ p : ℝ × ℝ, Gv u v p) =
          4 * Real.pi * Complex.I * (2 * ∫ p : ℝ × ℝ,
            ((p.1 : ℂ) - Complex.I * p.2) ^ (m + 1) *
              Complex.exp (-2 * Real.pi * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) +
                4 * Real.pi * Complex.I * (p.1 * u - p.2 * v))) := by
        have hGu_int : Integrable (Gu u v) volume :=
          (hdom_int.const_mul (4 * Real.pi)).mono' (by fun_prop) (Filter.Eventually.of_forall fun p => by
            simp only [Gu, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
            calc 4 * Real.pi * ‖p.1‖ * ‖G u v p‖
                ≤ 4 * Real.pi * (1 + ‖p.1‖ + ‖p.2‖) *
                    ((‖p.1‖ + ‖p.2‖) ^ m * Real.exp (-2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2))) := by
                  have := hG_norm u v p; gcongr; linarith [norm_nonneg p.2]
              _ = _ := by ring)
        have hGv_int : Integrable (Gv u v) volume :=
          (hdom_int.const_mul (4 * Real.pi)).mono' (by fun_prop) (Filter.Eventually.of_forall fun p => by
            simp only [Gv, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
            calc 4 * Real.pi * ‖p.2‖ * ‖G u v p‖
                ≤ 4 * Real.pi * (1 + ‖p.1‖ + ‖p.2‖) *
                    ((‖p.1‖ + ‖p.2‖) ^ m * Real.exp (-2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2))) := by
                  have := hG_norm u v p; gcongr; linarith [norm_nonneg p.1]
              _ = _ := by ring)
        rw [show (2 * ∫ p : ℝ × ℝ, Gu u v p) + Complex.I * (2 * ∫ p : ℝ × ℝ, Gv u v p) =
            2 * ∫ p : ℝ × ℝ, (Gu u v p + Complex.I * Gv u v p) by
            rw [integral_add hGu_int (hGv_int.const_mul Complex.I), integral_const_mul]; ring]
        rw [show 4 * Real.pi * Complex.I * (2 * ∫ p : ℝ × ℝ,
              ((p.1 : ℂ) - Complex.I * p.2) ^ (m + 1) *
                Complex.exp (-2 * Real.pi * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) +
                  4 * Real.pi * Complex.I * (p.1 * u - p.2 * v))) =
            2 * ∫ p : ℝ × ℝ, 4 * Real.pi * Complex.I *
              (((p.1 : ℂ) - Complex.I * p.2) ^ (m + 1) *
                Complex.exp (-2 * Real.pi * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) +
                  4 * Real.pi * Complex.I * (p.1 * u - p.2 * v))) by
            rw [integral_const_mul]; ring]
        congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        simp only [Gu, Gv, G, pow_succ]
        set E := Complex.exp (-2 * Real.pi * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) +
          4 * Real.pi * Complex.I * (p.1 * u - p.2 * v))
        set P := ((p.1 : ℂ) - Complex.I * p.2) ^ m
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        calc (4 * (Real.pi : ℂ) * Complex.I * (p.1 : ℂ)) * (P * E) +
              Complex.I * ((-4 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ)) * (P * E))
            = 4 * (Real.pi : ℂ) * P * E * (Complex.I * (p.1 : ℂ) - (Complex.I * Complex.I) * (p.2 : ℂ)) := by ring
          _ = 4 * (Real.pi : ℂ) * P * E * (Complex.I * (p.1 : ℂ) + (p.2 : ℂ)) := by rw [hI2]; ring
          _ = 4 * (Real.pi : ℂ) * Complex.I * P * E * ((p.1 : ℂ) - Complex.I * (p.2 : ℂ)) := by
              rw [show 4 * (Real.pi : ℂ) * Complex.I * P * E * ((p.1 : ℂ) - Complex.I * (p.2 : ℂ)) =
                4 * (Real.pi : ℂ) * P * E * (Complex.I * (p.1 : ℂ) - (Complex.I * Complex.I) * (p.2 : ℂ)) by ring, hI2]
              ring
          _ = 4 * (Real.pi : ℂ) * Complex.I * (P * ((p.1 : ℂ) - Complex.I * (p.2 : ℂ)) * E) := by ring
      rw [hdu_eq, hdv_eq] at hcomb
      have hc : (4 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (show (4 * Real.pi : ℝ) ≠ 0 by positivity)) Complex.I_ne_zero
      apply mul_left_cancel₀ hc
      rw [← hcomb]
      simp only [pow_succ]
      rw [show (u : ℂ) ^ 2 = (u : ℂ) ^ 2 from rfl] at *
      set E := Complex.exp (-2 * Real.pi * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2))
      set Z := (u : ℂ) + Complex.I * v
      set Pm := Complex.I ^ m
      have hLHS_rw : Pm * ((m : ℂ) * Z ^ (m - 1) - 4 * (Real.pi : ℂ) * (u : ℂ) * Z ^ m) * E +
          Complex.I * (Pm * (Complex.I * (m : ℂ) * Z ^ (m - 1) - 4 * (Real.pi : ℂ) * (v : ℂ) * Z ^ m) * E) =
          Pm * (-4 * (Real.pi : ℂ) * Z ^ m * ((u : ℂ) + Complex.I * v) * E) := by
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        ring_nf; rw [hI2]; ring
      have hRHS_rw : 4 * (Real.pi : ℂ) * Complex.I * (Pm * Complex.I * (Z ^ m * Z) * E) =
          Pm * (-4 * (Real.pi : ℂ) * Z ^ m * ((u : ℂ) + Complex.I * v) * E) := by
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        calc 4 * (Real.pi : ℂ) * Complex.I * (Pm * Complex.I * (Z ^ m * Z) * E)
            = 4 * (Real.pi : ℂ) * (Complex.I * Complex.I) * Pm * Z ^ m * Z * E := by ring
          _ = Pm * (-4 * (Real.pi : ℂ) * Z ^ m * ((u : ℂ) + Complex.I * v) * E) := by
              rw [hI2]; ring
      exact hLHS_rw.trans hRHS_rw.symm
  -- Transfer from ℝ × ℝ to ℂ using volume_preserving_equiv_real_prod.
  have htr := Complex.volume_preserving_equiv_real_prod.integral_comp
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ => ((p.1 : ℂ) - Complex.I * p.2) ^ k *
      Complex.exp (-2 * Real.pi * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) +
        4 * Real.pi * Complex.I * (p.1 * w.re - p.2 * w.im)))
  have heq_fn : (fun z : ℂ => (conj z) ^ k * Complex.exp (-2 * Real.pi * (Complex.normSq z : ℂ)) * psiC (z * w)) =
      fun z : ℂ => ((z.re : ℂ) - Complex.I * z.im) ^ k *
        Complex.exp (-2 * Real.pi * ((z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2) +
          4 * Real.pi * Complex.I * (z.re * w.re - z.im * w.im)) := by
    ext z
    have hcz : conj z = (z.re : ℂ) - Complex.I * z.im := by apply Complex.ext <;> simp
    have hns : (Complex.normSq z : ℂ) = (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 := by
      simp [Complex.normSq]; ring
    rw [hcz, hns, mul_assoc, psiC_apply, TruthMines.Core.NumberTheory.Arith.Thesis.phase_def,
      ← Complex.exp_add]
    congr 2
    simp only [Complex.mul_re]; push_cast; ring
  rw [heq_fn]
  have hw_eq : (w.re : ℂ) + Complex.I * w.im = w := by apply Complex.ext <;> simp
  have hnw : (w.re : ℂ) ^ 2 + (w.im : ℂ) ^ 2 = (Complex.normSq w : ℂ) := by
    simp [Complex.normSq]; ring
  have hstep : 2 * ∫ z : ℂ, ((z.re : ℂ) - Complex.I * z.im) ^ k *
      Complex.exp (-2 * Real.pi * ((z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2) +
        4 * Real.pi * Complex.I * (z.re * w.re - z.im * w.im)) =
      2 * ∫ p : ℝ × ℝ, ((p.1 : ℂ) - Complex.I * p.2) ^ k *
        Complex.exp (-2 * Real.pi * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) +
          4 * Real.pi * Complex.I * (p.1 * w.re - p.2 * w.im)) :=
    congrArg (2 * ·) htr
  rw [hstep, hbase k w.re w.im, hw_eq, hnw]

/-- `f̂_{n, ψ_{ℂ, 1}}(w) = i^{|n|} f_{-n}(w)` (Tate 1950, §2.5; complex case). -/
theorem fourierC_stdTestC (n : ℤ) (w : ℂ) :
    fourierC 1 (stdTestC n) w = Complex.I ^ n.natAbs * stdTestC (-n) w := by
  rw [fourierC_eq_integral_volume]
  simp only [Units.val_one, norm_one, Complex.ofReal_one, one_mul]
  by_cases hn : 0 ≤ n
  · have hpos : stdTestC n = fun z => (conj z) ^ n.natAbs * Complex.exp (-2 * Real.pi * (Complex.normSq z : ℂ)) := by
      ext z; simp [stdTestC, hn, show n.toNat = n.natAbs by omega]
    have hneg : stdTestC (-n) w = w ^ n.natAbs * Complex.exp (-2 * Real.pi * (Complex.normSq w : ℂ)) := by
      by_cases h0 : n = 0
      · subst h0; simp [stdTestC]
      · have hlt : ¬ (0 ≤ -n) := by omega
        have hlt' : ¬ (n ≤ 0) := by omega
        simp only [stdTestC, ite_eq_right hlt, neg_neg, show n.toNat = n.natAbs by omega]
    rw [hpos, hneg]
    simpa [mul_assoc] using fourierC_conj_pow n.natAbs w
  · have hpos : stdTestC n = fun z => z ^ n.natAbs * Complex.exp (-2 * Real.pi * (Complex.normSq z : ℂ)) := by
      ext z; simp [stdTestC, hn, show (-n).toNat = n.natAbs by omega]
    have hneg : stdTestC (-n) w = (conj w) ^ n.natAbs * Complex.exp (-2 * Real.pi * (Complex.normSq w : ℂ)) := by
      have hn_neg : 0 ≤ -n := by omega
      simp only [stdTestC, ite_eq_left hn_neg, show (-n).toNat = n.natAbs by omega]
    rw [hpos, hneg]
    -- Change variables z ↦ conj z via ℝ × ℝ measure-preserving negation on second factor.
    have hmp_prod : MeasurePreserving (Prod.map (id : ℝ → ℝ) (Neg.neg : ℝ → ℝ))
        (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) :=
      (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
    have hmp : MeasurePreserving (fun z : ℂ => conj z) (volume : Measure ℂ) (volume : Measure ℂ) := by
      have heq : (fun z : ℂ => conj z) =
          Complex.measurableEquivRealProd.symm ∘ Prod.map id Neg.neg ∘ Complex.measurableEquivRealProd := by
        ext1 z; apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
      rw [heq]
      exact (Complex.volume_preserving_equiv_real_prod.symm _).comp
        (hmp_prod.comp Complex.volume_preserving_equiv_real_prod)
    have hcomp := hmp.integral_comp Complex.conjCLE.toHomeomorph.measurableEmbedding
      (fun z : ℂ => z ^ n.natAbs * Complex.exp (-2 * Real.pi * (Complex.normSq z : ℂ)) * psiC (z * w))
    rw [← hcomp]
    have hrew : (fun z : ℂ => (conj z) ^ n.natAbs *
        Complex.exp (-2 * Real.pi * (Complex.normSq (conj z) : ℂ)) * psiC (conj z * w)) =
        fun z : ℂ => (conj z) ^ n.natAbs *
          Complex.exp (-2 * Real.pi * (Complex.normSq z : ℂ)) * psiC (z * conj w) := by
      ext z
      rw [Complex.normSq_conj]
      congr 1
      rw [psiC_apply, psiC_apply]
      congr 2
      simp [Complex.mul_re]
    rw [hrew]
    simpa [mul_assoc] using fourierC_conj_pow n.natAbs (conj w)

/-! ### Multiplicative zeta integrals and Mellin–Gamma evaluations -/

/-- Local zeta integral over `ℝˣ` with multiplicative Haar measure `d×x = dx / |x|`. -/
noncomputable def zetaIntegralR (s : ℂ) (f : ℝ → ℂ) (χ : ℝˣ →* ℂˣ) : ℂ :=
  ∫ x : ℝ, (if hx : x ≠ 0 then f x * (χ (Units.mk0 x hx) : ℂ) * ((|x| : ℝ) : ℂ) ^ (s - 1) else 0)

/-- Local zeta integral over `ℂˣ` with multiplicative Haar measure `d×z = 2 dx dy / |z|²`. -/
noncomputable def zetaIntegralC (s : ℂ) (f : ℂ → ℂ) (χ : ℂˣ →* ℂˣ) : ℂ :=
  2 * ∫ z : ℂ, (if hz : z ≠ 0 then f z * (χ (Units.mk0 z hz) : ℂ) * ((Complex.normSq z : ℝ) : ℂ) ^ (s - 1) else 0)

/-- Explicit Mellin–Gamma evaluation over `ℝ`:
`Z(s, f_δ, η_{δ, t}) = Γ_ℝ(s + t + δ)` for `Re(s + t + δ) > 0` (Tate 1950, §2.5). -/
theorem zetaIntegralR_stdTestR (s t : ℂ) (δ : ZMod 2) (hre : 0 < (s + t + (δ.val : ℂ)).re) :
    zetaIntegralR s (stdTestR δ) (realChar δ t) = Complex.Gammaℝ (s + t + (δ.val : ℂ)) := by
  set w : ℂ := s + t + (δ.val : ℂ)
  -- Reduce to 2 * ∫_0^∞ via evenness, then substitute u = π x².
  have hae : (fun x : ℝ =>
      if hx : x ≠ 0 then stdTestR δ x * (realChar δ t (Units.mk0 x hx) : ℂ) * ((|x| : ℝ) : ℂ) ^ (s - 1) else 0) =ᵐ[volume]
      fun x : ℝ => ((|x| : ℝ) : ℂ) ^ (w - 1) * Complex.exp (-Real.pi * (x : ℂ) ^ 2) := by
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (by simp : (volume : Measure ℝ) {0} = 0)] with x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    rw [dite_eq_left hx, stdTestR, realChar_coe_eq_cpow]
    have hx_pos : 0 < |x| := abs_pos.mpr hx
    have hxs : (x : ℂ) ^ δ.val * signC x ^ δ.val = ((|x| : ℝ) : ℂ) ^ (δ.val : ℂ) := by
      rw [← mul_pow, signC_eq_div_abs hx, ← mul_div_assoc,
        show (x : ℂ) * (x : ℂ) = ((|x| : ℝ) : ℂ) ^ 2 by
          rw [← Complex.ofReal_pow, sq_abs]; push_cast; ring,
        sq, mul_div_cancel_right₀ _ (by exact_mod_cast hx_pos.ne'),
        Complex.cpow_natCast]
    have hpow : ((|x| : ℝ) : ℂ) ^ (δ.val : ℂ) * ((|x| : ℝ) : ℂ) ^ t * ((|x| : ℝ) : ℂ) ^ (s - 1) =
        ((|x| : ℝ) : ℂ) ^ (w - 1) := by
      rw [← Complex.cpow_add _ _ (by exact_mod_cast hx_pos.ne'),
        ← Complex.cpow_add _ _ (by exact_mod_cast hx_pos.ne')]
      congr 1; ring
    calc (x : ℂ) ^ δ.val * Complex.exp (-Real.pi * (x : ℂ) ^ 2) *
            (signC x ^ δ.val * ((|x| : ℝ) : ℂ) ^ t) * ((|x| : ℝ) : ℂ) ^ (s - 1)
        = ((x : ℂ) ^ δ.val * signC x ^ δ.val) * ((|x| : ℝ) : ℂ) ^ t *
            ((|x| : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-Real.pi * (x : ℂ) ^ 2) := by ring
      _ = ((|x| : ℝ) : ℂ) ^ (w - 1) * Complex.exp (-Real.pi * (x : ℂ) ^ 2) := by rw [hxs, hpow]
  rw [zetaIntegralR, integral_congr_ae hae]
  let φ : ℝ → ℝ := fun x => Real.pi * x ^ 2
  have hφ_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (2 * Real.pi * x) (Set.Ioi 0) x :=
    fun x _ => by
      simpa [φ, mul_assoc, mul_comm, mul_left_comm] using
        ((hasDerivAt_pow 2 x).const_mul Real.pi).hasDerivWithinAt
  have hφ_inj : Set.InjOn φ (Set.Ioi 0) := fun x hx y hy hxy => by
    have h1 : x ^ 2 = y ^ 2 := mul_left_cancel₀ Real.pi_ne_zero hxy
    nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy]
  have hφ_img : φ '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext u; constructor
    · rintro ⟨x, hx, rfl⟩; exact mul_pos Real.pi_pos (sq_pos_of_pos hx)
    · intro hu; refine ⟨Real.sqrt (u / Real.pi), Real.sqrt_pos.mpr (div_pos hu Real.pi_pos), ?_⟩
      simp [φ, Real.sq_sqrt (div_pos hu Real.pi_pos).le]; field_simp [Real.pi_ne_zero]
  have hint_pos : IntegrableOn (fun x : ℝ =>
      ((|x| : ℝ) : ℂ) ^ (w - 1) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)) (Set.Ioi 0) volume := by
    have hgamma : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (w.re / 2 - 1)) (Set.Ioi 0) volume :=
      Real.GammaIntegral_convergent (by linarith : 0 < w.re / 2)
    have hpull : IntegrableOn (fun x : ℝ =>
        |2 * Real.pi * x| • (Real.exp (-(φ x)) * (φ x) ^ (w.re / 2 - 1))) (Set.Ioi 0) volume :=
      (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj
        (fun u : ℝ => Real.exp (-u) * u ^ (w.re / 2 - 1))).mp
        (by rwa [hφ_img])
    have hnorm_eq : ∀ x ∈ Set.Ioi (0 : ℝ),
        ‖((|x| : ℝ) : ℂ) ^ (w - 1) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)‖ =
        (2 * Real.pi ^ (w.re / 2))⁻¹ *
          (|2 * Real.pi * x| • (Real.exp (-(φ x)) * (φ x) ^ (w.re / 2 - 1))) := by
      intro x hx
      have hxp : 0 < x := hx
      have hpip : 0 < Real.pi := Real.pi_pos
      rw [norm_mul, abs_of_pos hxp,
        Complex.norm_cpow_eq_rpow_re_of_pos hxp,
        show (w - 1).re = w.re - 1 by simp,
        Complex.norm_exp,
        show (-Real.pi * (x : ℂ) ^ 2).re = -(Real.pi * x ^ 2) by
          have : -(Real.pi : ℂ) * (x : ℂ) ^ 2 = ((-(Real.pi * x ^ 2) : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.ofReal_re],
        abs_of_pos (by positivity : 0 < 2 * Real.pi * x), smul_eq_mul]
      simp only [φ]
      rw [Real.mul_rpow hpip.le (sq_nonneg x),
        show (x ^ 2) ^ (w.re / 2 - 1) = x ^ (w.re - 2) by
          rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hxp.le]; congr 1; push_cast; ring]
      have hxpow : x * x ^ (w.re - 2) = x ^ (w.re - 1) := by
        conv_lhs => arg 1; rw [← Real.rpow_one x]
        rw [← Real.rpow_add hxp]; congr 1; ring
      have hpipow : Real.pi * Real.pi ^ (w.re / 2 - 1) = Real.pi ^ (w.re / 2) := by
        rw [show Real.pi * Real.pi ^ (w.re / 2 - 1) = Real.pi ^ (1 : ℝ) * Real.pi ^ (w.re / 2 - 1) by
          rw [Real.rpow_one], ← Real.rpow_add hpip]; congr 1; ring
      have hpi_ne : Real.pi ^ (w.re / 2) ≠ 0 := (Real.rpow_pos_of_pos hpip _).ne'
      calc x ^ (w.re - 1) * Real.exp (-(Real.pi * x ^ 2))
          = (2 * Real.pi ^ (w.re / 2))⁻¹ * (2 * (Real.pi * Real.pi ^ (w.re / 2 - 1)) * (x * x ^ (w.re - 2)) *
              Real.exp (-(Real.pi * x ^ 2))) := by
            rw [hpipow, hxpow]; field_simp [hpi_ne]
        _ = (2 * Real.pi ^ (w.re / 2))⁻¹ *
              (2 * Real.pi * x * (Real.exp (-(Real.pi * x ^ 2)) * (Real.pi ^ (w.re / 2 - 1) * x ^ (w.re - 2)))) := by
            ring
    refine (hpull.const_mul (2 * Real.pi ^ (w.re / 2))⁻¹).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul ?_ (by fun_prop)
      intro x hx
      have hxp : 0 < x := hx
      refine ContinuousAt.continuousWithinAt ?_
      exact (Complex.continuous_ofReal.comp continuous_abs).continuousAt.cpow
        continuousAt_const (Or.inl (by exact_mod_cast abs_pos.mpr hxp.ne'))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [hnorm_eq x hx]
  have hint_all : Integrable (fun x : ℝ =>
      ((|x| : ℝ) : ℂ) ^ (w - 1) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)) volume := by
    have hneg : IntegrableOn (fun x : ℝ =>
        ((|x| : ℝ) : ℂ) ^ (w - 1) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)) (Set.Iio 0) volume := by
      have := hint_pos.comp_neg
      convert this using 1
      · ext x; simp
      · ext x; simp
    have hcompl : IntegrableOn (fun x : ℝ =>
        ((|x| : ℝ) : ℂ) ^ (w - 1) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)) (Set.Ioi (0 : ℝ))ᶜ volume := by
      rw [Set.compl_Ioi]
      exact hneg.congr_set_ae Iio_ae_eq_Iic.symm
    exact integrableOn_univ.mp (by simpa [Set.union_compl_self] using hint_pos.union hcompl)
  have heven : ∫ x : ℝ, ((|x| : ℝ) : ℂ) ^ (w - 1) * Complex.exp (-Real.pi * (x : ℂ) ^ 2) =
      2 * ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (w - 1) * Complex.exp (-Real.pi * (x : ℂ) ^ 2) := by
    rw [← integral_add_compl measurableSet_Ioi hint_all]
    have hneg : ∫ x in (Set.Ioi (0 : ℝ))ᶜ, ((|x| : ℝ) : ℂ) ^ (w - 1) * Complex.exp (-Real.pi * (x : ℂ) ^ 2) =
        ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (w - 1) * Complex.exp (-Real.pi * (x : ℂ) ^ 2) := by
      have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic (0 : ℝ) := Set.compl_Ioi
      rw [hcompl]
      have hcomp := (integral_comp_neg_Ioi (0 : ℝ)
        (fun x : ℝ => ((|x| : ℝ) : ℂ) ^ (w - 1) * Complex.exp (-Real.pi * (x : ℂ) ^ 2))).symm
      rw [neg_zero] at hcomp
      rw [hcomp]
      refine setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) fun x hx => ?_
      simp [abs_of_pos hx]
    rw [hneg, show ∫ x in Set.Ioi (0 : ℝ), ((|x| : ℝ) : ℂ) ^ (w - 1) * Complex.exp (-Real.pi * (x : ℂ) ^ 2) =
        ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (w - 1) * Complex.exp (-Real.pi * (x : ℂ) ^ 2) from
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by simp [abs_of_pos hx], two_mul]
  rw [heven]
  -- Substitute u = π x² on (0, ∞).
  have hsub : 2 * ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (w - 1) * Complex.exp (-Real.pi * (x : ℂ) ^ 2) =
      (Real.pi : ℂ) ^ (-w / 2) * ∫ u in Set.Ioi (0 : ℝ),
        Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (w / 2 - 1) := by
    have hchange : ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (w / 2 - 1) =
        ∫ x in Set.Ioi (0 : ℝ), |2 * Real.pi * x| •
          (Complex.exp (-(φ x : ℂ)) * (φ x : ℂ) ^ (w / 2 - 1)) := by
      conv_lhs => rw [← hφ_img]
      exact integral_image_eq_integral_abs_deriv_smul
        (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) hφ_deriv hφ_inj
        (fun u : ℝ => Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (w / 2 - 1))
    rw [hchange, ← integral_const_mul, ← integral_const_mul]
    symm
    refine setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) fun x hx => ?_
    have hxp : 0 < x := hx
    have hpip : 0 < Real.pi := Real.pi_pos
    rw [abs_of_pos (by positivity : 0 < 2 * Real.pi * x), Complex.real_smul]
    simp only [φ]
    rw [show ((Real.pi * x ^ 2 : ℝ) : ℂ) = ((Real.pi : ℝ) : ℂ) * ((x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.mul_cpow_ofReal_nonneg hpip.le (sq_nonneg x),
      show ((x ^ 2 : ℝ) : ℂ) ^ (w / 2 - 1) = (x : ℂ) ^ (w - 2) by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (sq_pos_of_pos hxp).ne'),
          Complex.cpow_def_of_ne_zero (by exact_mod_cast hxp.ne')]
        congr 1; rw [← Complex.ofReal_log (sq_nonneg x), Real.log_pow,
          ← Complex.ofReal_log hxp.le]; push_cast; ring]
    have hpi_comb : (Real.pi : ℂ) ^ (-w / 2) * (Real.pi : ℂ) ^ (w / 2 - 1) = (Real.pi : ℂ)⁻¹ := by
      rw [← Complex.cpow_add _ _ (by exact_mod_cast hpip.ne')]
      simp [show -w / 2 + (w / 2 - 1) = -1 by ring, Complex.cpow_neg_one]
    have hx_comb : (x : ℂ) ^ (w - 1) = (x : ℂ) * (x : ℂ) ^ (w - 2) := by
      conv_rhs => arg 1; rw [← Complex.cpow_one (x : ℂ)]
      rw [← Complex.cpow_add _ _ (by exact_mod_cast hxp.ne')]
      congr 1; ring
    rw [hx_comb]
    push_cast
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpip.ne'
    have hexp_eq : Complex.exp (-((Real.pi : ℂ) * (x : ℂ) ^ 2)) =
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) := by rw [neg_mul]
    rw [hexp_eq]
    calc (Real.pi : ℂ) ^ (-w / 2) *
            (2 * (Real.pi : ℂ) * (x : ℂ) * (Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) *
              ((Real.pi : ℂ) ^ (w / 2 - 1) * (x : ℂ) ^ (w - 2))))
        = ((Real.pi : ℂ) ^ (-w / 2) * (Real.pi : ℂ) ^ (w / 2 - 1)) *
            (2 * (Real.pi : ℂ) * (x : ℂ) * (Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) *
              (x : ℂ) ^ (w - 2))) := by ring
      _ = (Real.pi : ℂ)⁻¹ *
            (2 * (Real.pi : ℂ) * (x : ℂ) * (Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) *
              (x : ℂ) ^ (w - 2))) := by rw [hpi_comb]
      _ = 2 * ((x : ℂ) * (x : ℂ) ^ (w - 2) * Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) := by
          field_simp [hpi_ne]
  rw [hsub, Complex.Gammaℝ_def, Complex.Gamma_eq_integral (by
    simpa [Complex.div_ofNat_re] using div_pos hre (by norm_num : (0 : ℝ) < 2))]
  congr 1; simp only [Complex.GammaIntegral]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [Complex.ofReal_exp, Complex.ofReal_neg]

/-- Explicit Mellin–Gamma evaluation over `ℂ`:
`Z(s, f_n, χ_{n, t}) = π Γ_ℂ(s + t + |n|/2)` for `Re(s + t + |n|/2) > 0` (Tate 1950, §2.5)
with `d×z = 2 dx dy / |z|²`. (The positive constant `π` cancels in the local functional equation.) -/
theorem zetaIntegralC_stdTestC (s t : ℂ) (n : ℤ)
    (hre : 0 < (s + t + (n.natAbs : ℂ) / 2).re) :
    zetaIntegralC s (stdTestC n) (complexChar n t) =
      (Real.pi : ℂ) * Complex.Gammaℂ (s + t + (n.natAbs : ℂ) / 2) := by
  set w : ℂ := s + t + (n.natAbs : ℂ) / 2
  have hae : (fun z : ℂ =>
      if hz : z ≠ 0 then stdTestC n z * (complexChar n t (Units.mk0 z hz) : ℂ) *
        ((Complex.normSq z : ℝ) : ℂ) ^ (s - 1) else 0) =ᵐ[volume]
      fun z : ℂ => ((‖z‖ : ℝ) : ℂ) ^ (2 * w - 2) * Complex.exp (-2 * Real.pi * (‖z‖ : ℂ) ^ 2) := by
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (by simp : (volume : Measure ℂ) {0} = 0)] with z hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
    rw [dite_eq_left hz, stdTestC, complexChar_coe_eq_cpow]
    have hnr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hnr_ne : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hnr_pos.ne'
    have hns_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
    have hang : (if 0 ≤ n then conj z ^ n.toNat else z ^ (-n).toNat) *
        (z / (‖z‖ : ℂ)) ^ n = ((‖z‖ : ℝ) : ℂ) ^ (n.natAbs : ℂ) := by
      by_cases hn : 0 ≤ n
      · rw [ite_eq_left hn]
        have hk : n = (n.natAbs : ℤ) := (Int.natAbs_of_nonneg hn).symm
        rw [show n.toNat = n.natAbs by omega, hk, zpow_natCast, Int.natAbs_natCast,
          div_pow, ← mul_div_assoc, ← mul_pow, Complex.conj_mul', Complex.cpow_natCast]
        have : (((‖z‖ : ℝ) : ℂ) ^ 2) ^ n.natAbs / ((‖z‖ : ℝ) : ℂ) ^ n.natAbs =
            ((‖z‖ : ℝ) : ℂ) ^ n.natAbs := by
          rw [sq, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hnr_ne)]
        simpa [pow_mul] using this
      · rw [ite_eq_right hn]
        have hk : (-n).toNat = n.natAbs := by omega
        have hn_eq : n = -(n.natAbs : ℤ) := by omega
        rw [hk, show (z / (‖z‖ : ℂ)) ^ n = ((‖z‖ : ℂ) / z) ^ n.natAbs by
          rw [hn_eq, zpow_neg, zpow_natCast, ← inv_pow, inv_div, Int.natAbs_neg, Int.natAbs_natCast]]
        rw [div_pow, ← mul_div_assoc, mul_comm (z ^ _), mul_div_cancel_right₀ _ (pow_ne_zero _ hz),
          Complex.cpow_natCast]
    have hrad : ((‖z‖ : ℝ) : ℂ) ^ (n.natAbs : ℂ) * ((Complex.normSq z : ℝ) : ℂ) ^ t *
        ((Complex.normSq z : ℝ) : ℂ) ^ (s - 1) = ((‖z‖ : ℝ) : ℂ) ^ (2 * w - 2) := by
      rw [mul_assoc, ← Complex.cpow_add _ _ (by exact_mod_cast hns_pos.ne')]
      have hsq : ((Complex.normSq z : ℝ) : ℂ) ^ (t + (s - 1)) = ((‖z‖ : ℝ) : ℂ) ^ (2 * (t + (s - 1))) := by
        rw [Complex.normSq_eq_norm_sq, Complex.cpow_def_of_ne_zero (by exact_mod_cast (sq_pos_of_pos hnr_pos).ne'),
          Complex.cpow_def_of_ne_zero hnr_ne]
        congr 1; rw [← Complex.ofReal_log (sq_nonneg _), Real.log_pow,
          ← Complex.ofReal_log hnr_pos.le]
        push_cast; ring
      rw [hsq, ← Complex.cpow_add _ _ hnr_ne]
      congr 1; ring
    have hns_cast : (Complex.normSq z : ℂ) = (‖z‖ : ℂ) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]; push_cast; rfl
    calc (if 0 ≤ n then conj z ^ n.toNat else z ^ (-n).toNat) *
            Complex.exp (-2 * Real.pi * (Complex.normSq z : ℂ)) *
            ((z / (‖z‖ : ℂ)) ^ n * ((Complex.normSq z : ℝ) : ℂ) ^ t) *
            ((Complex.normSq z : ℝ) : ℂ) ^ (s - 1)
        = ((if 0 ≤ n then conj z ^ n.toNat else z ^ (-n).toNat) * (z / (‖z‖ : ℂ)) ^ n) *
            ((Complex.normSq z : ℝ) : ℂ) ^ t * ((Complex.normSq z : ℝ) : ℂ) ^ (s - 1) *
            Complex.exp (-2 * Real.pi * (Complex.normSq z : ℂ)) := by ring
      _ = ((‖z‖ : ℝ) : ℂ) ^ (2 * w - 2) * Complex.exp (-2 * Real.pi * (‖z‖ : ℂ) ^ 2) := by
          rw [hang, hrad, hns_cast]
  rw [zetaIntegralC, integral_congr_ae hae]
  -- Transfer ℂ → ℝ × ℝ → polar coordinates.
  let g : ℝ → ℂ := fun r => (r : ℂ) ^ (2 * w - 1) * Complex.exp (-2 * Real.pi * (r : ℂ) ^ 2)
  have htr := Complex.volume_preserving_equiv_real_prod.integral_comp
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ => ((Real.sqrt (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) ^ (2 * w - 2) *
      Complex.exp (-2 * Real.pi * ((Real.sqrt (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) ^ 2))
  have hnorm_eq : ∀ z : ℂ, ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := fun z => by
    rw [← Real.sqrt_sq (norm_nonneg z), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring_nf
  have hcomp : ∫ z : ℂ, ((‖z‖ : ℝ) : ℂ) ^ (2 * w - 2) * Complex.exp (-2 * Real.pi * (‖z‖ : ℂ) ^ 2) =
      ∫ p : ℝ × ℝ, ((Real.sqrt (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) ^ (2 * w - 2) *
        Complex.exp (-2 * Real.pi * ((Real.sqrt (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) ^ 2) := by
    convert htr using 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp [Complex.measurableEquivRealProd, hnorm_eq z]
  rw [hcomp, ← integral_comp_polarCoord_symm]
  have hpol : ∫ p in polarCoord.target,
      p.1 • (((Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) : ℝ) : ℂ) ^ (2 * w - 2) *
        Complex.exp (-2 * Real.pi * ((Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) : ℝ) : ℂ) ^ 2)) =
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℂ)) * ∫ r in Set.Ioi (0 : ℝ), g r := by
    have hcongr : Set.EqOn
        (fun p : ℝ × ℝ => p.1 • (((Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) : ℝ) : ℂ) ^ (2 * w - 2) *
          Complex.exp (-2 * Real.pi * ((Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) : ℝ) : ℂ) ^ 2)))
        (fun p : ℝ × ℝ => g p.1 * (1 : ℂ)) polarCoord.target := by
      intro p hp
      dsimp only
      have hr : 0 < p.1 := hp.1
      have hsq : Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) = p.1 := by
        simp only [polarCoord_symm_apply]
        have : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
          calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
              = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
            _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        rw [this, Real.sqrt_sq hr.le]
      rw [hsq, Complex.real_smul, mul_one]
      simp only [g]
      rw [← mul_assoc]
      congr 1
      conv_rhs => rw [show 2 * w - 1 = 1 + (2 * w - 2) by ring,
        Complex.cpow_add _ _ (by exact_mod_cast hr.ne'), Complex.cpow_one]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr]
    rw [polarCoord_target, show (volume : Measure (ℝ × ℝ)).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) =
        ((volume : Measure ℝ).restrict (Set.Ioi 0)).prod ((volume : Measure ℝ).restrict (Set.Ioo (-Real.pi) Real.pi)) from
      (Measure.prod_restrict _ _).symm,
      MeasureTheory.integral_prod_mul (f := g) (g := fun _ : ℝ => (1 : ℂ)), mul_comm]
  rw [hpol]
  have htheta : (∫ θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℂ)) = (2 * Real.pi : ℂ) := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      Complex.real_smul]
    push_cast; ring
  rw [htheta, ← mul_assoc, show (2 : ℂ) * (2 * Real.pi : ℂ) = 4 * Real.pi by ring]
  -- Substitute u = 2π r² on (0, ∞).
  let φ : ℝ → ℝ := fun r => 2 * Real.pi * r ^ 2
  have hφ_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (4 * Real.pi * r) (Set.Ioi 0) r :=
    fun r _ => by
      convert ((hasDerivAt_pow 2 r).const_mul (2 * Real.pi)).hasDerivWithinAt using 1
      ring
  have hφ_inj : Set.InjOn φ (Set.Ioi 0) := fun x hx y hy hxy => by
    have h1 : x ^ 2 = y ^ 2 := mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hxy
    nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy]
  have hφ_img : φ '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext u; constructor
    · rintro ⟨r, hr, rfl⟩; exact mul_pos (by positivity) (sq_pos_of_pos hr)
    · intro hu
      refine ⟨Real.sqrt (u / (2 * Real.pi)),
        Real.sqrt_pos.mpr (div_pos hu (by positivity)), ?_⟩
      change 2 * Real.pi * (Real.sqrt (u / (2 * Real.pi))) ^ 2 = u
      rw [Real.sq_sqrt (div_pos hu (by positivity)).le]
      field_simp [Real.pi_ne_zero]
  have hsub : (4 * Real.pi : ℂ) * ∫ r in Set.Ioi (0 : ℝ), g r =
      (2 * Real.pi : ℂ) * ((2 * Real.pi : ℂ) ^ (-w) * ∫ u in Set.Ioi (0 : ℝ),
        Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (w - 1)) := by
    have hchange : ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (w - 1) =
        ∫ r in Set.Ioi (0 : ℝ), |4 * Real.pi * r| •
          (Complex.exp (-(φ r : ℂ)) * (φ r : ℂ) ^ (w - 1)) := by
      conv_lhs => rw [← hφ_img]
      exact integral_image_eq_integral_abs_deriv_smul
        (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) hφ_deriv hφ_inj
        (fun u : ℝ => Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (w - 1))
    rw [hchange, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    symm
    refine setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) fun r hr => ?_
    have hrp : 0 < r := hr
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [abs_of_pos (by positivity : 0 < 4 * Real.pi * r), Complex.real_smul]
    simp only [φ, g]
    have hpow_r : ((2 * Real.pi * r ^ 2 : ℝ) : ℂ) ^ (w - 1) =
        ((2 * Real.pi : ℝ) : ℂ) ^ (w - 1) * (r : ℂ) ^ (2 * w - 2) := by
      rw [show ((2 * Real.pi * r ^ 2 : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.mul_cpow_ofReal_nonneg h2pi.le (sq_nonneg r)]
      congr 1
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (sq_pos_of_pos hrp).ne'),
        Complex.cpow_def_of_ne_zero (by exact_mod_cast hrp.ne')]
      congr 1; rw [← Complex.ofReal_log (sq_nonneg r), Real.log_pow,
        ← Complex.ofReal_log hrp.le]
      push_cast; ring
    rw [hpow_r]
    have hpi_comb : (2 * Real.pi : ℂ) ^ (-w) * (2 * Real.pi : ℂ) ^ (w - 1) = (2 * Real.pi : ℂ)⁻¹ := by
      rw [← Complex.cpow_add _ _ (by exact_mod_cast h2pi.ne')]
      simp [show -w + (w - 1) = -1 by ring, Complex.cpow_neg_one]
    have hr_comb : (r : ℂ) ^ (2 * w - 1) = (r : ℂ) * (r : ℂ) ^ (2 * w - 2) := by
      conv_rhs => arg 1; rw [← Complex.cpow_one (r : ℂ)]
      rw [← Complex.cpow_add _ _ (by exact_mod_cast hrp.ne')]
      congr 1; ring
    rw [hr_comb]
    push_cast
    have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi.ne'
    have hexp_eq : Complex.exp (-((2 * Real.pi : ℂ) * (r : ℂ) ^ 2)) =
        Complex.exp (-2 * (Real.pi : ℂ) * (r : ℂ) ^ 2) := by
      congr 1; ring
    rw [hexp_eq]
    calc (2 * Real.pi : ℂ) * ((2 * Real.pi : ℂ) ^ (-w) * (4 * (Real.pi : ℂ) * (r : ℂ) *
            (Complex.exp (-2 * (Real.pi : ℂ) * (r : ℂ) ^ 2) * ((2 * Real.pi : ℂ) ^ (w - 1) * (r : ℂ) ^ (2 * w - 2)))))
        = (2 * Real.pi : ℂ) * (((2 * Real.pi : ℂ) ^ (-w) * (2 * Real.pi : ℂ) ^ (w - 1)) * (4 * (Real.pi : ℂ) * (r : ℂ) *
            (Complex.exp (-2 * (Real.pi : ℂ) * (r : ℂ) ^ 2) * (r : ℂ) ^ (2 * w - 2)))) := by ring
      _ = (2 * Real.pi : ℂ) * ((2 * Real.pi : ℂ)⁻¹ * (4 * (Real.pi : ℂ) * (r : ℂ) *
            (Complex.exp (-2 * (Real.pi : ℂ) * (r : ℂ) ^ 2) * (r : ℂ) ^ (2 * w - 2)))) := by rw [hpi_comb]
      _ = 4 * (Real.pi : ℂ) * ((r : ℂ) * (r : ℂ) ^ (2 * w - 2) * Complex.exp (-2 * (Real.pi : ℂ) * (r : ℂ) ^ 2)) := by
          field_simp [h2pi_ne]
  rw [hsub, Complex.Gammaℂ_def, Complex.Gamma_eq_integral hre]
  simp only [Complex.GammaIntegral]
  have hI : ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (w - 1) =
      ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) : ℂ) * (x : ℂ) ^ (w - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [Complex.ofReal_exp, Complex.ofReal_neg]
  rw [hI]
  ring

/-! ### Scaling of zeta integrals under `ψ_{F, a}` -/

lemma zetaIntegralR_fourier_scale (s : ℂ) (a : ℝˣ) (f : ℝ → ℂ) (δ : ZMod 2) (t : ℂ) :
    zetaIntegralR (1 - s) (fourierR a f) (realChar δ t)⁻¹ =
      (realChar δ (s + t - 1 / 2) a : ℂ) *
        zetaIntegralR (1 - s) (fourierR 1 f) (realChar δ (-t)) := by
  have hchar_inv : ∀ x : ℝˣ, ((realChar δ t)⁻¹ x : ℂ) = (realChar δ (-t) x : ℂ) := fun x => by
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, realChar_coe, realChar_coe, mul_inv,
      ← Complex.exp_neg, show (signC (x : ℝ) ^ δ.val)⁻¹ = signC (x : ℝ) ^ δ.val by
        have hsq : signC (x : ℝ) ^ δ.val * signC (x : ℝ) ^ δ.val = 1 := by
          rw [← mul_pow, ← sq, signC_sq, one_pow]
        exact inv_eq_of_mul_eq_one_left hsq]
    ring_nf
  have hchange := Measure.integral_comp_mul_left
    (fun y : ℝ => if hy : y ≠ 0 then
      fourierR 1 f y * (realChar δ (-t) (Units.mk0 y hy) : ℂ) * ((|y| : ℝ) : ℂ) ^ ((1 - s) - 1) else 0)
    (a : ℝ)
  have ha_abs_pos : 0 < |(a : ℝ)| := abs_pos.mpr a.ne_zero
  rw [zetaIntegralR, zetaIntegralR]
  have hrew : (fun x : ℝ => if hx : x ≠ 0 then
      fourierR a f x * ((realChar δ t)⁻¹ (Units.mk0 x hx) : ℂ) * ((|x| : ℝ) : ℂ) ^ ((1 - s) - 1) else 0) =
      fun x : ℝ => ((Real.sqrt |(a : ℝ)| : ℂ) * (realChar δ t a : ℂ) * ((|(a : ℝ)| : ℝ) : ℂ) ^ s) *
        (if hax : (a : ℝ) * x ≠ 0 then
          fourierR 1 f ((a : ℝ) * x) * (realChar δ (-t) (Units.mk0 ((a : ℝ) * x) hax) : ℂ) *
            ((|(a : ℝ) * x| : ℝ) : ℂ) ^ ((1 - s) - 1) else 0) := by
    ext x
    by_cases hx : x = 0
    · subst hx; simp
    · have hax : (a : ℝ) * x ≠ 0 := mul_ne_zero a.ne_zero hx
      rw [dite_eq_left hx, dite_eq_left hax, fourierR_scale, hchar_inv]
      have hmul_char : (realChar δ (-t) (Units.mk0 ((a : ℝ) * x) hax) : ℂ) =
          (realChar δ (-t) a : ℂ) * (realChar δ (-t) (Units.mk0 x hx) : ℂ) := by
        rw [show Units.mk0 ((a : ℝ) * x) hax = a * Units.mk0 x hx by ext; rfl, map_mul, Units.val_mul]
      have hprod_a : (realChar δ t a : ℂ) * (realChar δ (-t) a : ℂ) = 1 := by
        rw [realChar_coe, realChar_coe,
          show signC (a : ℝ) ^ δ.val * Complex.exp (t * Real.log |(a : ℝ)|) *
              (signC (a : ℝ) ^ δ.val * Complex.exp (-t * Real.log |(a : ℝ)|)) =
            (signC (a : ℝ) ^ δ.val * signC (a : ℝ) ^ δ.val) *
              (Complex.exp (t * Real.log |(a : ℝ)|) * Complex.exp (-t * Real.log |(a : ℝ)|)) by ring,
          ← mul_pow, ← sq, signC_sq, one_pow, one_mul, ← Complex.exp_add]
        simp
      rw [hmul_char, abs_mul,
        show ((|(a : ℝ)| * |x| : ℝ) : ℂ) = ((|(a : ℝ)| : ℝ) : ℂ) * ((|x| : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_cpow_ofReal_nonneg ha_abs_pos.le (abs_nonneg x),
        show (1 - s) - 1 = -s by ring]
      have hpow_a : ((|(a : ℝ)| : ℝ) : ℂ) ^ s * ((|(a : ℝ)| : ℝ) : ℂ) ^ (-s) = 1 := by
        rw [← Complex.cpow_add _ _ (by exact_mod_cast ha_abs_pos.ne'), add_neg_cancel, Complex.cpow_zero]
      calc (Real.sqrt |(a : ℝ)| : ℂ) * fourierR 1 f ((a : ℝ) * x) *
              (realChar δ (-t) (Units.mk0 x hx) : ℂ) * ((|x| : ℝ) : ℂ) ^ (-s)
          = (Real.sqrt |(a : ℝ)| : ℂ) * ((realChar δ t a : ℂ) * (realChar δ (-t) a : ℂ)) *
              (((|(a : ℝ)| : ℝ) : ℂ) ^ s * ((|(a : ℝ)| : ℝ) : ℂ) ^ (-s)) *
              (fourierR 1 f ((a : ℝ) * x) * (realChar δ (-t) (Units.mk0 x hx) : ℂ) * ((|x| : ℝ) : ℂ) ^ (-s)) := by
            rw [hprod_a, hpow_a]; ring
        _ = _ := by ring
  rw [hrew, integral_const_mul, hchange, Complex.real_smul, abs_inv, ← mul_assoc]
  congr 1
  rw [realChar_coe_eq_cpow, realChar_coe_eq_cpow]
  have hsqrt : (Real.sqrt |(a : ℝ)| : ℂ) * ((|(a : ℝ)| : ℝ) : ℂ) ^ s * ((|(a : ℝ)|⁻¹ : ℝ) : ℂ) =
      ((|(a : ℝ)| : ℝ) : ℂ) ^ (s - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha_abs_pos.le,
      show ((|(a : ℝ)|⁻¹ : ℝ) : ℂ) = ((|(a : ℝ)| : ℝ) : ℂ) ^ (-1 : ℂ) by
        rw [Complex.cpow_neg_one]; push_cast; rfl,
      ← Complex.cpow_add _ _ (by exact_mod_cast ha_abs_pos.ne'),
      ← Complex.cpow_add _ _ (by exact_mod_cast ha_abs_pos.ne')]
    congr 1; push_cast; ring
  have hpow : ((|(a : ℝ)| : ℝ) : ℂ) ^ t * ((|(a : ℝ)| : ℝ) : ℂ) ^ (s - 1 / 2) =
      ((|(a : ℝ)| : ℝ) : ℂ) ^ (s + t - 1 / 2) := by
    rw [← Complex.cpow_add _ _ (by exact_mod_cast ha_abs_pos.ne')]; congr 1; ring
  calc (Real.sqrt |(a : ℝ)| : ℂ) * (signC (a : ℝ) ^ δ.val * ((|(a : ℝ)| : ℝ) : ℂ) ^ t) *
          ((|(a : ℝ)| : ℝ) : ℂ) ^ s * ((|(a : ℝ)|⁻¹ : ℝ) : ℂ)
      = signC (a : ℝ) ^ δ.val * ((|(a : ℝ)| : ℝ) : ℂ) ^ t *
          ((Real.sqrt |(a : ℝ)| : ℂ) * ((|(a : ℝ)| : ℝ) : ℂ) ^ s * ((|(a : ℝ)|⁻¹ : ℝ) : ℂ)) := by ring
    _ = signC (a : ℝ) ^ δ.val * ((|(a : ℝ)| : ℝ) : ℂ) ^ (s + t - 1 / 2) := by
        rw [hsqrt, mul_assoc, hpow]

lemma zetaIntegralC_fourier_scale (s : ℂ) (a : ℂˣ) (f : ℂ → ℂ) (n : ℤ) (t : ℂ) :
    zetaIntegralC (1 - s) (fourierC a f) (complexChar n t)⁻¹ =
      (complexChar n (s + t - 1 / 2) a : ℂ) *
        zetaIntegralC (1 - s) (fourierC 1 f) (complexChar (-n) (-t)) := by
  have hchar_inv : ∀ z : ℂˣ, ((complexChar n t)⁻¹ z : ℂ) = (complexChar (-n) (-t) z : ℂ) := fun z => by
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, complexChar_coe, complexChar_coe,
      mul_inv, ← zpow_neg, ← Complex.exp_neg]
    congr 2; ring
  have ha_pos : 0 < Complex.normSq (a : ℂ) := Complex.normSq_pos.mpr a.ne_zero
  have ha_norm_pos : 0 < ‖(a : ℂ)‖ := norm_pos_iff.mpr a.ne_zero
  -- Change of variables w = a * z in Lebesgue measure on ℂ has Jacobian |a|² = Complex.normSq a.
  have hjacob : ∀ g : ℂ → ℂ, ∫ z : ℂ, g ((a : ℂ) * z) = ((Complex.normSq (a : ℂ))⁻¹ : ℝ) • ∫ w : ℂ, g w := by
    intro g
    let L : ℂ →L[ℝ] ℂ :=
      { toFun := fun z => (a : ℂ) * z
        map_add' := mul_add _
        map_smul' := fun r z => by simp [Complex.real_smul, mul_left_comm]
        cont := continuous_const.mul continuous_id }
    have hdet : L.det = Complex.normSq (a : ℂ) := by
      let b := Complex.basisOneI
      change LinearMap.det L.toLinearMap = Complex.normSq (a : ℂ)
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      have h0 : b 0 = 1 := by simp [b]
      have h1 : b 1 = Complex.I := by simp [b]
      have hrepr : ∀ z : ℂ, b.repr z 0 = z.re ∧ b.repr z 1 = z.im := fun z =>
        ⟨by simp [b], by simp [b]⟩
      simp only [LinearMap.toMatrix_apply, h0, h1]
      change (b.repr ((a : ℂ) * 1) 0) * (b.repr ((a : ℂ) * Complex.I) 1) -
        (b.repr ((a : ℂ) * Complex.I) 0) * (b.repr ((a : ℂ) * 1) 1) = Complex.normSq (a : ℂ)
      rw [(hrepr _).1, (hrepr _).2, (hrepr _).1, (hrepr _).2]
      simp [Complex.normSq]
    have hf_inj : Set.InjOn L Set.univ := fun z₁ _ z₂ _ h =>
      mul_left_cancel₀ a.ne_zero h
    have hf_img : L '' Set.univ = Set.univ := by
      ext w; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      exact ⟨(a : ℂ)⁻¹ * w, mul_inv_cancel_left₀ a.ne_zero w⟩
    have hcomp := integral_image_eq_integral_abs_det_fderiv_smul (μ := (volume : Measure ℂ))
      MeasurableSet.univ (fun z _ => L.hasFDerivAt.hasFDerivWithinAt) hf_inj g
    rw [hf_img, setIntegral_univ, setIntegral_univ] at hcomp
    simp only [hdet, abs_of_pos ha_pos, integral_smul] at hcomp
    rw [hcomp, smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul]
    rfl
  rw [zetaIntegralC, zetaIntegralC]
  have hrew : (fun z : ℂ => if hz : z ≠ 0 then
      fourierC a f z * ((complexChar n t)⁻¹ (Units.mk0 z hz) : ℂ) *
        ((Complex.normSq z : ℝ) : ℂ) ^ ((1 - s) - 1) else 0) =
      fun z : ℂ => ((‖(a : ℂ)‖ : ℂ) * (complexChar n t a : ℂ) * ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ s) *
        (if haz : (a : ℂ) * z ≠ 0 then
          fourierC 1 f ((a : ℂ) * z) * (complexChar (-n) (-t) (Units.mk0 ((a : ℂ) * z) haz) : ℂ) *
            ((Complex.normSq ((a : ℂ) * z) : ℝ) : ℂ) ^ ((1 - s) - 1) else 0) := by
    ext z
    by_cases hz : z = 0
    · subst hz; simp
    · have haz : (a : ℂ) * z ≠ 0 := mul_ne_zero a.ne_zero hz
      rw [dite_eq_left hz, dite_eq_left haz, fourierC_scale, hchar_inv]
      have hmul_char : (complexChar (-n) (-t) (Units.mk0 ((a : ℂ) * z) haz) : ℂ) =
          (complexChar (-n) (-t) a : ℂ) * (complexChar (-n) (-t) (Units.mk0 z hz) : ℂ) := by
        rw [show Units.mk0 ((a : ℂ) * z) haz = a * Units.mk0 z hz by ext; rfl, map_mul, Units.val_mul]
      have hprod_a : (complexChar n t a : ℂ) * (complexChar (-n) (-t) a : ℂ) = 1 := by
        have := hchar_inv a
        rw [MonoidHom.inv_apply] at this
        rw [← this, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [hmul_char, Complex.normSq_mul,
        show ((Complex.normSq (a : ℂ) * Complex.normSq z : ℝ) : ℂ) =
          ((Complex.normSq (a : ℂ) : ℝ) : ℂ) * ((Complex.normSq z : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_cpow_ofReal_nonneg ha_pos.le (Complex.normSq_pos.mpr hz).le,
        show (1 - s) - 1 = -s by ring]
      have hpow_a : ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ s * ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ (-s) = 1 := by
        rw [← Complex.cpow_add _ _ (by exact_mod_cast ha_pos.ne'), add_neg_cancel, Complex.cpow_zero]
      calc (‖(a : ℂ)‖ : ℂ) * fourierC 1 f ((a : ℂ) * z) *
              (complexChar (-n) (-t) (Units.mk0 z hz) : ℂ) * ((Complex.normSq z : ℝ) : ℂ) ^ (-s)
          = (‖(a : ℂ)‖ : ℂ) * ((complexChar n t a : ℂ) * (complexChar (-n) (-t) a : ℂ)) *
              (((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ s * ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ (-s)) *
              (fourierC 1 f ((a : ℂ) * z) * (complexChar (-n) (-t) (Units.mk0 z hz) : ℂ) *
                ((Complex.normSq z : ℝ) : ℂ) ^ (-s)) := by rw [hprod_a, hpow_a]; ring
        _ = _ := by ring
  rw [hrew, integral_const_mul,
    hjacob (fun w => if hw : w ≠ 0 then
      fourierC 1 f w * (complexChar (-n) (-t) (Units.mk0 w hw) : ℂ) *
        ((Complex.normSq w : ℝ) : ℂ) ^ ((1 - s) - 1) else 0),
    Complex.real_smul]
  have hfactor : (‖(a : ℂ)‖ : ℂ) * (complexChar n t a : ℂ) * ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ s *
      ((Complex.normSq (a : ℂ))⁻¹ : ℝ) = (complexChar n (s + t - 1 / 2) a : ℂ) := by
    rw [complexChar_coe_eq_cpow, complexChar_coe_eq_cpow]
    have hnorm_half : (‖(a : ℂ)‖ : ℂ) = ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
      rw [Complex.normSq_eq_norm_sq, Complex.cpow_def_of_ne_zero (by exact_mod_cast (sq_pos_of_pos ha_norm_pos).ne'),
        ← Complex.ofReal_log (sq_nonneg _), Real.log_pow,
        show (((2 : ℕ) * Real.log ‖(a : ℂ)‖ : ℝ) : ℂ) * (1 / 2 : ℂ) = (Real.log ‖(a : ℂ)‖ : ℂ) by
          push_cast; ring,
        ← Complex.ofReal_exp, Real.exp_log ha_norm_pos]
    have hinv_neg1 : (((Complex.normSq (a : ℂ))⁻¹ : ℝ) : ℂ) = ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ (-1 : ℂ) := by
      rw [Complex.cpow_neg_one]; push_cast; rfl
    rw [hnorm_half, hinv_neg1]
    have hcomb : ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ t *
        ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ s *
        ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ (-1 : ℂ) =
        ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ (s + t - 1 / 2) := by
      rw [← Complex.cpow_add _ _ (by exact_mod_cast ha_pos.ne'),
        ← Complex.cpow_add _ _ (by exact_mod_cast ha_pos.ne'),
        ← Complex.cpow_add _ _ (by exact_mod_cast ha_pos.ne')]
      congr 1; ring
    have hnorm_eq_cpow : (‖(a : ℂ)‖ : ℂ) = ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ (1 / 2 : ℂ) := hnorm_half
    calc ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
            (((a : ℂ) / ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ (1 / 2 : ℂ)) ^ n * ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ t) *
            ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ s * ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ (-1 : ℂ)
        = ((a : ℂ) / ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ (1 / 2 : ℂ)) ^ n *
            (((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ t *
              ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ s * ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ (-1 : ℂ)) := by ring
      _ = ((a : ℂ) / ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ (1 / 2 : ℂ)) ^ n *
            ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ (s + t - 1 / 2) := by
          rw [hcomb]
  have hI_eq : ∫ w : ℂ, (if hw : w ≠ 0 then
      fourierC 1 f w * (complexChar (-n) (-t) (Units.mk0 w hw) : ℂ) *
        ((Complex.normSq w : ℝ) : ℂ) ^ ((1 - s) - 1) else 0) =
      ∫ z : ℂ, (if hz : z ≠ 0 then
        fourierC 1 f z * (complexChar (-n) (-t) (Units.mk0 z hz) : ℂ) *
          ((Complex.normSq z : ℝ) : ℂ) ^ ((1 - s) - 1) else 0) := rfl
  set I := ∫ w : ℂ, (if hw : w ≠ 0 then
      fourierC 1 f w * (complexChar (-n) (-t) (Units.mk0 w hw) : ℂ) *
        ((Complex.normSq w : ℝ) : ℂ) ^ ((1 - s) - 1) else 0)
  calc 2 * ((‖(a : ℂ)‖ : ℂ) * (complexChar n t a : ℂ) * ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ s *
          (((Complex.normSq (a : ℂ))⁻¹ : ℝ) * I))
      = ((‖(a : ℂ)‖ : ℂ) * (complexChar n t a : ℂ) * ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ s *
          ((Complex.normSq (a : ℂ))⁻¹ : ℝ)) * (2 * I) := by ring
    _ = (complexChar n (s + t - 1 / 2) a : ℂ) * (2 * I) := by rw [hfactor]

/-! ### Explicit local functional equations on standard test functions (Tate 1950, §2.5) -/

/-- Explicit local functional equation on `stdTestR` for all `a ∈ ℝˣ` on the convergence strip
`-(δ + Re τ) < Re s < 1 + δ - Re τ` (Tate 1950, §2.5; real case). -/
theorem zetaIntegralR_stdTestR_functional_eq (s τ : ℂ) (δ : ZMod 2) (a : ℝˣ)
    (h1 : 0 < (s + τ + (δ.val : ℂ)).re)
    (h2 : 0 < ((1 - s) + (-τ) + (δ.val : ℂ)).re) :
    zetaIntegralR (1 - s) (fourierR a (stdTestR δ)) (realChar δ τ)⁻¹ =
      gammaFactorIrredR1 δ τ s a * zetaIntegralR s (stdTestR δ) (realChar δ τ) := by
  rw [zetaIntegralR_fourier_scale]
  have hpull : zetaIntegralR (1 - s) (fourierR 1 (stdTestR δ)) (realChar δ (-τ)) =
      Complex.I ^ δ.val * zetaIntegralR (1 - s) (stdTestR δ) (realChar δ (-τ)) := by
    rw [zetaIntegralR, zetaIntegralR, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x = 0
    · subst hx; simp
    · dsimp only
      rw [dite_eq_left hx, dite_eq_left hx, fourierR_stdTestR]; ring
  rw [hpull, zetaIntegralR_stdTestR (1 - s) (-τ) δ h2, zetaIntegralR_stdTestR s τ δ h1,
    gammaFactorIrredR1, epsFactorIrredR1, LFactorIrredR1, LFactorIrredR1]
  have hL_ne : Complex.Gammaℝ (s + τ + (δ.val : ℂ)) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos h1
  field_simp [hL_ne]

/-- Explicit local functional equation on `stdTestC` for all `a ∈ ℂˣ` on the convergence strip
`-|n|/2 - Re τ < Re s < 1 + |n|/2 - Re τ` (Tate 1950, §2.5; complex case). -/
theorem zetaIntegralC_stdTestC_functional_eq (s τ : ℂ) (n : ℤ) (a : ℂˣ)
    (h1 : 0 < (s + τ + (n.natAbs : ℂ) / 2).re)
    (h2 : 0 < ((1 - s) + (-τ) + ((-n).natAbs : ℂ) / 2).re) :
    zetaIntegralC (1 - s) (fourierC a (stdTestC n)) (complexChar n τ)⁻¹ =
      gammaFactorIrredC n τ s a * zetaIntegralC s (stdTestC n) (complexChar n τ) := by
  rw [zetaIntegralC_fourier_scale]
  have hpull : zetaIntegralC (1 - s) (fourierC 1 (stdTestC n)) (complexChar (-n) (-τ)) =
      Complex.I ^ n.natAbs * zetaIntegralC (1 - s) (stdTestC (-n)) (complexChar (-n) (-τ)) := by
    rw [zetaIntegralC, zetaIntegralC]
    have hmul : ∫ z : ℂ, (if hz : z ≠ 0 then
          fourierC 1 (stdTestC n) z * (complexChar (-n) (-τ) (Units.mk0 z hz) : ℂ) *
            ((Complex.normSq z : ℝ) : ℂ) ^ ((1 - s) - 1) else 0) =
        Complex.I ^ n.natAbs * ∫ z : ℂ, (if hz : z ≠ 0 then
          stdTestC (-n) z * (complexChar (-n) (-τ) (Units.mk0 z hz) : ℂ) *
            ((Complex.normSq z : ℝ) : ℂ) ^ ((1 - s) - 1) else 0) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      by_cases hz : z = 0
      · subst hz; simp
      · dsimp only
        rw [dite_eq_left hz, dite_eq_left hz, fourierC_stdTestC]; ring
    rw [hmul]; ring
  rw [hpull, zetaIntegralC_stdTestC (1 - s) (-τ) (-n) h2, zetaIntegralC_stdTestC s τ n h1,
    gammaFactorIrredC, epsFactorIrredC, LFactorIrredC, LFactorIrredC, Int.natAbs_neg]
  have hL_ne : Complex.Gammaℂ (s + τ + (n.natAbs : ℂ) / 2) ≠ 0 := by
    change LFactorIrredC n τ s ≠ 0
    exact LFactorIrredC_ne_zero_of_re_pos n τ s h1
  field_simp [hL_ne]
  rw [show ((s + τ) * 2 + (n.natAbs : ℂ)) / 2 = s + τ + (n.natAbs : ℂ) / 2 by ring,
    mul_div_cancel_right₀ _ hL_ne]

/-! ### Schwartzness of `fourierR 1 f` and `fourierC 1 f` -/

/-- `fourierR 1 f` as a Schwartz function (via `𝓕 f (-y)`). -/
noncomputable def fourierRSchwartz (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)
    (SchwartzMap.fourierTransformCLM ℂ f)

lemma fourierRSchwartz_apply (f : 𝓢(ℝ, ℂ)) (y : ℝ) :
    fourierRSchwartz f y = fourierR 1 f y := by
  change (𝓕 f) (-y) = fourierR 1 f y
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, fourierR_eq_integral_volume]
  simp only [Units.val_one, abs_one, Real.sqrt_one, Complex.ofReal_one, one_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [TruthMines.Core.NumberTheory.Arith.Thesis.phase_def, Circle.smul_def, smul_eq_mul,
    mul_comm (f x), Real.fourierChar_apply]
  congr 1; congr 1
  simp only [Real.inner_apply]; push_cast; ring

private lemma orthonormalBasisOneI_measurePreserving :
    MeasurePreserving Complex.orthonormalBasisOneI.repr.symm volume volume := by
  let e1 : EuclideanSpace ℝ (Fin 2) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  let e2 : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  let e3 : (ℝ × ℝ) ≃ᵐ ℂ := Complex.measurableEquivRealProd.symm
  have h1 : MeasurePreserving e1 volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have h2 : MeasurePreserving e2 volume volume :=
    volume_preserving_finTwoArrow ℝ
  have h3 : MeasurePreserving e3 volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm _
  have heq : (Complex.orthonormalBasisOneI.repr.symm : EuclideanSpace ℝ (Fin 2) → ℂ) = e3 ∘ e2 ∘ e1 := by
    ext1 p; apply Complex.ext <;>
      simp [Complex.orthonormalBasisOneI_repr_symm_apply, e1, e2, e3, Complex.measurableEquivRealProd]
  rw [heq]
  exact h3.comp (h2.comp h1)

/-- `fourierC 1 f` as a Schwartz function, built on Mathlib's `Complex.orthonormalBasisOneI`. -/
noncomputable def fourierCSchwartz (f : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) :=
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f
  let sm : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (-2 : ℝ) (by norm_num))
  let T : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Complex.conjCLE.trans e.symm).trans sm
  (2 : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ T (SchwartzMap.fourierTransformCLM ℂ g)

lemma fourierCSchwartz_apply (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    fourierCSchwartz f w = fourierC 1 f w := by
  rw [fourierC_eq_integral_volume]
  simp only [Units.val_one, norm_one, Complex.ofReal_one, one_mul,
    fourierCSchwartz, smul_apply, smul_eq_mul,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.fourierTransformCLM_apply]
  congr 1
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  have hcomp := orthonormalBasisOneI_measurePreserving.integral_comp
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.measurableEmbedding
    (fun z : ℂ => f z * psiC (z * w))
  rw [← hcomp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [Circle.smul_def, smul_eq_mul, mul_comm, Real.fourierChar_apply, psiC_apply,
    TruthMines.Core.NumberTheory.Arith.Thesis.phase_def]
  congr 1; congr 1
  have hinner : inner ℝ p ((-2 : ℝ) • Complex.orthonormalBasisOneI.repr (conj w)) =
      -2 * (Complex.orthonormalBasisOneI.repr.symm p * w).re := by
    rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
    have hsym : Complex.orthonormalBasisOneI.repr (conj w) = WithLp.toLp 2 ![w.re, -w.im] := by
      ext i; fin_cases i <;> simp [Complex.orthonormalBasisOneI_repr_apply]
    have hp_val : Complex.orthonormalBasisOneI.repr.symm p = (p.ofLp 0 : ℂ) + (p.ofLp 1 : ℂ) * Complex.I := by
      simp [Complex.orthonormalBasisOneI_repr_symm_apply]
    rw [hsym, hp_val]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.mul_re,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [show ((Complex.conjCLE.trans Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.symm).trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (-2 : ℝ) (by norm_num)))) w =
      (-2 : ℝ) • Complex.orthonormalBasisOneI.repr (conj w) from rfl, hinner]
  push_cast; ring

/-! ### Absolute convergence of zeta integrals for Schwartz functions -/

lemma schwartz_bound (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖x‖ ^ k * ‖f x‖ ≤ C := by
  refine ⟨max 0 (SchwartzMap.seminorm ℝ k 0 f), le_max_left _ _, fun x => ?_⟩
  have h := SchwartzMap.le_seminorm ℝ k 0 f x
  rw [norm_iteratedFDeriv_zero] at h
  exact h.trans (le_max_right _ _)

lemma schwartz_boundC (f : 𝓢(ℂ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ^ k * ‖f z‖ ≤ C := by
  refine ⟨max 0 (SchwartzMap.seminorm ℝ k 0 f), le_max_left _ _, fun z => ?_⟩
  have h := SchwartzMap.le_seminorm ℝ k 0 f z
  rw [norm_iteratedFDeriv_zero] at h
  exact h.trans (le_max_right _ _)

lemma integrable_zetaIntegralR (f : 𝓢(ℝ, ℂ)) (s τ : ℂ) (δ : ZMod 2)
    (hre : 0 < (s + τ).re) :
    Integrable (fun x : ℝ => if hx : x ≠ 0 then
      f x * (realChar δ τ (Units.mk0 x hx) : ℂ) * ((|x| : ℝ) : ℂ) ^ (s - 1) else 0) volume := by
  set α : ℝ := (s + τ).re
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := schwartz_bound f 0
  obtain ⟨N, hN⟩ := exists_nat_gt (α + 1)
  obtain ⟨CN, hCN_nn, hCN⟩ := schwartz_bound f N
  have hnorm_le : ∀ x : ℝ,
      ‖if hx : x ≠ 0 then f x * (realChar δ τ (Units.mk0 x hx) : ℂ) * ((|x| : ℝ) : ℂ) ^ (s - 1) else 0‖ ≤
        if |x| ≤ 1 then C₀ * |x| ^ (α - 1) else CN * |x| ^ (-2 : ℝ) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp only [ne_eq, not_true_eq_false, ↓reduceDIte, norm_zero, abs_zero, zero_le_one, ↓reduceIte]
      exact mul_nonneg hC₀_nn (Real.rpow_nonneg le_rfl _)
    · have hxp : 0 < |x| := abs_pos.mpr hx
      rw [dite_eq_left hx, norm_mul, norm_mul, realChar_coe_eq_cpow]
      dsimp only [Units.val_mk0]
      rw [norm_mul, norm_pow,
        Complex.norm_cpow_eq_rpow_re_of_pos hxp, Complex.norm_cpow_eq_rpow_re_of_pos hxp]
      have hs1 : ‖signC x‖ = 1 := by by_cases hlt : x < 0 <;> simp [signC, hlt]
      rw [hs1, one_pow, one_mul, mul_assoc, ← Real.rpow_add hxp,
        show τ.re + (s - 1).re = α - 1 by simp [α]; ring]
      by_cases hle : |x| ≤ 1
      · rw [ite_eq_left hle]
        exact mul_le_mul_of_nonneg_right (by simpa using hC₀ x) (Real.rpow_nonneg hxp.le _)
      · rw [ite_eq_right hle]
        have hgt : 1 < |x| := lt_of_not_ge hle
        have hf_bd : ‖f x‖ ≤ CN * |x| ^ (-(N : ℝ)) := by
          have h1 := hCN x
          rw [Real.norm_eq_abs] at h1
          have hpos_pow : 0 < |x| ^ N := pow_pos hxp N
          rw [Real.rpow_neg hxp.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos_pow]
          linarith
        calc ‖f x‖ * |x| ^ (α - 1)
            ≤ (CN * |x| ^ (-(N : ℝ))) * |x| ^ (α - 1) :=
              mul_le_mul_of_nonneg_right hf_bd (Real.rpow_nonneg hxp.le _)
          _ = CN * |x| ^ (α - 1 - (N : ℝ)) := by
              rw [mul_assoc, ← Real.rpow_add hxp]; congr 2; ring
          _ ≤ CN * |x| ^ (-2 : ℝ) := by
              gcongr
              · exact hgt.le
              · linarith
  have hbound_int : Integrable (fun x : ℝ =>
      if |x| ≤ 1 then C₀ * |x| ^ (α - 1) else CN * |x| ^ (-2 : ℝ)) volume := by
    have h1 : IntegrableOn (fun x : ℝ => C₀ * |x| ^ (α - 1)) (Set.Icc (-1) 1) volume := by
      have hi : IntervalIntegrable (fun x : ℝ => |x| ^ (α - 1)) volume (-1) 1 := by
        have hpos : IntervalIntegrable (fun x : ℝ => x ^ (α - 1)) volume 0 1 :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)
        have hneg : IntervalIntegrable (fun x : ℝ => (-x) ^ (α - 1)) volume (-1) 0 := by
          have hp_ioo : IntegrableOn (fun x : ℝ => x ^ (α - 1)) (Set.Ioo 0 1) volume :=
            hpos.1.mono_set Set.Ioo_subset_Ioc_self
          have hn_ioo : IntegrableOn (fun x : ℝ => (-x) ^ (α - 1)) (Set.Ioo (-1) 0) volume := by
            have := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
              (Homeomorph.neg ℝ).measurableEmbedding (f := fun x : ℝ => x ^ (α - 1)) (s := Set.Ioo 0 1)
            have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1) 0 := by
              ext x; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
            rw [hpre] at this
            exact this.mpr hp_ioo
          exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 0)).mpr hn_ioo
        have hp' : IntervalIntegrable (fun x : ℝ => |x| ^ (α - 1)) volume 0 1 :=
          hpos.congr fun x hx => by
            rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
            simp [abs_of_pos hx.1]
        have hn' : IntervalIntegrable (fun x : ℝ => |x| ^ (α - 1)) volume (-1) 0 :=
          hneg.congr fun x hx => by
            rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
            simp [abs_of_nonpos hx.2]
        exact hn'.trans hp'
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
        (hi.const_mul C₀)
    have h2 : IntegrableOn (fun x : ℝ => CN * |x| ^ (-2 : ℝ)) (Set.Icc (-1) 1)ᶜ volume := by
      have hpos : IntegrableOn (fun x : ℝ => |x| ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).congr_fun
          (fun x hx => by simp [abs_of_pos (one_pos.trans hx)]) measurableSet_Ioi
      have hneg : IntegrableOn (fun x : ℝ => |x| ^ (-2 : ℝ)) (Set.Iio (-1)) volume := by
        have := hpos.comp_neg
        convert this using 1
        · ext x; simp
        · ext x; simp
      have hsub : (Set.Icc (-1 : ℝ) 1)ᶜ ⊆ Set.Iio (-1) ∪ Set.Ioi 1 := by
        intro x hx; simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
        exact hx
      exact ((hneg.union hpos).mono_set hsub).const_mul CN
    have heq : (fun x : ℝ => if |x| ≤ 1 then C₀ * |x| ^ (α - 1) else CN * |x| ^ (-2 : ℝ)) =
        (Set.Icc (-1 : ℝ) 1).indicator (fun x => C₀ * |x| ^ (α - 1)) +
        (Set.Icc (-1 : ℝ) 1)ᶜ.indicator (fun x => CN * |x| ^ (-2 : ℝ)) := by
      ext x; simp only [Pi.add_apply, Set.indicator_apply, Set.mem_compl_iff]
      by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
      · simp [hx, abs_le.mpr hx]
      · simp [hx, show ¬(|x| ≤ 1) from fun h => hx (abs_le.mp h)]
    rw [heq]
    exact (integrable_indicator_iff measurableSet_Icc |>.mpr h1).add
      (integrable_indicator_iff measurableSet_Icc.compl |>.mpr h2)
  have hmeas : AEStronglyMeasurable (fun x : ℝ => if hx : x ≠ 0 then
      f x * (realChar δ τ (Units.mk0 x hx) : ℂ) * ((|x| : ℝ) : ℂ) ^ (s - 1) else 0) volume := by
    have hcont : ContinuousOn (fun x : ℝ => f x * (signC x ^ δ.val * ((|x| : ℝ) : ℂ) ^ τ) *
        ((|x| : ℝ) : ℂ) ^ (s - 1)) ({0}ᶜ) := by
      refine ContinuousOn.mul (ContinuousOn.mul f.continuous.continuousOn ?_) ?_
      · refine ContinuousOn.mul ?_ ?_
        · intro x hx
          have hxne : x ≠ 0 := hx
          refine (ContinuousAt.continuousWithinAt ?_)
          have hsc : signC =ᶠ[𝓝 x] fun _ => signC x := by
            rcases lt_or_gt_of_ne hxne with hlt | hgt
            · filter_upwards [isOpen_Iio.mem_nhds hlt] with y (hy : y < 0); simp [signC, hlt, hy]
            · filter_upwards [isOpen_Ioi.mem_nhds hgt] with y (hy : 0 < y)
              simp [signC, not_lt.mpr hgt.le, not_lt.mpr hy.le]
          exact (continuousAt_const.congr hsc.symm).pow δ.val
        · intro x hx
          exact ((Complex.continuous_ofReal.comp continuous_abs).continuousAt.cpow
            continuousAt_const (Or.inl (by exact_mod_cast abs_pos.mpr hx))).continuousWithinAt
      · intro x hx
        have hpos_x : 0 < |x| := abs_pos.mpr hx
        exact ((Complex.continuous_ofReal.comp continuous_abs).continuousAt.cpow
          continuousAt_const (Or.inl (by exact_mod_cast hpos_x))).continuousWithinAt
    have hmeas0 : AEStronglyMeasurable (fun x : ℝ => f x * (signC x ^ δ.val * ((|x| : ℝ) : ℂ) ^ τ) *
        ((|x| : ℝ) : ℂ) ^ (s - 1)) volume := by
      have hae : (volume : Measure ℝ).restrict ({0}ᶜ : Set ℝ) = volume :=
        Measure.restrict_eq_self_of_ae_mem (MeasureTheory.compl_mem_ae_iff.mpr (by simp))
      rw [← hae]; exact hcont.aestronglyMeasurable (measurableSet_singleton (0 : ℝ)).compl
    exact hmeas0.congr (by
      filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (by simp : (volume : Measure ℝ) {0} = 0)] with x hx
      have hx' : x ≠ 0 := hx
      rw [dite_eq_left hx', realChar_coe_eq_cpow]; rfl)
  exact hbound_int.mono' hmeas (Filter.Eventually.of_forall hnorm_le)

lemma integrable_zetaIntegralC (f : 𝓢(ℂ, ℂ)) (s τ : ℂ) (n : ℤ)
    (hre : 0 < (s + τ).re) :
    Integrable (fun z : ℂ => if hz : z ≠ 0 then
      f z * (complexChar n τ (Units.mk0 z hz) : ℂ) * ((Complex.normSq z : ℝ) : ℂ) ^ (s - 1) else 0) volume := by
  set α : ℝ := (s + τ).re
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := schwartz_boundC f 0
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * α + 1)
  obtain ⟨CN, hCN_nn, hCN⟩ := schwartz_boundC f N
  let maj : ℂ → ℝ := fun z =>
    if ‖z‖ ≤ 1 then C₀ * ‖z‖ ^ (2 * α - 2) else CN * ‖z‖ ^ (-3 : ℝ)
  have hnorm_le : ∀ z : ℂ,
      ‖if hz : z ≠ 0 then f z * (complexChar n τ (Units.mk0 z hz) : ℂ) * ((Complex.normSq z : ℝ) : ℂ) ^ (s - 1) else 0‖ ≤
        maj z := by
    intro z
    by_cases hz : z = 0
    · subst hz
      simp only [ne_eq, not_true_eq_false, ↓reduceDIte, norm_zero, maj, zero_le_one, ↓reduceIte]
      exact mul_nonneg hC₀_nn (Real.rpow_nonneg le_rfl _)
    · have hnr : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
      rw [dite_eq_left hz, norm_mul, norm_mul, complexChar_coe_eq_cpow]
      simp only [Units.val_mk0]
      rw [norm_mul, norm_zpow, norm_div,
        Complex.norm_cpow_eq_rpow_re_of_pos hns,
        Complex.norm_cpow_eq_rpow_re_of_pos hns]
      have hdiv1 : ‖z‖ / ‖((‖z‖ : ℝ) : ℂ)‖ = 1 := by
        simp [div_self hnr.ne']
      rw [hdiv1, one_zpow, one_mul, mul_assoc, ← Real.rpow_add hns, Complex.normSq_eq_norm_sq,
        ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hnr.le,
        show (2 : ℕ) * (τ.re + (s - 1).re) = 2 * α - 2 by push_cast; simp [α]; ring]
      simp only [maj]
      by_cases hle : ‖z‖ ≤ 1
      · rw [ite_eq_left hle]
        exact mul_le_mul_of_nonneg_right (by simpa using hC₀ z) (Real.rpow_nonneg hnr.le _)
      · rw [ite_eq_right hle]
        have hgt : 1 < ‖z‖ := lt_of_not_ge hle
        have hf_bd : ‖f z‖ ≤ CN * ‖z‖ ^ (-(N : ℝ)) := by
          have h1 := hCN z
          have hpos_pow : 0 < ‖z‖ ^ N := pow_pos hnr N
          rw [Real.rpow_neg hnr.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos_pow]
          linarith
        calc ‖f z‖ * ‖z‖ ^ (2 * α - 2)
            ≤ (CN * ‖z‖ ^ (-(N : ℝ))) * ‖z‖ ^ (2 * α - 2) :=
              mul_le_mul_of_nonneg_right hf_bd (Real.rpow_nonneg hnr.le _)
          _ = CN * ‖z‖ ^ (2 * α - 2 - (N : ℝ)) := by
              rw [mul_assoc, ← Real.rpow_add hnr]; congr 2; ring
          _ ≤ CN * ‖z‖ ^ (-3 : ℝ) := by
              gcongr
              · exact hgt.le
              · linarith
  have hmaj_int : Integrable maj volume := by
    let majR : ℝ → ℝ := fun r => if r ≤ 1 then C₀ * r ^ (2 * α - 1) else CN * r ^ (-2 : ℝ)
    have hmajR_int : IntegrableOn majR (Set.Ioi 0) volume := by
      have h1 : IntegrableOn (fun r : ℝ => C₀ * r ^ (2 * α - 1)) (Set.Ioc 0 1) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 * α - 1)).const_mul C₀))
      have h2 : IntegrableOn (fun r : ℝ => CN * r ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).const_mul CN
      have hun : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
        ext r; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro hr; by_cases h : r ≤ 1 <;> [exact Or.inl ⟨hr, h⟩; exact Or.inr (lt_of_not_ge h)]
        · rintro (⟨hr, _⟩ | hr) <;> linarith
      rw [hun]
      exact (h1.congr_fun (fun r hr => by simp [majR, hr.2]) measurableSet_Ioc).union
        (h2.congr_fun (fun r hr => by simp [majR, not_le.mpr hr]) measurableSet_Ioi)
    have hprod_int : IntegrableOn (fun p : ℝ × ℝ => majR p.1 * (1 : ℝ)) polarCoord.target volume := by
      unfold IntegrableOn
      rw [polarCoord_target, show (volume : Measure (ℝ × ℝ)).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) =
          ((volume : Measure ℝ).restrict (Set.Ioi 0)).prod ((volume : Measure ℝ).restrict (Set.Ioo (-Real.pi) Real.pi)) from
        (Measure.prod_restrict _ _).symm]
      exact hmajR_int.mul_prod (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    have hmaj_meas : Measurable maj := by
      refine Measurable.ite (measurableSet_le measurable_norm measurable_const) ?_ ?_ <;>
        exact measurable_const.mul (measurable_norm.pow_const _)
    have hfin : (∫⁻ z : ℂ, ‖maj z‖ₑ) < ∞ := by
      have htr := Complex.volume_preserving_equiv_real_prod.lintegral_comp_emb
        Complex.measurableEquivRealProd.measurableEmbedding
        (fun p : ℝ × ℝ => ‖if Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ 1
          then C₀ * Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ^ (2 * α - 2)
          else CN * Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ^ (-3 : ℝ)‖ₑ)
      have hnorm_eq : ∀ z : ℂ, ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := fun z => by
        rw [← Real.sqrt_sq (norm_nonneg z), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring_nf
      have hl1 : ∫⁻ z : ℂ, ‖maj z‖ₑ =
          ∫⁻ p : ℝ × ℝ, ‖if Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ 1
            then C₀ * Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ^ (2 * α - 2)
            else CN * Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ^ (-3 : ℝ)‖ₑ := by
        convert htr using 1
        refine lintegral_congr fun z => ?_
        simp [maj, Complex.measurableEquivRealProd, hnorm_eq z]
      rw [hl1, ← lintegral_comp_polarCoord_symm]
      simp_rw [smul_eq_mul]
      have hl2 : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
          ‖if Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) ≤ 1
            then C₀ * Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) ^ (2 * α - 2)
            else CN * Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) ^ (-3 : ℝ)‖ₑ =
          ∫⁻ p in polarCoord.target, ‖majR p.1 * (1 : ℝ)‖ₑ := by
        refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
        have hr : 0 < p.1 := hp.1
        have hsq : Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) = p.1 := by
          simp only [polarCoord_symm_apply]
          have : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
            calc _ = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
              _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          rw [this, Real.sqrt_sq hr.le]
        rw [hsq, mul_one]
        by_cases hle : p.1 ≤ 1
        · simp only [majR, hle, ↓reduceIte]
          rw [← ofReal_norm, ← ofReal_norm,
            Real.norm_of_nonneg (mul_nonneg hC₀_nn (Real.rpow_nonneg hr.le _)),
            Real.norm_of_nonneg (mul_nonneg hC₀_nn (Real.rpow_nonneg hr.le _)),
            ← ENNReal.ofReal_mul hr.le]
          congr 1
          calc p.1 * (C₀ * p.1 ^ (2 * α - 2)) = C₀ * (p.1 ^ (1 : ℝ) * p.1 ^ (2 * α - 2)) := by
                rw [Real.rpow_one]; ring
            _ = C₀ * p.1 ^ (2 * α - 1) := by rw [← Real.rpow_add hr]; congr 2; ring
        · simp only [majR, hle, ↓reduceIte]
          rw [← ofReal_norm, ← ofReal_norm,
            Real.norm_of_nonneg (mul_nonneg hCN_nn (Real.rpow_nonneg hr.le _)),
            Real.norm_of_nonneg (mul_nonneg hCN_nn (Real.rpow_nonneg hr.le _)),
            ← ENNReal.ofReal_mul hr.le]
          congr 1
          calc p.1 * (CN * p.1 ^ (-3 : ℝ)) = CN * (p.1 ^ (1 : ℝ) * p.1 ^ (-3 : ℝ)) := by
                rw [Real.rpow_one]; ring
            _ = CN * p.1 ^ (-2 : ℝ) := by rw [← Real.rpow_add hr]; congr 2; norm_num
      rw [hl2]; exact hprod_int.2
    exact ⟨hmaj_meas.aestronglyMeasurable, hfin⟩
  have hmeas : AEStronglyMeasurable (fun z : ℂ => if hz : z ≠ 0 then
      f z * (complexChar n τ (Units.mk0 z hz) : ℂ) * ((Complex.normSq z : ℝ) : ℂ) ^ (s - 1) else 0) volume := by
    have hcont : ContinuousOn (fun z : ℂ =>
        f z * ((z / ((Complex.normSq z : ℝ) : ℂ) ^ (1 / 2 : ℂ)) ^ n * ((Complex.normSq z : ℝ) : ℂ) ^ τ) *
          ((Complex.normSq z : ℝ) : ℂ) ^ (s - 1)) ({0}ᶜ) := by
      have hns_cont : Continuous (fun z : ℂ => (Complex.normSq z : ℂ)) :=
        (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).congr
          (fun z => by simp [Complex.normSq_eq_norm_sq])
      refine ContinuousOn.mul (ContinuousOn.mul f.continuous.continuousOn ?_) ?_
      · refine ContinuousOn.mul ?_ ?_
        · intro z hz
          have hns_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
          have hden_cont : ContinuousAt (fun w : ℂ => ((Complex.normSq w : ℝ) : ℂ) ^ (1 / 2 : ℂ)) z :=
            hns_cont.continuousAt.cpow continuousAt_const (Or.inl (by exact_mod_cast hns_pos))
          have hden_ne : ((Complex.normSq z : ℝ) : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
            rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hns_pos.ne')]; exact Complex.exp_ne_zero _
          have hdiv_ne : z / ((Complex.normSq z : ℝ) : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := div_ne_zero hz hden_ne
          exact ((continuousAt_id.div hden_cont hden_ne).zpow₀ n (Or.inl hdiv_ne)).continuousWithinAt
        · intro z hz
          exact (hns_cont.continuousAt.cpow continuousAt_const
            (Or.inl (by exact_mod_cast Complex.normSq_pos.mpr hz))).continuousWithinAt
      · intro z hz
        exact (hns_cont.continuousAt.cpow continuousAt_const
          (Or.inl (by exact_mod_cast Complex.normSq_pos.mpr hz))).continuousWithinAt
    have hmeas0 : AEStronglyMeasurable (fun z : ℂ =>
        f z * ((z / ((Complex.normSq z : ℝ) : ℂ) ^ (1 / 2 : ℂ)) ^ n * ((Complex.normSq z : ℝ) : ℂ) ^ τ) *
          ((Complex.normSq z : ℝ) : ℂ) ^ (s - 1)) volume := by
      have hae : (volume : Measure ℂ).restrict ({0}ᶜ : Set ℂ) = volume :=
        Measure.restrict_eq_self_of_ae_mem (MeasureTheory.compl_mem_ae_iff.mpr (by simp))
      rw [← hae]; exact hcont.aestronglyMeasurable (measurableSet_singleton (0 : ℂ)).compl
    exact hmeas0.congr (by
      filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (by simp : (volume : Measure ℂ) {0} = 0)] with z hz
      have hz' : z ≠ 0 := hz
      have hnr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz'
      have hhalf : (‖z‖ : ℂ) = ((Complex.normSq z : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
        rw [Complex.normSq_eq_norm_sq,
          Complex.cpow_def_of_ne_zero (by exact_mod_cast (sq_pos_of_pos hnr_pos).ne'),
          ← Complex.ofReal_log (sq_nonneg _), Real.log_pow,
          show (((2 : ℕ) * Real.log ‖z‖ : ℝ) : ℂ) * (1 / 2 : ℂ) = (Real.log ‖z‖ : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, Real.exp_log hnr_pos]
      rw [dite_eq_left hz', complexChar_coe_eq_cpow]
      simp only [Units.val_mk0, hhalf])
  exact hmaj_int.mono' hmeas (Filter.Eventually.of_forall hnorm_le)

private lemma pow_mul_exp_neg_sq_le (c : ℝ) (hc : 0 < c) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → r ^ k * Real.exp (-c * r ^ 2) ≤ C := by
  refine ⟨max 1 ((k.factorial : ℝ) / c ^ k), by positivity, fun r hr => ?_⟩
  by_cases h1 : r ≤ 1
  · have hpow : r ^ k ≤ 1 := pow_le_one₀ hr h1
    have hexp : Real.exp (-c * r ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact (mul_le_mul hpow hexp (Real.exp_nonneg _) zero_le_one).trans (by simp)
  · have hgt : 1 < r := lt_of_not_ge h1
    have hrk : r ^ k ≤ (r ^ 2) ^ k := pow_le_pow_left₀ hr (by nlinarith) k
    have hfac := Real.pow_div_factorial_le_exp (c * r ^ 2) (by positivity) k
    have hbd : (r ^ 2) ^ k * Real.exp (-c * r ^ 2) ≤ (k.factorial : ℝ) / c ^ k := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hc k)]
      have hfac' : (c * r ^ 2) ^ k ≤ (k.factorial : ℝ) * Real.exp (c * r ^ 2) := by
        rw [div_le_iff₀ (by positivity)] at hfac; linarith
      rw [mul_pow] at hfac'; linarith
    exact (mul_le_mul_of_nonneg_right hrk (Real.exp_nonneg _)).trans (hbd.trans (le_max_right _ _))

private lemma stdTestR_continuous (δ : ZMod 2) : Continuous (stdTestR δ) := by
  unfold stdTestR
  exact (Complex.continuous_ofReal.pow δ.val).mul
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2)))

private lemma stdTestR_decay (δ : ZMod 2) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ^ N * ‖stdTestR δ x‖ ≤ C := by
  obtain ⟨C, hC_nn, hC⟩ := pow_mul_exp_neg_sq_le Real.pi Real.pi_pos (N + δ.val)
  refine ⟨C, hC_nn, fun x => ?_⟩
  have hnorm : ‖stdTestR δ x‖ = |x| ^ δ.val * Real.exp (-Real.pi * |x| ^ 2) := by
    simp only [stdTestR, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      sq_abs]
    congr 1; simp [← Complex.ofReal_pow]
  rw [hnorm, ← mul_assoc, ← pow_add]
  exact hC |x| (abs_nonneg x)

private lemma stdTestR_integrable (δ : ZMod 2) : Integrable (stdTestR δ) volume := by
  obtain ⟨C, hC_nn, hC⟩ := pow_mul_exp_neg_sq_le (Real.pi / 2) (by positivity) δ.val
  have hg_int : Integrable (fun x : ℝ => C * Real.exp (-(Real.pi / 2) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul C
  refine hg_int.mono' (stdTestR_continuous δ).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have hnorm : ‖stdTestR δ x‖ = |x| ^ δ.val * Real.exp (-Real.pi * x ^ 2) := by
    simp only [stdTestR, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 1; simp [← Complex.ofReal_pow]
  rw [hnorm, show -Real.pi * x ^ 2 = -(Real.pi / 2) * |x| ^ 2 + -(Real.pi / 2) * x ^ 2 by rw [sq_abs]; ring,
    Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC |x| (abs_nonneg x)) (Real.exp_nonneg _)

private lemma stdTestC_continuous (n : ℤ) : Continuous (stdTestC n) := by
  unfold stdTestC
  by_cases hn : 0 ≤ n
  · simp only [hn, ↓reduceIte]
    exact (Complex.continuous_conj.pow n.toNat).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        ((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).congr
          fun z => by simp [Complex.normSq_eq_norm_sq])))
  · simp only [hn, ↓reduceIte]
    exact (continuous_id.pow (-n).toNat).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        ((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).congr
          fun z => by simp [Complex.normSq_eq_norm_sq])))

private lemma stdTestC_norm (n : ℤ) (z : ℂ) :
    ‖stdTestC n z‖ = ‖z‖ ^ n.natAbs * Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) := by
  by_cases hn : 0 ≤ n
  · have hk : n.toNat = n.natAbs := by omega
    simp only [stdTestC, hn, ↓reduceIte, hk, norm_mul, norm_pow, Complex.norm_conj,
      Complex.norm_exp, Complex.normSq_eq_norm_sq]
    congr 1; simp; rw [← Complex.ofReal_pow, Complex.ofReal_re]
  · have hk : (-n).toNat = n.natAbs := by omega
    simp only [stdTestC, hn, ↓reduceIte, hk, norm_mul, norm_pow, Complex.norm_exp,
      Complex.normSq_eq_norm_sq]
    congr 1; simp; rw [← Complex.ofReal_pow, Complex.ofReal_re]

private lemma stdTestC_decay (n : ℤ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ^ N * ‖stdTestC n z‖ ≤ C := by
  obtain ⟨C, hC_nn, hC⟩ := pow_mul_exp_neg_sq_le (2 * Real.pi) (by positivity) (N + n.natAbs)
  refine ⟨C, hC_nn, fun z => ?_⟩
  rw [stdTestC_norm, ← mul_assoc, ← pow_add]
  exact hC ‖z‖ (norm_nonneg z)

private lemma stdTestC_integrable (n : ℤ) : Integrable (stdTestC n) volume := by
  obtain ⟨C, hC_nn, hC⟩ := pow_mul_exp_neg_sq_le Real.pi Real.pi_pos n.natAbs
  have hg_int : Integrable (fun z : ℂ => C * Real.exp (-Real.pi * ‖z‖ ^ 2)) volume := by
    have hr : Integrable (fun x : ℝ => Real.exp (-Real.pi * x ^ 2)) volume :=
      integrable_exp_neg_mul_sq Real.pi_pos
    have hprod : Integrable (fun q : ℝ × ℝ => Real.exp (-Real.pi * q.1 ^ 2) * Real.exp (-Real.pi * q.2 ^ 2)) volume :=
      hr.mul_prod hr
    have hC_int : Integrable (fun z : ℂ => Real.exp (-Real.pi * ‖z‖ ^ 2)) volume := by
      have htr := Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
        Complex.measurableEquivRealProd.measurableEmbedding
        (g := fun q : ℝ × ℝ => Real.exp (-Real.pi * q.1 ^ 2) * Real.exp (-Real.pi * q.2 ^ 2))
      exact (htr.mpr hprod).congr (Filter.Eventually.of_forall fun z => by
        simp only [Function.comp_apply, Complex.measurableEquivRealProd_apply, ← Real.exp_add]
        congr 1; rw [show ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]; ring)
    exact hC_int.const_mul C
  refine hg_int.mono' (stdTestC_continuous n).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [stdTestC_norm, show -(2 * Real.pi) * ‖z‖ ^ 2 = -Real.pi * ‖z‖ ^ 2 + -Real.pi * ‖z‖ ^ 2 by ring,
    Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC ‖z‖ (norm_nonneg z)) (Real.exp_nonneg _)

private lemma integrable_zetaIntegralR_of_decay {g : ℝ → ℂ} (hcont : Continuous g)
    (hdec : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ^ N * ‖g x‖ ≤ C)
    (s τ : ℂ) (δ : ZMod 2) (hre : 0 < (s + τ).re) :
    Integrable (fun x : ℝ => if hx : x ≠ 0 then
      g x * (realChar δ τ (Units.mk0 x hx) : ℂ) * ((|x| : ℝ) : ℂ) ^ (s - 1) else 0) volume := by
  set α : ℝ := (s + τ).re
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := hdec 0
  obtain ⟨N, hN⟩ := exists_nat_gt (α + 1)
  obtain ⟨CN, hCN_nn, hCN⟩ := hdec N
  have hnorm_le : ∀ x : ℝ,
      ‖if hx : x ≠ 0 then g x * (realChar δ τ (Units.mk0 x hx) : ℂ) * ((|x| : ℝ) : ℂ) ^ (s - 1) else 0‖ ≤
        if |x| ≤ 1 then C₀ * |x| ^ (α - 1) else CN * |x| ^ (-2 : ℝ) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp only [ne_eq, not_true_eq_false, ↓reduceDIte, norm_zero, abs_zero, zero_le_one, ↓reduceIte]
      exact mul_nonneg hC₀_nn (Real.rpow_nonneg le_rfl _)
    · have hxp : 0 < |x| := abs_pos.mpr hx
      rw [dite_eq_left hx, norm_mul, norm_mul, realChar_coe_eq_cpow]
      dsimp only [Units.val_mk0]
      rw [norm_mul, norm_pow,
        Complex.norm_cpow_eq_rpow_re_of_pos hxp, Complex.norm_cpow_eq_rpow_re_of_pos hxp]
      have hs1 : ‖signC x‖ = 1 := by by_cases hlt : x < 0 <;> simp [signC, hlt]
      rw [hs1, one_pow, one_mul, mul_assoc, ← Real.rpow_add hxp,
        show τ.re + (s - 1).re = α - 1 by simp [α]; ring]
      by_cases hle : |x| ≤ 1
      · rw [ite_eq_left hle]
        exact mul_le_mul_of_nonneg_right (by simpa using hC₀ x) (Real.rpow_nonneg hxp.le _)
      · rw [ite_eq_right hle]
        have hgt : 1 < |x| := lt_of_not_ge hle
        have hg_bd : ‖g x‖ ≤ CN * |x| ^ (-(N : ℝ)) := by
          have h1 := hCN x
          have hpos_pow : 0 < |x| ^ N := pow_pos hxp N
          rw [Real.rpow_neg hxp.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos_pow]
          linarith
        calc ‖g x‖ * |x| ^ (α - 1)
            ≤ (CN * |x| ^ (-(N : ℝ))) * |x| ^ (α - 1) :=
              mul_le_mul_of_nonneg_right hg_bd (Real.rpow_nonneg hxp.le _)
          _ = CN * |x| ^ (α - 1 - (N : ℝ)) := by
              rw [mul_assoc, ← Real.rpow_add hxp]; congr 2; ring
          _ ≤ CN * |x| ^ (-2 : ℝ) := by
              gcongr
              · exact hgt.le
              · linarith
  have hbound_int : Integrable (fun x : ℝ =>
      if |x| ≤ 1 then C₀ * |x| ^ (α - 1) else CN * |x| ^ (-2 : ℝ)) volume := by
    have h1 : IntegrableOn (fun x : ℝ => C₀ * |x| ^ (α - 1)) (Set.Icc (-1) 1) volume := by
      have hi : IntervalIntegrable (fun x : ℝ => |x| ^ (α - 1)) volume (-1) 1 := by
        have hpos : IntervalIntegrable (fun x : ℝ => x ^ (α - 1)) volume 0 1 :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have hneg : IntervalIntegrable (fun x : ℝ => (-x) ^ (α - 1)) volume (-1) 0 := by
          have hp_ioo : IntegrableOn (fun x : ℝ => x ^ (α - 1)) (Set.Ioo 0 1) volume :=
            hpos.1.mono_set Set.Ioo_subset_Ioc_self
          have hn_ioo : IntegrableOn (fun x : ℝ => (-x) ^ (α - 1)) (Set.Ioo (-1) 0) volume := by
            have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
              (Homeomorph.neg ℝ).measurableEmbedding (f := fun x : ℝ => x ^ (α - 1)) (s := Set.Ioo 0 1)
            have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1) 0 := by
              ext x; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
            rw [hpre] at hmp; exact hmp.mpr hp_ioo
          exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 0)).mpr hn_ioo
        have hp' : IntervalIntegrable (fun x : ℝ => |x| ^ (α - 1)) volume 0 1 :=
          hpos.congr fun x hx => by
            rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
            simp [abs_of_pos hx.1]
        have hn' : IntervalIntegrable (fun x : ℝ => |x| ^ (α - 1)) volume (-1) 0 :=
          hneg.congr fun x hx => by
            rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
            simp [abs_of_nonpos hx.2]
        exact hn'.trans hp'
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
        (hi.const_mul C₀)
    have h2 : IntegrableOn (fun x : ℝ => CN * |x| ^ (-2 : ℝ)) (Set.Icc (-1) 1)ᶜ volume := by
      have hpos : IntegrableOn (fun x : ℝ => |x| ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).congr_fun
          (fun x hx => by simp [abs_of_pos (one_pos.trans hx)]) measurableSet_Ioi
      have hneg : IntegrableOn (fun x : ℝ => |x| ^ (-2 : ℝ)) (Set.Iio (-1)) volume := by
        have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding (f := fun x : ℝ => |x| ^ (-2 : ℝ)) (s := Set.Ioi 1)
        have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1) := by
          ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
        rw [hpre] at hmp
        exact (hmp.mpr hpos).congr_fun (fun x _ => by simp) measurableSet_Iio
      have hsub : (Set.Icc (-1 : ℝ) 1)ᶜ ⊆ Set.Iio (-1) ∪ Set.Ioi 1 := by
        intro x hx; simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx; exact hx
      exact ((hneg.union hpos).mono_set hsub).const_mul CN
    have heq : (fun x : ℝ => if |x| ≤ 1 then C₀ * |x| ^ (α - 1) else CN * |x| ^ (-2 : ℝ)) =
        (Set.Icc (-1 : ℝ) 1).indicator (fun x => C₀ * |x| ^ (α - 1)) +
        (Set.Icc (-1 : ℝ) 1)ᶜ.indicator (fun x => CN * |x| ^ (-2 : ℝ)) := by
      ext x; simp only [Pi.add_apply, Set.indicator_apply, Set.mem_compl_iff]
      by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
      · simp [hx, abs_le.mpr hx]
      · simp [hx, show ¬(|x| ≤ 1) from fun h => hx (abs_le.mp h)]
    rw [heq]
    exact (h1.integrable_indicator measurableSet_Icc).add (h2.integrable_indicator measurableSet_Icc.compl)
  have hmeas : AEStronglyMeasurable (fun x : ℝ =>
      if hx : x ≠ 0 then g x * (realChar δ τ (Units.mk0 x hx) : ℂ) * ((|x| : ℝ) : ℂ) ^ (s - 1) else 0) volume := by
    have hcont_on : ContinuousOn (fun x : ℝ =>
        g x * (signC x ^ δ.val * ((|x| : ℝ) : ℂ) ^ τ) * ((|x| : ℝ) : ℂ) ^ (s - 1)) ({0}ᶜ) := by
      refine ContinuousOn.mul (ContinuousOn.mul hcont.continuousOn ?_) ?_
      · refine ContinuousOn.mul ?_ ?_
        · intro x hx
          refine ContinuousAt.continuousWithinAt ?_
          have hsc : signC =ᶠ[𝓝 x] fun _ => signC x := by
            rcases lt_or_gt_of_ne hx with hlt | hgt
            · filter_upwards [isOpen_Iio.mem_nhds hlt] with y (hy : y < 0); simp [signC, hlt, hy]
            · filter_upwards [isOpen_Ioi.mem_nhds hgt] with y (hy : 0 < y)
              simp [signC, not_lt.mpr hgt.le, not_lt.mpr hy.le]
          exact (continuousAt_const.congr hsc.symm).pow δ.val
        · intro x hx
          exact ((Complex.continuous_ofReal.comp continuous_abs).continuousAt.cpow
            continuousAt_const (Or.inl (by exact_mod_cast abs_pos.mpr hx))).continuousWithinAt
      · intro x hx
        exact ((Complex.continuous_ofReal.comp continuous_abs).continuousAt.cpow
          continuousAt_const (Or.inl (by exact_mod_cast abs_pos.mpr hx))).continuousWithinAt
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 :=
      MeasureTheory.compl_mem_ae_iff.mpr (by simp : (volume : Measure ℝ) {0} = 0)
    have hae : (volume : Measure ℝ).restrict ({0}ᶜ) = volume :=
      Measure.restrict_eq_self_of_ae_mem hne
    have h1m : AEStronglyMeasurable (fun x : ℝ =>
        g x * (signC x ^ δ.val * ((|x| : ℝ) : ℂ) ^ τ) * ((|x| : ℝ) : ℂ) ^ (s - 1)) volume := by
      rw [← hae]; exact hcont_on.aestronglyMeasurable (measurableSet_singleton 0).compl
    exact h1m.congr (hne.mono fun x hx => by
      dsimp only; rw [dite_eq_left hx, realChar_coe_eq_cpow]; rfl)
  exact hbound_int.mono' hmeas (Filter.Eventually.of_forall hnorm_le)

private lemma integrable_zetaIntegralC_of_decay {g : ℂ → ℂ} (hcont : Continuous g)
    (hdec : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ^ N * ‖g z‖ ≤ C)
    (s τ : ℂ) (n : ℤ) (hre : 0 < (s + τ).re) :
    Integrable (fun z : ℂ => if hz : z ≠ 0 then
      g z * (complexChar n τ (Units.mk0 z hz) : ℂ) * ((Complex.normSq z : ℝ) : ℂ) ^ (s - 1) else 0) volume := by
  set α : ℝ := (s + τ).re
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := hdec 0
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * α + 1)
  obtain ⟨CN, hCN_nn, hCN⟩ := hdec N
  let maj : ℂ → ℝ := fun z =>
    if ‖z‖ ≤ 1 then C₀ * ‖z‖ ^ (2 * α - 2) else CN * ‖z‖ ^ (-3 : ℝ)
  have hnorm_le : ∀ z : ℂ,
      ‖if hz : z ≠ 0 then g z * (complexChar n τ (Units.mk0 z hz) : ℂ) * ((Complex.normSq z : ℝ) : ℂ) ^ (s - 1) else 0‖ ≤
        maj z := by
    intro z
    by_cases hz : z = 0
    · subst hz
      simp only [ne_eq, not_true_eq_false, ↓reduceDIte, norm_zero, maj, zero_le_one, ↓reduceIte]
      exact mul_nonneg hC₀_nn (Real.rpow_nonneg le_rfl _)
    · have hnr : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
      rw [dite_eq_left hz, norm_mul, norm_mul, complexChar_coe_eq_cpow]
      simp only [Units.val_mk0]
      rw [norm_mul, norm_zpow, norm_div,
        Complex.norm_cpow_eq_rpow_re_of_pos hns,
        Complex.norm_cpow_eq_rpow_re_of_pos hns]
      have hdiv1 : ‖z‖ / ‖((‖z‖ : ℝ) : ℂ)‖ = 1 := by simp [div_self hnr.ne']
      rw [hdiv1, one_zpow, one_mul, mul_assoc, ← Real.rpow_add hns, Complex.normSq_eq_norm_sq,
        ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hnr.le,
        show (2 : ℕ) * (τ.re + (s - 1).re) = 2 * α - 2 by push_cast; simp [α]; ring]
      simp only [maj]
      by_cases hle : ‖z‖ ≤ 1
      · rw [ite_eq_left hle]
        exact mul_le_mul_of_nonneg_right (by simpa using hC₀ z) (Real.rpow_nonneg hnr.le _)
      · rw [ite_eq_right hle]
        have hgt : 1 < ‖z‖ := lt_of_not_ge hle
        have hg_bd : ‖g z‖ ≤ CN * ‖z‖ ^ (-(N : ℝ)) := by
          have h1 := hCN z
          have hpos_pow : 0 < ‖z‖ ^ N := pow_pos hnr N
          rw [Real.rpow_neg hnr.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos_pow]
          linarith
        calc ‖g z‖ * ‖z‖ ^ (2 * α - 2)
            ≤ (CN * ‖z‖ ^ (-(N : ℝ))) * ‖z‖ ^ (2 * α - 2) :=
              mul_le_mul_of_nonneg_right hg_bd (Real.rpow_nonneg hnr.le _)
          _ = CN * ‖z‖ ^ (2 * α - 2 - (N : ℝ)) := by
              rw [mul_assoc, ← Real.rpow_add hnr]; congr 2; ring
          _ ≤ CN * ‖z‖ ^ (-3 : ℝ) := by
              gcongr
              · exact hgt.le
              · linarith
  have hmaj_meas : AEStronglyMeasurable maj volume := by
    have hm1 : Measurable (fun z : ℂ => C₀ * ‖z‖ ^ (2 * α - 2)) :=
      measurable_const.mul (measurable_norm.pow_const _)
    have hm2 : Measurable (fun z : ℂ => CN * ‖z‖ ^ (-3 : ℝ)) :=
      measurable_const.mul (measurable_norm.pow_const _)
    exact (Measurable.ite (measurableSet_le measurable_norm measurable_const) hm1 hm2).aestronglyMeasurable
  have hmaj_int : Integrable maj volume := by
    refine ⟨hmaj_meas, ?_⟩
    have hnn : ∀ z : ℂ, 0 ≤ maj z := fun z => by
      dsimp [maj]; split_ifs
      · exact mul_nonneg hC₀_nn (Real.rpow_nonneg (norm_nonneg z) _)
      · exact mul_nonneg hCN_nn (Real.rpow_nonneg (norm_nonneg z) _)
    change (∫⁻ z : ℂ, ‖maj z‖ₑ) < ∞
    rw [show (∫⁻ z : ℂ, ‖maj z‖ₑ) = ∫⁻ z : ℂ, ENNReal.ofReal (maj z) from
      lintegral_congr fun z => by rw [← ofReal_norm, Real.norm_of_nonneg (hnn z)]]
    have htr := Complex.volume_preserving_equiv_real_prod.lintegral_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun q : ℝ × ℝ => ENNReal.ofReal (maj (Complex.mk q.1 q.2)))
    rw [show (∫⁻ z : ℂ, ENNReal.ofReal (maj z)) = ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (maj (Complex.mk q.1 q.2)) by
      convert htr using 1; refine lintegral_congr fun z => ?_; simp [Complex.measurableEquivRealProd]]
    rw [← lintegral_comp_polarCoord_symm]
    simp_rw [smul_eq_mul]
    have hnorm_pol : ∀ p ∈ polarCoord.target, ‖Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2‖ = p.1 := by
      intro p hp
      have hr : 0 < p.1 := hp.1
      rw [show Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2 =
        (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) by
          apply Complex.ext <;> simp [polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hpol_eq : ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 * ENNReal.ofReal (maj (Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2)) =
        ∫⁻ p in polarCoord.target,
          ENNReal.ofReal (if p.1 ≤ 1 then C₀ * p.1 ^ (2 * α - 1) else CN * p.1 ^ (-2 : ℝ)) := by
      refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
      have hr : 0 < p.1 := hp.1
      rw [← ENNReal.ofReal_mul hr.le]; dsimp only [maj]; rw [hnorm_pol p hp]
      congr 1; split_ifs
      · rw [show p.1 * (C₀ * p.1 ^ (2 * α - 2)) = C₀ * (p.1 ^ (1 : ℝ) * p.1 ^ (2 * α - 2)) by
            rw [Real.rpow_one]; ring,
          ← Real.rpow_add hr]; congr 2; ring
      · rw [show p.1 * (CN * p.1 ^ (-3 : ℝ)) = CN * (p.1 ^ (1 : ℝ) * p.1 ^ (-3 : ℝ)) by
            rw [Real.rpow_one]; ring,
          ← Real.rpow_add hr]; norm_num
    rw [hpol_eq, show polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from rfl,
      show (volume : Measure (ℝ × ℝ)).restrict (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) =
        ((volume : Measure ℝ).restrict (Set.Ioi 0)).prod ((volume : Measure ℝ).restrict (Set.Ioo (-Real.pi) Real.pi)) from
          (Measure.prod_restrict _ _).symm]
    have hmp_pol : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (if p.1 ≤ 1 then C₀ * p.1 ^ (2 * α - 1) else CN * p.1 ^ (-2 : ℝ))) :=
      ENNReal.measurable_ofReal.comp
        (Measurable.ite (measurableSet_le measurable_fst measurable_const)
          (measurable_const.mul (measurable_fst.pow_const _))
          (measurable_const.mul (measurable_fst.pow_const _)))
    rw [lintegral_prod _ hmp_pol.aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
    have hr_fin : (∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (if r ≤ 1 then C₀ * r ^ (2 * α - 1) else CN * r ^ (-2 : ℝ))) < ∞ := by
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [hunion]
      refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
      · have h1 : IntegrableOn (fun r : ℝ => C₀ * r ^ (2 * α - 1)) (Set.Ioc 0 1) volume :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
            (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul C₀
        have hcongr : ∫⁻ r in Set.Ioc (0 : ℝ) 1,
            ENNReal.ofReal (if r ≤ 1 then C₀ * r ^ (2 * α - 1) else CN * r ^ (-2 : ℝ)) =
            ∫⁻ r in Set.Ioc (0 : ℝ) 1, ‖C₀ * r ^ (2 * α - 1)‖ₑ :=
          setLIntegral_congr_fun measurableSet_Ioc fun r hr => by
            rw [ite_eq_left hr.2, ← ofReal_norm,
              Real.norm_of_nonneg (mul_nonneg hC₀_nn (Real.rpow_nonneg hr.1.le _))]
        rw [hcongr]; exact h1.2
      · have h2 : IntegrableOn (fun r : ℝ => CN * r ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul CN
        have hcongr : ∫⁻ r in Set.Ioi (1 : ℝ),
            ENNReal.ofReal (if r ≤ 1 then C₀ * r ^ (2 * α - 1) else CN * r ^ (-2 : ℝ)) =
            ∫⁻ r in Set.Ioi (1 : ℝ), ‖CN * r ^ (-2 : ℝ)‖ₑ :=
          setLIntegral_congr_fun measurableSet_Ioi fun r hr => by
            rw [ite_eq_right (not_le.mpr hr), ← ofReal_norm,
              Real.norm_of_nonneg (mul_nonneg hCN_nn (Real.rpow_nonneg (le_trans zero_le_one hr.le) _))]
        rw [hcongr]; exact h2.2
    have hmul_eq : (∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (if r ≤ 1 then C₀ * r ^ (2 * α - 1) else CN * r ^ (-2 : ℝ)) *
          ENNReal.ofReal (Real.pi - -Real.pi)) =
        (∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (if r ≤ 1 then C₀ * r ^ (2 * α - 1) else CN * r ^ (-2 : ℝ))) *
          ENNReal.ofReal (Real.pi - -Real.pi) :=
      lintegral_mul_const'' _ (ENNReal.measurable_ofReal.comp
        (Measurable.ite (measurableSet_le measurable_id measurable_const)
          (measurable_const.mul (measurable_id.pow_const _))
          (measurable_const.mul (measurable_id.pow_const _)))).aemeasurable
    rw [hmul_eq]
    exact ENNReal.mul_lt_top hr_fin ENNReal.ofReal_lt_top
  have hmeas : AEStronglyMeasurable (fun z : ℂ =>
      if hz : z ≠ 0 then g z * (complexChar n τ (Units.mk0 z hz) : ℂ) * ((Complex.normSq z : ℝ) : ℂ) ^ (s - 1) else 0) volume := by
    have hns_cont : Continuous (fun z : ℂ => (Complex.normSq z : ℂ)) :=
      (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).congr
        (fun z => by simp [Complex.normSq_eq_norm_sq])
    have hcont_on : ContinuousOn (fun z : ℂ =>
        g z * ((z / ((‖z‖ : ℝ) : ℂ)) ^ n * ((Complex.normSq z : ℝ) : ℂ) ^ τ) * ((Complex.normSq z : ℝ) : ℂ) ^ (s - 1)) ({0}ᶜ) := by
      refine ContinuousOn.mul (ContinuousOn.mul hcont.continuousOn ?_) ?_
      · refine ContinuousOn.mul ?_ ?_
        · intro z hz
          have hnr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
          have hnr_c : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnr
          exact ((continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
            hnr_c).zpow₀ n (Or.inl (div_ne_zero hz hnr_c))).continuousWithinAt
        · intro z hz
          exact (hns_cont.continuousAt.cpow continuousAt_const
            (Or.inl (by exact_mod_cast Complex.normSq_pos.mpr hz))).continuousWithinAt
      · intro z hz
        exact (hns_cont.continuousAt.cpow continuousAt_const
          (Or.inl (by exact_mod_cast Complex.normSq_pos.mpr hz))).continuousWithinAt
    have hne : ∀ᵐ z : ℂ ∂volume, z ≠ 0 :=
      MeasureTheory.compl_mem_ae_iff.mpr (by simp : (volume : Measure ℂ) {0} = 0)
    have hae : (volume : Measure ℂ).restrict ({0}ᶜ) = volume :=
      Measure.restrict_eq_self_of_ae_mem hne
    have h1m : AEStronglyMeasurable (fun z : ℂ =>
        g z * ((z / ((‖z‖ : ℝ) : ℂ)) ^ n * ((Complex.normSq z : ℝ) : ℂ) ^ τ) * ((Complex.normSq z : ℝ) : ℂ) ^ (s - 1)) volume := by
      rw [← hae]; exact hcont_on.aestronglyMeasurable (measurableSet_singleton 0).compl
    exact h1m.congr (hne.mono fun z hz => by
      dsimp only; rw [dite_eq_left hz, complexChar_coe_eq_cpow]; rfl)
  exact hmaj_int.mono' hmeas (Filter.Eventually.of_forall hnorm_le)

/-! ### Additive Parseval and Tate's multiplication formula (Tate 1950, §2.5; Tate 1979, §3.1) -/

private lemma parsevalR_one_aux (f : 𝓢(ℝ, ℂ)) {g : ℝ → ℂ} (hg_cont : Continuous g)
    (hg_int : Integrable g volume) {u : ℝ} (hu : u ≠ 0) :
    ∫ x : ℝ, f (u * x) * fourierR 1 g x =
      (|u|⁻¹ : ℝ) • ∫ y : ℝ, fourierR 1 f (u⁻¹ * y) * g y := by
  have hprod_int : Integrable (fun p : ℝ × ℝ =>
      f (u * p.1) * g p.2 * TruthMines.Core.NumberTheory.Arith.Thesis.phase (p.1 * p.2)) volume := by
    have hf_int : Integrable (fun x : ℝ => f (u * x)) volume :=
      (f.integrable (μ := volume)).comp_mul_left' hu
    have hdom := hf_int.norm.mul_prod hg_int.norm
    refine hdom.mono' (by
      have hc : Continuous (fun p : ℝ × ℝ =>
          f (u * p.1) * g p.2 * TruthMines.Core.NumberTheory.Arith.Thesis.phase (p.1 * p.2)) :=
        ((f.continuous.comp (continuous_const.mul continuous_fst)).mul
          (hg_cont.comp continuous_snd)).mul
          (TruthMines.Core.NumberTheory.Arith.Thesis.continuous_phase.comp (continuous_fst.mul continuous_snd))
      exact hc.aestronglyMeasurable) (Filter.Eventually.of_forall fun p => ?_)
    simp [TruthMines.Core.NumberTheory.Arith.Thesis.norm_phase]
  have hLHS : ∫ x : ℝ, f (u * x) * fourierR 1 g x =
      ∫ x : ℝ, ∫ y : ℝ, f (u * x) * g y *
        TruthMines.Core.NumberTheory.Arith.Thesis.phase (x * y) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [fourierR_eq_integral_volume]
    simp only [Units.val_one, abs_one, Real.sqrt_one, Complex.ofReal_one, one_mul,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only; rw [mul_comm _ x]; ring
  rw [hLHS, MeasureTheory.integral_integral_swap hprod_int]
  have hswap : ∫ y : ℝ, ∫ x : ℝ, f (u * x) * g y *
        TruthMines.Core.NumberTheory.Arith.Thesis.phase (x * y) =
      (|u|⁻¹ : ℝ) • ∫ y : ℝ, fourierR 1 f (u⁻¹ * y) * g y := by
    rw [← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    have hsub := Measure.integral_comp_mul_left
      (fun v : ℝ => f v * TruthMines.Core.NumberTheory.Arith.Thesis.phase (v * (u⁻¹ * y))) u
    have hrew : (fun x : ℝ => f (u * x) * g y *
          TruthMines.Core.NumberTheory.Arith.Thesis.phase (x * y)) =
        fun x : ℝ => g y * (f (u * x) *
          TruthMines.Core.NumberTheory.Arith.Thesis.phase ((u * x) * (u⁻¹ * y))) := by
      ext x; rw [show (u * x) * (u⁻¹ * y) = x * y by field_simp [hu]]; ring
    rw [hrew, integral_const_mul, hsub, fourierR_eq_integral_volume]
    simp only [Units.val_one, abs_one, Real.sqrt_one, Complex.ofReal_one, one_mul,
      Complex.real_smul, abs_inv]
    ring
  exact hswap

/-- Additive Parseval identity over `ℝ` for `ψ_{ℝ, 1}` with scaling variable `u ≠ 0`. -/
lemma parsevalR_one (f g : 𝓢(ℝ, ℂ)) {u : ℝ} (hu : u ≠ 0) :
    ∫ x : ℝ, f (u * x) * fourierR 1 g x =
      (|u|⁻¹ : ℝ) • ∫ y : ℝ, fourierR 1 f (u⁻¹ * y) * g y :=
  parsevalR_one_aux f g.continuous (g.integrable (μ := volume)) hu

private lemma parsevalC_one_aux (f : 𝓢(ℂ, ℂ)) {g : ℂ → ℂ} (hg_cont : Continuous g)
    (hg_int : Integrable g volume) {u : ℂ} (hu : u ≠ 0) :
    2 * ∫ z : ℂ, f (u * z) * fourierC 1 g z =
      ((Complex.normSq u)⁻¹ : ℝ) • (2 * ∫ w : ℂ, fourierC 1 f (u⁻¹ * w) * g w) := by
  have hjacob : ∀ (c : ℂ) (hc : c ≠ 0) (h : ℂ → ℂ),
      ∫ z : ℂ, h (c * z) = ((Complex.normSq c)⁻¹ : ℝ) • ∫ w : ℂ, h w := by
    intro c hc h
    let L : ℂ →L[ℝ] ℂ :=
      { toFun := fun z => c * z
        map_add' := mul_add _
        map_smul' := fun r z => by simp [Complex.real_smul, mul_left_comm]
        cont := continuous_const.mul continuous_id }
    have hdet : L.det = Complex.normSq c := by
      let b := Complex.basisOneI
      change LinearMap.det L.toLinearMap = Complex.normSq c
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      have h0 : b 0 = 1 := by simp [b]
      have h1 : b 1 = Complex.I := by simp [b]
      have hrepr : ∀ z : ℂ, b.repr z 0 = z.re ∧ b.repr z 1 = z.im := fun z =>
        ⟨by simp [b], by simp [b]⟩
      simp only [LinearMap.toMatrix_apply, h0, h1]
      change (b.repr (c * 1) 0) * (b.repr (c * Complex.I) 1) -
        (b.repr (c * Complex.I) 0) * (b.repr (c * 1) 1) = Complex.normSq c
      rw [(hrepr _).1, (hrepr _).2, (hrepr _).1, (hrepr _).2]
      simp [Complex.normSq]
    have hcomp := integral_image_eq_integral_abs_det_fderiv_smul (μ := (volume : Measure ℂ))
      MeasurableSet.univ (fun z _ => L.hasFDerivAt.hasFDerivWithinAt)
      (fun z₁ _ z₂ _ hz => mul_left_cancel₀ hc hz) h
    have himg : L '' Set.univ = Set.univ := by
      ext w; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      exact ⟨c⁻¹ * w, mul_inv_cancel_left₀ hc w⟩
    rw [himg, setIntegral_univ, setIntegral_univ] at hcomp
    simp only [hdet, abs_of_pos (Complex.normSq_pos.mpr hc), integral_smul] at hcomp
    rw [hcomp, smul_smul, inv_mul_cancel₀ (Complex.normSq_pos.mpr hc).ne', one_smul]; rfl
  have hf_int : Integrable (fun z : ℂ => f (u * z)) volume := by
    let eC : ℂ ≃L[ℝ] ℂ := LinearEquiv.toContinuousLinearEquiv
      { toFun := (u * ·), map_add' := mul_add u,
        map_smul' := fun r z => by simp [Complex.real_smul, mul_left_comm],
        invFun := (u⁻¹ * ·),
        left_inv := fun z => by field_simp [hu],
        right_inv := fun z => by field_simp [hu] }
    exact (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ eC f).integrable
  have hprod_int : Integrable (fun p : ℂ × ℂ => f (u * p.1) * g p.2 * psiC (p.1 * p.2)) volume := by
    refine (hf_int.norm.mul_prod hg_int.norm).mono' (by
      exact (((f.continuous.comp (continuous_const.mul continuous_fst)).mul
        (hg_cont.comp continuous_snd)).mul
        (continuous_psiC.comp (continuous_fst.mul continuous_snd))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => by simp [norm_psiC])
  have hLHS : 2 * ∫ z : ℂ, f (u * z) * fourierC 1 g z =
      4 * ∫ z : ℂ, ∫ w : ℂ, f (u * z) * g w * psiC (z * w) := by
    rw [show (4 : ℂ) = 2 * 2 by norm_num, mul_assoc]
    congr 1; rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [fourierC_eq_integral_volume]
    simp only [Units.val_one, norm_one, Complex.ofReal_one, one_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only; rw [mul_comm w z]; ring
  rw [hLHS, MeasureTheory.integral_integral_swap hprod_int]
  rw [show ((Complex.normSq u)⁻¹ : ℝ) • (2 * ∫ w : ℂ, fourierC 1 f (u⁻¹ * w) * g w) =
      4 * ∫ w : ℂ, ((Complex.normSq u)⁻¹ : ℝ) • ((2 : ℂ)⁻¹ * (fourierC 1 f (u⁻¹ * w) * g w)) by
    rw [integral_smul, integral_const_mul, Complex.real_smul, Complex.real_smul]; ring]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  have hrew : (fun z : ℂ => f (u * z) * g w * psiC (z * w)) =
      fun z : ℂ => g w * (f (u * z) * psiC ((u * z) * (u⁻¹ * w))) := by
    ext z; rw [show (u * z) * (u⁻¹ * w) = z * w by field_simp [hu]]; ring
  rw [hrew, integral_const_mul,
    hjacob u hu (fun v : ℂ => f v * psiC (v * (u⁻¹ * w))),
    fourierC_eq_integral_volume]
  simp only [Units.val_one, norm_one, Complex.ofReal_one, one_mul,
    Complex.real_smul]
  ring

/-- Additive Parseval identity over `ℂ` for `ψ_{ℂ, 1}` with scaling variable `u ≠ 0`. -/
lemma parsevalC_one (f g : 𝓢(ℂ, ℂ)) {u : ℂ} (hu : u ≠ 0) :
    2 * ∫ z : ℂ, f (u * z) * fourierC 1 g z =
      ((Complex.normSq u)⁻¹ : ℝ) • (2 * ∫ w : ℂ, fourierC 1 f (u⁻¹ * w) * g w) :=
  parsevalC_one_aux f g.continuous g.integrable hu

private lemma zetaIntegralR_mul_eq_one_aux (f : 𝓢(ℝ, ℂ)) {g : ℝ → ℂ}
    (hg_cont : Continuous g) (hg_int_L1 : Integrable g volume)
    (hghat_cont : Continuous (fourierR 1 g))
    (s τ : ℂ) (δ : ZMod 2)
    (hg_int : Integrable (fun x : ℝ => if hx : x ≠ 0 then
      g x * (realChar δ τ (Units.mk0 x hx) : ℂ) * ((|x| : ℝ) : ℂ) ^ (s - 1) else 0) volume)
    (hghat_int : Integrable (fun x : ℝ => if hx : x ≠ 0 then
      fourierR 1 g x * (realChar δ (-τ) (Units.mk0 x hx) : ℂ) * ((|x| : ℝ) : ℂ) ^ ((1 - s) - 1) else 0) volume)
    (h1 : 0 < (s + τ).re) (h2 : (s + τ).re < 1) :
    zetaIntegralR s f (realChar δ τ) *
      zetaIntegralR (1 - s) (fourierR 1 g) (realChar δ τ)⁻¹ =
    zetaIntegralR (1 - s) (fourierR 1 f) (realChar δ τ)⁻¹ *
      zetaIntegralR s g (realChar δ τ) := by
  have hchar_inv : ∀ x : ℝˣ, ((realChar δ τ)⁻¹ x : ℂ) = (realChar δ (-τ) x : ℂ) := fun x => by
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, realChar_coe, realChar_coe, mul_inv,
      ← Complex.exp_neg, show (signC (x : ℝ) ^ δ.val)⁻¹ = signC (x : ℝ) ^ δ.val by
        have hsq : signC (x : ℝ) ^ δ.val * signC (x : ℝ) ^ δ.val = 1 := by
          rw [← mul_pow, ← sq, signC_sq, one_pow]
        exact inv_eq_of_mul_eq_one_left hsq]
    ring_nf
  have hf_int := integrable_zetaIntegralR f s τ δ h1
  have hfhat_int : Integrable (fun x : ℝ => if hx : x ≠ 0 then
      fourierR 1 f x * (realChar δ (-τ) (Units.mk0 x hx) : ℂ) * ((|x| : ℝ) : ℂ) ^ ((1 - s) - 1) else 0) volume :=
    (integrable_zetaIntegralR (fourierRSchwartz f) (1 - s) (-τ) δ
      (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.neg_re] at h2 ⊢; linarith)).congr
      (Filter.Eventually.of_forall fun x => by by_cases hx : x = 0 <;> simp [hx, fourierRSchwartz_apply])
  have hneR : ∀ᵐ x : ℝ ∂volume, x ≠ 0 :=
    MeasureTheory.compl_mem_ae_iff.mpr (by simp : (volume : Measure ℝ) {0} = 0)
  have hne0_prod : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ 0 := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
    exact Measure.quasiMeasurePreserving_fst.ae hneR
  let K_L : ℝ → ℝ → ℂ := fun u x =>
    if hu : u ≠ 0 then f (u * x) * fourierR 1 g x *
      (realChar δ τ (Units.mk0 u hu) : ℂ) * ((|u| : ℝ) : ℂ) ^ (s - 1) else 0
  let K_R : ℝ → ℝ → ℂ := fun u y =>
    if hu : u ≠ 0 then ((|u|⁻¹ : ℝ) : ℂ) * (fourierR 1 f (u⁻¹ * y) * g y) *
      (realChar δ τ (Units.mk0 u hu) : ℂ) * ((|u| : ℝ) : ℂ) ^ (s - 1) else 0
  have hinv_ha : ∀ h : ℝ → ℂ,
      ∫ u : ℝ, (if u ≠ 0 then ((|u|⁻¹ : ℝ) : ℂ) * h u else 0) =
        ∫ v : ℝ, (if v ≠ 0 then ((|v|⁻¹ : ℝ) : ℂ) * h v⁻¹ else 0) := by
    intro h
    have hS : MeasurableSet (({0}ᶜ : Set ℝ)) := (measurableSet_singleton (0 : ℝ)).compl
    have hae : (volume : Measure ℝ).restrict ({0}ᶜ) = volume := Measure.restrict_eq_self_of_ae_mem hneR
    have hderiv : ∀ v ∈ ({0}ᶜ : Set ℝ), HasDerivWithinAt (fun v : ℝ => v⁻¹) (-(v ^ 2)⁻¹) {0}ᶜ v :=
      fun v hv => (hasDerivAt_inv hv).hasDerivWithinAt
    have hinj : Set.InjOn (fun v : ℝ => v⁻¹) ({0}ᶜ : Set ℝ) := fun a _ b _ hab => inv_injective hab
    have himg : (fun v : ℝ => v⁻¹) '' ({0}ᶜ : Set ℝ) = {0}ᶜ := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact inv_ne_zero hx
      · intro hy; exact ⟨y⁻¹, inv_ne_zero hy, inv_inv y⟩
    rw [← hae]
    conv_lhs => rw [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul hS hderiv hinj]
    refine setIntegral_congr_fun hS fun v hv => ?_
    have hvn : v ≠ 0 := hv
    have hvi : v⁻¹ ≠ 0 := inv_ne_zero hvn
    rw [ite_eq_left hvi, ite_eq_left hvn, Complex.real_smul, abs_neg, abs_inv, abs_pow, abs_inv, inv_inv]
    have hv_ne : ((|v| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr hvn
    push_cast; field_simp [hv_ne]
  have hinv_enn : ∀ h : ℝ → ENNReal,
      ∫⁻ u : ℝ, (if u ≠ 0 then ENNReal.ofReal |u|⁻¹ * h u else 0) =
        ∫⁻ v : ℝ, (if v ≠ 0 then ENNReal.ofReal |v|⁻¹ * h v⁻¹ else 0) := by
    intro h
    have hS : MeasurableSet (({0}ᶜ : Set ℝ)) := (measurableSet_singleton (0 : ℝ)).compl
    have hae : (volume : Measure ℝ).restrict ({0}ᶜ) = volume := Measure.restrict_eq_self_of_ae_mem hneR
    have hderiv : ∀ v ∈ ({0}ᶜ : Set ℝ), HasDerivWithinAt (fun v : ℝ => v⁻¹) (-(v ^ 2)⁻¹) {0}ᶜ v :=
      fun v hv => (hasDerivAt_inv hv).hasDerivWithinAt
    have hinj : Set.InjOn (fun v : ℝ => v⁻¹) ({0}ᶜ : Set ℝ) := fun a _ b _ hab => inv_injective hab
    have himg : (fun v : ℝ => v⁻¹) '' ({0}ᶜ : Set ℝ) = {0}ᶜ := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact inv_ne_zero hx
      · intro hy; exact ⟨y⁻¹, inv_ne_zero hy, inv_inv y⟩
    rw [← hae]
    conv_lhs => rw [← himg]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul hS hderiv hinj]
    refine setLIntegral_congr_fun hS fun v hv => ?_
    have hvn : v ≠ 0 := hv
    have hvi : v⁻¹ ≠ 0 := inv_ne_zero hvn
    rw [ite_eq_left hvi, ite_eq_left hvn, abs_neg, abs_inv, abs_pow, abs_inv, inv_inv,
      ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg |v|))]
    congr 2; have hv_ne : |v| ≠ 0 := abs_ne_zero.mpr hvn; field_simp [hv_ne]
  have hlint_scaleR : ∀ (y : ℝ) (hy : y ≠ 0) (φ : ℝ → ENNReal),
      ∫⁻ w : ℝ, φ (y * w) = ENNReal.ofReal |y|⁻¹ * ∫⁻ v : ℝ, φ v := by
    intro y hy φ
    have hderiv : ∀ w ∈ (Set.univ : Set ℝ), HasDerivWithinAt (fun w : ℝ => y * w) y Set.univ w :=
      fun w _ => by
        have hd : HasDerivAt (fun w : ℝ => y * w) (y * 1) w := (hasDerivAt_id w).const_mul y
        rw [mul_one] at hd; exact hd.hasDerivWithinAt
    have hinj : Set.InjOn (fun w : ℝ => y * w) Set.univ :=
      fun a _ b _ hab => mul_left_cancel₀ hy hab
    have himg : (fun w : ℝ => y * w) '' Set.univ = Set.univ := by
      ext v; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      exact ⟨y⁻¹ * v, mul_inv_cancel_left₀ hy v⟩
    have hcomp := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hderiv hinj φ
    rw [himg, Measure.restrict_univ] at hcomp
    calc ∫⁻ w : ℝ, φ (y * w)
        = ENNReal.ofReal |y|⁻¹ * (ENNReal.ofReal |y| * ∫⁻ w : ℝ, φ (y * w)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg y)),
            inv_mul_cancel₀ (abs_ne_zero.mpr hy), ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal |y|⁻¹ * ∫⁻ w : ℝ, ENNReal.ofReal |y| * φ (y * w) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal |y|⁻¹ * ∫⁻ v : ℝ, φ v := by rw [← hcomp]
  have hKL_eq_prod : ∀ x (hx : x ≠ (0 : ℝ)),
      ∫ u : ℝ, K_L u x =
        zetaIntegralR s f (realChar δ τ) *
          (fourierR 1 g x * (realChar δ (-τ) (Units.mk0 x hx) : ℂ) * ((|x| : ℝ) : ℂ) ^ ((1 - s) - 1)) := by
    intro x hx
    have hxp : 0 < |x| := abs_pos.mpr hx
    have hrew : (fun u : ℝ => K_L u x) = fun u : ℝ =>
        (|x| : ℝ) • (fourierR 1 g x * (realChar δ (-τ) (Units.mk0 x hx) : ℂ) * ((|x| : ℝ) : ℂ) ^ (-s)) *
        (if hux : x * u ≠ 0 then f (x * u) * (realChar δ τ (Units.mk0 (x * u) hux) : ℂ) *
          ((|x * u| : ℝ) : ℂ) ^ (s - 1) else 0) := by
      ext u; by_cases hu : u = 0
      · subst hu; simp [K_L]
      · have hux : x * u ≠ 0 := mul_ne_zero hx hu
        dsimp only [K_L]
        rw [dite_eq_left hu, dite_eq_left hux, Complex.real_smul]
        have hmul_c : (realChar δ τ (Units.mk0 (x * u) hux) : ℂ) =
            (realChar δ τ (Units.mk0 x hx) : ℂ) * (realChar δ τ (Units.mk0 u hu) : ℂ) := by
          rw [show Units.mk0 (x * u) hux = Units.mk0 x hx * Units.mk0 u hu by ext; rfl, map_mul, Units.val_mul]
        have hcan_c : (realChar δ (-τ) (Units.mk0 x hx) : ℂ) * (realChar δ τ (Units.mk0 x hx) : ℂ) = 1 := by
          rw [← hchar_inv, ← Units.val_mul, MonoidHom.inv_apply, inv_mul_cancel, Units.val_one]
        have hcan_p : ((|x| : ℝ) : ℂ) * ((|x| : ℝ) : ℂ) ^ (-s) * ((|x| : ℝ) : ℂ) ^ (s - 1) = 1 := by
          conv_lhs => arg 1; arg 1; rw [← Complex.cpow_one ((|x| : ℝ) : ℂ)]
          rw [← Complex.cpow_add _ _ (by exact_mod_cast hxp.ne'),
            ← Complex.cpow_add _ _ (by exact_mod_cast hxp.ne'),
            show (1 : ℂ) + -s + (s - 1) = 0 by ring, Complex.cpow_zero]
        rw [abs_mul,
          show ((|x| * |u| : ℝ) : ℂ) = ((|x| : ℝ) : ℂ) * ((|u| : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_cpow_ofReal_nonneg hxp.le (abs_nonneg u),
          mul_comm u x, hmul_c]
        calc f (x * u) * fourierR 1 g x * (realChar δ τ (Units.mk0 u hu) : ℂ) * ((|u| : ℝ) : ℂ) ^ (s - 1)
            = ((realChar δ (-τ) (Units.mk0 x hx) : ℂ) * (realChar δ τ (Units.mk0 x hx) : ℂ)) *
                (((|x| : ℝ) : ℂ) * ((|x| : ℝ) : ℂ) ^ (-s) * ((|x| : ℝ) : ℂ) ^ (s - 1)) *
                (f (x * u) * fourierR 1 g x * (realChar δ τ (Units.mk0 u hu) : ℂ) * ((|u| : ℝ) : ℂ) ^ (s - 1)) := by
              rw [hcan_c, hcan_p, one_mul, one_mul]
          _ = _ := by ring
    rw [hrew, integral_const_mul,
      Measure.integral_comp_mul_left
        (fun v : ℝ => if hv : v ≠ 0 then
          f v * (realChar δ τ (Units.mk0 v hv) : ℂ) * ((|v| : ℝ) : ℂ) ^ (s - 1) else 0) x,
      Complex.real_smul, Complex.real_smul, abs_inv]
    have hx_ne : ((|x| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hxp.ne'
    rw [show (1 - s) - 1 = -s by ring]
    change (((|x| : ℝ) : ℂ) * (fourierR 1 g x * (realChar δ (-τ) (Units.mk0 x hx) : ℂ) *
        ((|x| : ℝ) : ℂ) ^ (-s))) * ((((|x| : ℝ)⁻¹ : ℝ) : ℂ) * zetaIntegralR s f (realChar δ τ)) =
      zetaIntegralR s f (realChar δ τ) *
        (fourierR 1 g x * (realChar δ (-τ) (Units.mk0 x hx) : ℂ) * ((|x| : ℝ) : ℂ) ^ (-s))
    push_cast; field_simp [hx_ne]
  have hKR_eq_prod : ∀ y (hy : y ≠ (0 : ℝ)),
      ∫ u : ℝ, K_R u y =
        zetaIntegralR (1 - s) (fourierR 1 f) (realChar δ τ)⁻¹ *
          (g y * (realChar δ τ (Units.mk0 y hy) : ℂ) * ((|y| : ℝ) : ℂ) ^ (s - 1)) := by
    intro y hy
    have hyp : 0 < |y| := abs_pos.mpr hy
    have hstep1 : ∫ u : ℝ, K_R u y =
        ∫ w : ℝ, (if hw : w ≠ 0 then
          ((|w|⁻¹ : ℝ) : ℂ) * (fourierR 1 f (w * y) * g y *
            (realChar δ (-τ) (Units.mk0 w hw) : ℂ) * ((|w| : ℝ) : ℂ) ^ (1 - s)) else 0) := by
      have h := hinv_ha (fun u : ℝ => fourierR 1 f (u⁻¹ * y) * g y *
        (realChar δ τ (if hu : u ≠ 0 then Units.mk0 u hu else 1) : ℂ) * ((|u| : ℝ) : ℂ) ^ (s - 1))
      refine (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)).trans
        (h.trans (integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)))
      · by_cases hu : u = 0
        · simp [K_R, hu]
        · dsimp only [K_R]; rw [dite_eq_left hu, ite_eq_left hu, dite_eq_left hu]; ring
      · by_cases hw : w = 0
        · subst hw; simp
        · have hwi : w⁻¹ ≠ 0 := inv_ne_zero hw
          simp only [hw, hwi, ne_eq, not_false_eq_true, ↓reduceDIte, ↓reduceIte, inv_inv, abs_inv]
          have hc : (realChar δ τ (Units.mk0 w⁻¹ hwi) : ℂ) = (realChar δ (-τ) (Units.mk0 w hw) : ℂ) := by
            rw [← hchar_inv, MonoidHom.inv_apply,
              show Units.mk0 w⁻¹ hwi = (Units.mk0 w hw)⁻¹ by ext; rfl, map_inv]
          have hwp : 0 < |w| := abs_pos.mpr hw
          have hp : ((|w|⁻¹ : ℝ) : ℂ) ^ (s - 1) = ((|w| : ℝ) : ℂ) ^ (1 - s) := by
            rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast inv_ne_zero hwp.ne'),
              Complex.cpow_def_of_ne_zero (by exact_mod_cast hwp.ne'),
              ← Complex.ofReal_log (inv_nonneg.mpr hwp.le), Real.log_inv,
              ← Complex.ofReal_log hwp.le]
            congr 1; push_cast; ring
          rw [hc, hp]
    rw [hstep1]
    have hrew : (fun w : ℝ => if hw : w ≠ 0 then
          ((|w|⁻¹ : ℝ) : ℂ) * (fourierR 1 f (w * y) * g y *
            (realChar δ (-τ) (Units.mk0 w hw) : ℂ) * ((|w| : ℝ) : ℂ) ^ (1 - s)) else 0) =
        fun w : ℝ =>
          ((|y| : ℝ) : ℂ) * (g y * (realChar δ τ (Units.mk0 y hy) : ℂ) * ((|y| : ℝ) : ℂ) ^ (s - 1)) *
          (if hwy : y * w ≠ 0 then
            fourierR 1 f (y * w) * (realChar δ (-τ) (Units.mk0 (y * w) hwy) : ℂ) *
              ((|y * w| : ℝ) : ℂ) ^ ((1 - s) - 1) else 0) := by
      ext w; by_cases hw : w = 0
      · subst hw; simp
      · have hwp : 0 < |w| := abs_pos.mpr hw
        have hwy : y * w ≠ 0 := mul_ne_zero hy hw
        rw [dite_eq_left hw, dite_eq_left hwy]
        have hmul_c : (realChar δ (-τ) (Units.mk0 (y * w) hwy) : ℂ) =
            (realChar δ (-τ) (Units.mk0 y hy) : ℂ) * (realChar δ (-τ) (Units.mk0 w hw) : ℂ) := by
          rw [show Units.mk0 (y * w) hwy = Units.mk0 y hy * Units.mk0 w hw by ext; rfl, map_mul, Units.val_mul]
        have hcan_c : (realChar δ τ (Units.mk0 y hy) : ℂ) * (realChar δ (-τ) (Units.mk0 y hy) : ℂ) = 1 := by
          rw [← hchar_inv, ← Units.val_mul, MonoidHom.inv_apply, mul_inv_cancel, Units.val_one]
        rw [hmul_c, abs_mul,
          show ((|y| * |w| : ℝ) : ℂ) = ((|y| : ℝ) : ℂ) * ((|w| : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_cpow_ofReal_nonneg hyp.le hwp.le]
        have hcan_py : ((|y| : ℝ) : ℂ) * ((|y| : ℝ) : ℂ) ^ (s - 1) * ((|y| : ℝ) : ℂ) ^ ((1 - s) - 1) = 1 := by
          conv_lhs => arg 1; arg 1; rw [← Complex.cpow_one ((|y| : ℝ) : ℂ)]
          rw [← Complex.cpow_add _ _ (by exact_mod_cast hyp.ne'),
            ← Complex.cpow_add _ _ (by exact_mod_cast hyp.ne'),
            show (1 : ℂ) + (s - 1) + ((1 - s) - 1) = 0 by ring, Complex.cpow_zero]
        have hpw : ((|w| : ℝ) : ℂ)⁻¹ * ((|w| : ℝ) : ℂ) ^ (1 - s) = ((|w| : ℝ) : ℂ) ^ ((1 - s) - 1) := by
          conv_lhs => arg 1; rw [← Complex.cpow_neg_one ((|w| : ℝ) : ℂ)]
          rw [← Complex.cpow_add _ _ (by exact_mod_cast hwp.ne')]; congr 1; ring
        rw [mul_comm w y]
        calc ((|w|⁻¹ : ℝ) : ℂ) * (fourierR 1 f (y * w) * g y * (realChar δ (-τ) (Units.mk0 w hw) : ℂ) *
                ((|w| : ℝ) : ℂ) ^ (1 - s))
            = (((|w| : ℝ) : ℂ)⁻¹ * ((|w| : ℝ) : ℂ) ^ (1 - s)) *
                (fourierR 1 f (y * w) * g y * (realChar δ (-τ) (Units.mk0 w hw) : ℂ)) := by push_cast; ring
          _ = ((realChar δ τ (Units.mk0 y hy) : ℂ) * (realChar δ (-τ) (Units.mk0 y hy) : ℂ)) *
                (((|y| : ℝ) : ℂ) * ((|y| : ℝ) : ℂ) ^ (s - 1) * ((|y| : ℝ) : ℂ) ^ ((1 - s) - 1)) *
                (((|w| : ℝ) : ℂ) ^ ((1 - s) - 1) *
                  (fourierR 1 f (y * w) * g y * (realChar δ (-τ) (Units.mk0 w hw) : ℂ))) := by
              rw [hpw, hcan_c, hcan_py, one_mul, one_mul]
          _ = _ := by ring
    rw [hrew, integral_const_mul,
      Measure.integral_comp_mul_left
        (fun v : ℝ => if hv : v ≠ 0 then
          fourierR 1 f v * (realChar δ (-τ) (Units.mk0 v hv) : ℂ) * ((|v| : ℝ) : ℂ) ^ ((1 - s) - 1) else 0) y,
      Complex.real_smul, abs_inv]
    have hZ_eq : (∫ v : ℝ, if hv : v ≠ 0 then
          fourierR 1 f v * (realChar δ (-τ) (Units.mk0 v hv) : ℂ) * ((|v| : ℝ) : ℂ) ^ ((1 - s) - 1) else 0) =
        zetaIntegralR (1 - s) (fourierR 1 f) (realChar δ τ)⁻¹ := by
      rw [zetaIntegralR]; refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      by_cases hv : v = 0
      · subst hv; simp
      · simp only [hv, ne_eq, not_false_eq_true, ↓reduceDIte, hchar_inv]
    rw [hZ_eq]
    have hy_ne : ((|y| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hyp.ne'
    push_cast; field_simp [hy_ne]
  have hKL_int : Integrable (Function.uncurry K_L) volume := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integrable_prod_iff' (by
      have hc : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          f (p.1 * p.2) * fourierR 1 g p.2 *
          (signC p.1 ^ δ.val * ((|p.1| : ℝ) : ℂ) ^ τ) * ((|p.1| : ℝ) : ℂ) ^ (s - 1)) volume := by
        have hcont : ContinuousOn (fun p : ℝ × ℝ =>
            f (p.1 * p.2) * fourierR 1 g p.2 *
            (signC p.1 ^ δ.val * ((|p.1| : ℝ) : ℂ) ^ τ) * ((|p.1| : ℝ) : ℂ) ^ (s - 1))
            (({0}ᶜ : Set ℝ) ×ˢ Set.univ) := by
          refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul
            (f.continuous.comp (continuous_fst.mul continuous_snd)).continuousOn
            (hghat_cont.comp continuous_snd).continuousOn) ?_) ?_
          · refine ContinuousOn.mul ?_ ?_
            · intro p hp; refine ContinuousAt.continuousWithinAt ?_
              have hsc : (fun q : ℝ × ℝ => signC q.1) =ᶠ[𝓝 p] fun _ => signC p.1 := by
                rcases lt_or_gt_of_ne hp.1 with hlt | hgt
                · filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hlt] with q (hq : q.1 < 0)
                  simp [signC, hlt, hq]
                · filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hgt] with q (hq : 0 < q.1)
                  simp [signC, not_lt.mpr hgt.le, not_lt.mpr hq.le]
              exact (continuousAt_const.congr hsc.symm).pow δ.val
            · intro p hp
              exact ((Complex.continuous_ofReal.comp (continuous_abs.comp continuous_fst)).continuousAt.cpow
                continuousAt_const (Or.inl (by exact_mod_cast abs_pos.mpr hp.1))).continuousWithinAt
          · intro p hp
            exact ((Complex.continuous_ofReal.comp (continuous_abs.comp continuous_fst)).continuousAt.cpow
              continuousAt_const (Or.inl (by exact_mod_cast abs_pos.mpr hp.1))).continuousWithinAt
        have hS_meas : MeasurableSet (({0}ᶜ : Set ℝ) ×ˢ (Set.univ : Set ℝ)) :=
          (measurableSet_singleton (0 : ℝ)).compl.prod MeasurableSet.univ
        have hae : (volume : Measure (ℝ × ℝ)).restrict (({0}ᶜ : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = volume :=
          Measure.restrict_eq_self_of_ae_mem (hne0_prod.mono fun _ hx => ⟨hx, trivial⟩)
        rw [← hae]; exact hcont.aestronglyMeasurable hS_meas
      exact hc.congr (hne0_prod.mono fun p hp => by
        symm; dsimp only [Function.uncurry, K_L]; rw [dite_eq_left hp, realChar_coe_eq_cpow]; rfl))]
    constructor
    · filter_upwards [hneR] with x hx
      have hxp : 0 < |x| := abs_pos.mpr hx
      refine ((hf_int.norm.comp_mul_left' hx).const_mul
        (|x| * ‖fourierR 1 g x‖ * |x| ^ (-(s + τ).re))).mono' ?_ ?_
      · have hrew_x : AEStronglyMeasurable (fun u : ℝ =>
            (fourierR 1 g x * (realChar δ (-τ) (Units.mk0 x hx) : ℂ) * ((|x| : ℝ) : ℂ) ^ (-s) * ((|x| : ℝ) : ℂ)) *
              (if hux : x * u ≠ 0 then
                f (x * u) * (realChar δ τ (Units.mk0 (x * u) hux) : ℂ) * ((|x * u| : ℝ) : ℂ) ^ (s - 1)
              else 0)) volume := (hf_int.comp_mul_left' hx).aestronglyMeasurable.const_mul _
        exact hrew_x.congr (hneR.mono fun u hu => by
          have hux : x * u ≠ 0 := mul_ne_zero hx hu
          simp only [Function.uncurry, K_L, hu, hux, ne_eq, not_false_eq_true, ↓reduceDIte]
          have hmul_c : (realChar δ τ (Units.mk0 (x * u) hux) : ℂ) =
              (realChar δ τ (Units.mk0 x hx) : ℂ) * (realChar δ τ (Units.mk0 u hu) : ℂ) := by
            rw [show Units.mk0 (x * u) hux = Units.mk0 x hx * Units.mk0 u hu by ext; rfl, map_mul, Units.val_mul]
          have hcan_c : (realChar δ (-τ) (Units.mk0 x hx) : ℂ) * (realChar δ τ (Units.mk0 x hx) : ℂ) = 1 := by
            rw [← hchar_inv, ← Units.val_mul, MonoidHom.inv_apply, inv_mul_cancel, Units.val_one]
          have hcan_p : ((|x| : ℝ) : ℂ) * ((|x| : ℝ) : ℂ) ^ (-s) * ((|x| : ℝ) : ℂ) ^ (s - 1) = 1 := by
            conv_lhs => arg 1; arg 1; rw [← Complex.cpow_one ((|x| : ℝ) : ℂ)]
            rw [← Complex.cpow_add _ _ (by exact_mod_cast hxp.ne'),
              ← Complex.cpow_add _ _ (by exact_mod_cast hxp.ne'),
              show (1 : ℂ) + -s + (s - 1) = 0 by ring, Complex.cpow_zero]
          rw [abs_mul, show ((|x| * |u| : ℝ) : ℂ) = ((|x| : ℝ) : ℂ) * ((|u| : ℝ) : ℂ) by push_cast; rfl,
            Complex.mul_cpow_ofReal_nonneg hxp.le (abs_nonneg u), mul_comm u x, hmul_c]
          calc _ = ((realChar δ (-τ) (Units.mk0 x hx) : ℂ) * (realChar δ τ (Units.mk0 x hx) : ℂ)) *
                  (((|x| : ℝ) : ℂ) * ((|x| : ℝ) : ℂ) ^ (-s) * ((|x| : ℝ) : ℂ) ^ (s - 1)) *
                  (f (x * u) * fourierR 1 g x * (realChar δ τ (Units.mk0 u hu) : ℂ) * ((|u| : ℝ) : ℂ) ^ (s - 1)) := by ring
            _ = _ := by rw [hcan_c, hcan_p, one_mul, one_mul])
      · filter_upwards [hneR] with u hu
        have hux : x * u ≠ 0 := mul_ne_zero hx hu
        have hup : 0 < |u| := abs_pos.mpr hu
        dsimp only [Function.uncurry, K_L]
        rw [dite_eq_left hu, dite_eq_left hux]
        simp only [norm_mul, realChar_coe_eq_cpow, Units.val_mk0, norm_pow,
          Complex.norm_cpow_eq_rpow_re_of_pos hup,
          Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hxp hup),
          abs_mul, Real.mul_rpow hxp.le hup.le]
        have hs_s : ∀ t : ℝ, ‖signC t‖ = 1 := fun t => by by_cases hlt : t < 0 <;> simp [signC, hlt]
        simp only [hs_s, one_pow, one_mul, mul_comm u x]
        have hx_c : |x| * |x| ^ (-(s + τ).re) * |x| ^ (τ.re + (s - 1).re) = 1 := by
          conv_lhs => arg 1; arg 1; rw [← Real.rpow_one |x|]
          rw [← Real.rpow_add hxp, ← Real.rpow_add hxp,
            show (1 : ℝ) + -(s + τ).re + (τ.re + (s - 1).re) = 0 by simp; ring, Real.rpow_zero]
        apply le_of_eq
        have hrhs : |x| * ‖fourierR 1 g x‖ * |x| ^ (-(s + τ).re) *
            (‖f (x * u)‖ * (|x| ^ τ.re * |u| ^ τ.re) * (|x| ^ (s - 1).re * |u| ^ (s - 1).re)) =
            ‖f (x * u)‖ * ‖fourierR 1 g x‖ * |u| ^ τ.re * |u| ^ (s - 1).re := by
          calc _ = (|x| * |x| ^ (-(s + τ).re) * (|x| ^ τ.re * |x| ^ (s - 1).re)) *
                  (‖f (x * u)‖ * ‖fourierR 1 g x‖ * |u| ^ τ.re * |u| ^ (s - 1).re) := by ring
            _ = (|x| * |x| ^ (-(s + τ).re) * |x| ^ (τ.re + (s - 1).re)) *
                  (‖f (x * u)‖ * ‖fourierR 1 g x‖ * |u| ^ τ.re * |u| ^ (s - 1).re) := by
                rw [Real.rpow_add hxp]
            _ = _ := by rw [hx_c, one_mul]
        rw [show ‖f (x * u)‖ * ‖fourierR 1 g x‖ * |u| ^ τ.re * |u| ^ (s - 1).re = _ from hrhs.symm]
    · have hnorm_int : ∀ x ≠ (0 : ℝ), ∫ u : ℝ, ‖K_L u x‖ =
          (∫ v : ℝ, ‖if hv : v ≠ 0 then
            f v * (realChar δ τ (Units.mk0 v hv) : ℂ) * ((|v| : ℝ) : ℂ) ^ (s - 1) else 0‖) *
          ‖if hx' : x ≠ 0 then
            fourierR 1 g x * (realChar δ (-τ) (Units.mk0 x hx') : ℂ) * ((|x| : ℝ) : ℂ) ^ ((1 - s) - 1) else 0‖ := by
        intro x hx
        have hxp : 0 < |x| := abs_pos.mpr hx
        have hrew : (fun u : ℝ => ‖K_L u x‖) = fun u : ℝ =>
            (|x| * ‖if hx' : x ≠ 0 then
              fourierR 1 g x * (realChar δ (-τ) (Units.mk0 x hx') : ℂ) *
                ((|x| : ℝ) : ℂ) ^ ((1 - s) - 1) else 0‖) *
            ‖if hux : x * u ≠ 0 then
              f (x * u) * (realChar δ τ (Units.mk0 (x * u) hux) : ℂ) *
                ((|x * u| : ℝ) : ℂ) ^ (s - 1) else 0‖ := by
          ext u; by_cases hu : u = 0
          · subst hu; simp [K_L]
          · have hux : x * u ≠ 0 := mul_ne_zero hx hu
            have hup : 0 < |u| := abs_pos.mpr hu
            dsimp only [K_L]
            rw [dite_eq_left hu, dite_eq_left hx, dite_eq_left hux]
            simp only [norm_mul, realChar_coe_eq_cpow, Units.val_mk0, norm_pow,
              Complex.norm_cpow_eq_rpow_re_of_pos hup,
              Complex.norm_cpow_eq_rpow_re_of_pos hxp,
              Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hxp hup),
              abs_mul, Real.mul_rpow hxp.le hup.le]
            have hs_s : ∀ t : ℝ, ‖signC t‖ = 1 := fun t => by by_cases hlt : t < 0 <;> simp [signC, hlt]
            simp only [hs_s, one_pow, one_mul, mul_comm u x]
            have hxc : |x| * |x| ^ (-τ).re * |x| ^ ((1 - s) - 1).re * |x| ^ τ.re * |x| ^ (s - 1).re = 1 := by
              conv_lhs => arg 1; arg 1; arg 1; arg 1; rw [← Real.rpow_one |x|]
              rw [← Real.rpow_add hxp, ← Real.rpow_add hxp, ← Real.rpow_add hxp, ← Real.rpow_add hxp,
                show (1 : ℝ) + (-τ).re + ((1 - s) - 1).re + τ.re + (s - 1).re = 0 by simp; ring,
                Real.rpow_zero]
            calc ‖f (x * u)‖ * ‖fourierR 1 g x‖ * |u| ^ τ.re * |u| ^ (s - 1).re
                = (|x| * |x| ^ (-τ).re * |x| ^ ((1 - s) - 1).re * |x| ^ τ.re * |x| ^ (s - 1).re) *
                    (‖f (x * u)‖ * ‖fourierR 1 g x‖ * |u| ^ τ.re * |u| ^ (s - 1).re) := by
                  rw [hxc, one_mul]
              _ = _ := by ring
        rw [hrew, integral_const_mul,
          Measure.integral_comp_mul_left
            (fun v : ℝ => ‖if hv : v ≠ 0 then
              f v * (realChar δ τ (Units.mk0 v hv) : ℂ) * ((|v| : ℝ) : ℂ) ^ (s - 1) else 0‖) x,
          smul_eq_mul, abs_inv]
        set a := ‖if hx' : x ≠ 0 then
          fourierR 1 g x * (realChar δ (-τ) (Units.mk0 x hx') : ℂ) * ((|x| : ℝ) : ℂ) ^ ((1 - s) - 1) else 0‖
        set b := ∫ v : ℝ, ‖if hv : v ≠ 0 then
          f v * (realChar δ τ (Units.mk0 v hv) : ℂ) * ((|v| : ℝ) : ℂ) ^ (s - 1) else 0‖
        rw [show |x| * a * (|x|⁻¹ * b) = (|x| * |x|⁻¹) * (b * a) by ring,
          mul_inv_cancel₀ hxp.ne', one_mul]
      exact (hghat_int.norm.const_mul (∫ v : ℝ, ‖if hv : v ≠ 0 then
        f v * (realChar δ τ (Units.mk0 v hv) : ℂ) * ((|v| : ℝ) : ℂ) ^ (s - 1) else 0‖)).congr
        (hneR.mono fun x hx => (hnorm_int x hx).symm)
  have hKR_meas : AEStronglyMeasurable (Function.uncurry K_R) volume := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        ((|p.1|⁻¹ : ℝ) : ℂ) * (fourierR 1 f (p.1⁻¹ * p.2) * g p.2) *
        (signC p.1 ^ δ.val * ((|p.1| : ℝ) : ℂ) ^ τ) * ((|p.1| : ℝ) : ℂ) ^ (s - 1))
        (({0}ᶜ : Set ℝ) ×ˢ Set.univ) := by
      refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_) ?_
      · intro p hp
        exact (Complex.continuous_ofReal.continuousAt.comp
          ((continuous_abs.comp continuous_fst).continuousAt.inv₀
            (abs_ne_zero.mpr hp.1))).continuousWithinAt
      · refine ContinuousOn.mul ?_ (hg_cont.comp continuous_snd).continuousOn
        intro p hp
        simp_rw [← fourierRSchwartz_apply]
        have hcomp : ContinuousAt (fun q : ℝ × ℝ => q.1⁻¹ * q.2) p :=
          (continuous_fst.continuousAt.inv₀ hp.1).mul continuous_snd.continuousAt
        exact ((fourierRSchwartz f).continuous.continuousAt.comp hcomp).continuousWithinAt
      · refine ContinuousOn.mul ?_ ?_
        · intro p hp; refine ContinuousAt.continuousWithinAt ?_
          have hsc : (fun q : ℝ × ℝ => signC q.1) =ᶠ[𝓝 p] fun _ => signC p.1 := by
            rcases lt_or_gt_of_ne hp.1 with hlt | hgt
            · filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hlt] with q (hq : q.1 < 0)
              simp [signC, hlt, hq]
            · filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hgt] with q (hq : 0 < q.1)
              simp [signC, not_lt.mpr hgt.le, not_lt.mpr hq.le]
          exact (continuousAt_const.congr hsc.symm).pow δ.val
        · intro p hp
          exact ((Complex.continuous_ofReal.comp (continuous_abs.comp continuous_fst)).continuousAt.cpow
            continuousAt_const (Or.inl (by exact_mod_cast abs_pos.mpr hp.1))).continuousWithinAt
      · intro p hp
        exact ((Complex.continuous_ofReal.comp (continuous_abs.comp continuous_fst)).continuousAt.cpow
          continuousAt_const (Or.inl (by exact_mod_cast abs_pos.mpr hp.1))).continuousWithinAt
    have hS_meas : MeasurableSet (({0}ᶜ : Set ℝ) ×ˢ (Set.univ : Set ℝ)) :=
      (measurableSet_singleton (0 : ℝ)).compl.prod MeasurableSet.univ
    have hae : (volume : Measure (ℝ × ℝ)).restrict (({0}ᶜ : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = volume :=
      Measure.restrict_eq_self_of_ae_mem (hne0_prod.mono fun _ hx => ⟨hx, trivial⟩)
    have hc : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        ((|p.1|⁻¹ : ℝ) : ℂ) * (fourierR 1 f (p.1⁻¹ * p.2) * g p.2) *
        (signC p.1 ^ δ.val * ((|p.1| : ℝ) : ℂ) ^ τ) * ((|p.1| : ℝ) : ℂ) ^ (s - 1)) volume := by
      rw [← hae]; exact hcont.aestronglyMeasurable hS_meas
    exact hc.congr (hne0_prod.mono fun p hp => by
      symm; dsimp only [Function.uncurry, K_R]; rw [dite_eq_left hp, realChar_coe_eq_cpow]; rfl)
  have hKR_int : Integrable (Function.uncurry K_R) volume := by
    refine ⟨hKR_meas, ?_⟩
    change (∫⁻ p : ℝ × ℝ, ‖Function.uncurry K_R p‖ₑ) < ∞
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      lintegral_prod_symm _ hKR_meas.enorm]
    have hinner : ∀ y ≠ (0 : ℝ),
        ∫⁻ u : ℝ, ‖K_R u y‖ₑ =
          (∫⁻ v : ℝ, ‖if hv : v ≠ 0 then
            fourierR 1 f v * (realChar δ (-τ) (Units.mk0 v hv) : ℂ) * ((|v| : ℝ) : ℂ) ^ ((1 - s) - 1) else 0‖ₑ) *
          ‖if hy' : y ≠ 0 then
            g y * (realChar δ τ (Units.mk0 y hy') : ℂ) * ((|y| : ℝ) : ℂ) ^ (s - 1) else 0‖ₑ := by
      intro y hy
      have hyp : 0 < |y| := abs_pos.mpr hy
      have h1 : ∫⁻ u : ℝ, ‖K_R u y‖ₑ =
          ∫⁻ w : ℝ, (if w ≠ 0 then ENNReal.ofReal |w|⁻¹ *
            ENNReal.ofReal (‖fourierR 1 f (w * y)‖ * ‖g y‖ * |w| ^ (1 - s - τ).re) else 0) := by
        have h := hinv_enn (fun u => ENNReal.ofReal (‖fourierR 1 f (u⁻¹ * y)‖ * ‖g y‖ * |u| ^ (τ.re + (s - 1).re)))
        refine (lintegral_congr fun u => ?_).trans (h.trans (lintegral_congr fun w => ?_))
        · by_cases hu : u = 0
          · subst hu; simp [K_R]
          · have hup : 0 < |u| := abs_pos.mpr hu
            dsimp only [K_R]; rw [dite_eq_left hu, ite_eq_left hu]
            simp only [← ofReal_norm, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (inv_nonneg.mpr hup.le), realChar_coe_eq_cpow, Units.val_mk0,
              norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hup,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hup.le)]
            have hs1 : ‖signC u‖ = 1 := by by_cases hlt : u < 0 <;> simp [signC, hlt]
            rw [hs1, one_pow, one_mul, Real.rpow_add hup]; congr 1; ring
        · by_cases hw : w = 0
          · subst hw; simp
          · have hwp : 0 < |w| := abs_pos.mpr hw
            rw [ite_eq_left hw, ite_eq_left hw, inv_inv, abs_inv,
              Real.inv_rpow hwp.le, ← Real.rpow_neg hwp.le]
            congr 2; congr 1; simp; ring
      rw [h1]
      set c := ‖if hy' : y ≠ 0 then
        g y * (realChar δ τ (Units.mk0 y hy') : ℂ) * ((|y| : ℝ) : ℂ) ^ (s - 1) else 0‖ₑ
      have hrew : (fun w : ℝ => if w ≠ 0 then ENNReal.ofReal |w|⁻¹ *
            ENNReal.ofReal (‖fourierR 1 f (w * y)‖ * ‖g y‖ * |w| ^ (1 - s - τ).re) else 0) =
          fun w : ℝ => (ENNReal.ofReal |y| * c) *
            ‖if hwy : y * w ≠ 0 then
              fourierR 1 f (y * w) * (realChar δ (-τ) (Units.mk0 (y * w) hwy) : ℂ) *
                ((|y * w| : ℝ) : ℂ) ^ ((1 - s) - 1) else 0‖ₑ := by
        ext w; by_cases hw : w = 0
        · subst hw; simp
        · have hwp : 0 < |w| := abs_pos.mpr hw
          have hwy : y * w ≠ 0 := mul_ne_zero hy hw
          rw [ite_eq_left hw, dite_eq_left hwy]
          have hs_s : ∀ t : ℝ, ‖signC t‖ = 1 := fun t => by by_cases hlt : t < 0 <;> simp [signC, hlt]
          simp only [c, dite_eq_left hy, ← ofReal_norm, norm_mul, realChar_coe_eq_cpow,
            Units.val_mk0, norm_pow, hs_s, one_pow, one_mul,
            Complex.norm_cpow_eq_rpow_re_of_pos hyp,
            Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hyp hwp),
            abs_mul, Real.mul_rpow hyp.le hwp.le, mul_comm w y,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hwp.le),
            ← ENNReal.ofReal_mul hyp.le]
          rw [← ENNReal.ofReal_mul (by positivity :
            0 ≤ |y| * (‖g y‖ * |y| ^ τ.re * |y| ^ (s - 1).re))]
          congr 1
          have hyc : |y| * |y| ^ τ.re * |y| ^ (s - 1).re * |y| ^ (-τ).re * |y| ^ ((1 - s) - 1).re = 1 := by
            conv_lhs => arg 1; arg 1; arg 1; arg 1; rw [← Real.rpow_one |y|]
            rw [← Real.rpow_add hyp, ← Real.rpow_add hyp, ← Real.rpow_add hyp, ← Real.rpow_add hyp,
              show (1 : ℝ) + τ.re + (s - 1).re + (-τ).re + ((1 - s) - 1).re = 0 by simp; ring,
              Real.rpow_zero]
          have hwc : |w|⁻¹ * |w| ^ (1 - s - τ).re = |w| ^ (-τ).re * |w| ^ ((1 - s) - 1).re := by
            conv_lhs => arg 1; rw [← Real.rpow_neg_one |w|]
            rw [← Real.rpow_add hwp, ← Real.rpow_add hwp]; congr 1; simp; ring
          calc |w|⁻¹ * (‖fourierR 1 f (y * w)‖ * ‖g y‖ * |w| ^ (1 - s - τ).re)
              = (|w|⁻¹ * |w| ^ (1 - s - τ).re) * (‖fourierR 1 f (y * w)‖ * ‖g y‖) := by ring
            _ = (|y| * |y| ^ τ.re * |y| ^ (s - 1).re * |y| ^ (-τ).re * |y| ^ ((1 - s) - 1).re) *
                  ((|w| ^ (-τ).re * |w| ^ ((1 - s) - 1).re) * (‖fourierR 1 f (y * w)‖ * ‖g y‖)) := by
                rw [hwc, hyc, one_mul]
            _ = _ := by ring
      rw [hrew, lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp [c])),
        hlint_scaleR y hy (fun v : ℝ => ‖if hv : v ≠ 0 then
          fourierR 1 f v * (realChar δ (-τ) (Units.mk0 v hv) : ℂ) * ((|v| : ℝ) : ℂ) ^ ((1 - s) - 1) else 0‖ₑ)]
      rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul hyp.le, mul_inv_cancel₀ hyp.ne',
        ENNReal.ofReal_one, one_mul, mul_comm]
    simp only [Function.uncurry]
    rw [lintegral_congr_ae (hneR.mono fun y hy => hinner y hy),
      lintegral_const_mul' _ _ hfhat_int.2.ne]
    exact ENNReal.mul_lt_top hfhat_int.2 hg_int.2
  have hL : ∫ u : ℝ, ∫ x : ℝ, K_L u x =
      zetaIntegralR s f (realChar δ τ) * zetaIntegralR (1 - s) (fourierR 1 g) (realChar δ τ)⁻¹ := by
    rw [MeasureTheory.integral_integral_swap hKL_int]
    have hrhs_eq : zetaIntegralR s f (realChar δ τ) *
        zetaIntegralR (1 - s) (fourierR 1 g) (realChar δ τ)⁻¹ =
      ∫ x : ℝ, zetaIntegralR s f (realChar δ τ) * (if hx : x ≠ 0 then
        fourierR 1 g x * ((realChar δ τ)⁻¹ (Units.mk0 x hx) : ℂ) * ((|x| : ℝ) : ℂ) ^ ((1 - s) - 1) else 0) := by
      rw [integral_const_mul]; rfl
    rw [hrhs_eq]
    refine integral_congr_ae (hneR.mono fun x hx => ?_)
    dsimp only; rw [hKL_eq_prod x hx, dite_eq_left hx, hchar_inv]
  have hR : ∫ u : ℝ, ∫ y : ℝ, K_R u y =
      zetaIntegralR (1 - s) (fourierR 1 f) (realChar δ τ)⁻¹ * zetaIntegralR s g (realChar δ τ) := by
    rw [MeasureTheory.integral_integral_swap hKR_int]
    have hrhs_eq : zetaIntegralR (1 - s) (fourierR 1 f) (realChar δ τ)⁻¹ *
        zetaIntegralR s g (realChar δ τ) =
      ∫ y : ℝ, zetaIntegralR (1 - s) (fourierR 1 f) (realChar δ τ)⁻¹ * (if hy : y ≠ 0 then
        g y * (realChar δ τ (Units.mk0 y hy) : ℂ) * ((|y| : ℝ) : ℂ) ^ (s - 1) else 0) := by
      rw [integral_const_mul]; rfl
    rw [hrhs_eq]
    refine integral_congr_ae (hneR.mono fun y hy => ?_)
    dsimp only; rw [hKR_eq_prod y hy, dite_eq_left hy]
  have hmid : (∫ u : ℝ, ∫ x : ℝ, K_L u x) = ∫ u : ℝ, ∫ y : ℝ, K_R u y := by
    refine integral_congr_ae (hneR.mono fun u hu => ?_)
    have hp := parsevalR_one_aux f hg_cont hg_int_L1 hu
    have h := congrArg (fun z : ℂ => z * ((realChar δ τ (Units.mk0 u hu) : ℂ) * ((|u| : ℝ) : ℂ) ^ (s - 1))) hp
    simp only [Complex.real_smul, ← integral_mul_const, ← integral_const_mul] at h
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans
      (h.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)))
    · dsimp only [K_L]; rw [dite_eq_left hu]; ring
    · dsimp only [K_R]; rw [dite_eq_left hu]; ring
  rw [← hL, hmid, hR]

/-- Tate's multiplication formula over `ℝ` for `ψ_{ℝ, 1}` (distinct integration variable `u`). -/
theorem zetaIntegralR_mul_eq_one (f g : 𝓢(ℝ, ℂ)) (s τ : ℂ) (δ : ZMod 2)
    (h1 : 0 < (s + τ).re) (h2 : (s + τ).re < 1) :
    zetaIntegralR s f (realChar δ τ) *
      zetaIntegralR (1 - s) (fourierR 1 g) (realChar δ τ)⁻¹ =
    zetaIntegralR (1 - s) (fourierR 1 f) (realChar δ τ)⁻¹ *
      zetaIntegralR s g (realChar δ τ) :=
  zetaIntegralR_mul_eq_one_aux f g.continuous (g.integrable (μ := volume))
    (by rw [show fourierR 1 (⇑g) = ⇑(fourierRSchwartz g) from funext fun x => (fourierRSchwartz_apply g x).symm]
        exact (fourierRSchwartz g).continuous) s τ δ
    (integrable_zetaIntegralR g s τ δ h1)
    ((integrable_zetaIntegralR (fourierRSchwartz g) (1 - s) (-τ) δ
      (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.neg_re] at h2 ⊢; linarith)).congr
      (Filter.Eventually.of_forall fun x => by by_cases hx : x = 0 <;> simp [hx, fourierRSchwartz_apply]))
    h1 h2

/-- Local functional equation over `ℝ` for ALL Schwartz functions `f : 𝓢(ℝ, ℂ)` and ALL
fixed `a ∈ ℝˣ` on the convergence strip `0 < Re(s + τ) < 1` (Tate 1950, §2.5; Tate 1979, §3.1). -/
theorem zetaIntegralR_functional_eq (f : 𝓢(ℝ, ℂ)) (s τ : ℂ) (δ : ZMod 2) (a : ℝˣ)
    (h1 : 0 < (s + τ).re) (h2 : (s + τ).re < 1) :
    zetaIntegralR (1 - s) (fourierR a f) (realChar δ τ)⁻¹ =
      gammaFactorIrredR1 δ τ s a * zetaIntegralR s f (realChar δ τ) := by
  have hd_nn : (0 : ℝ) ≤ (δ.val : ℝ) := Nat.cast_nonneg _
  have h1' : 0 < (s + τ + (δ.val : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re] at h1 ⊢; linarith
  have h2' : 0 < ((1 - s) + (-τ) + (δ.val : ℂ)).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at h2 ⊢
    linarith
  have hf_std : fourierR 1 (stdTestR δ) = fun y => Complex.I ^ δ.val * stdTestR δ y :=
    funext (fourierR_stdTestR δ)
  have hstd_zint := integrable_zetaIntegralR_of_decay (stdTestR_continuous δ) (stdTestR_decay δ) s τ δ h1
  have hstd_hat_zint : Integrable (fun x : ℝ => if hx : x ≠ 0 then
      fourierR 1 (stdTestR δ) x * (realChar δ (-τ) (Units.mk0 x hx) : ℂ) * ((|x| : ℝ) : ℂ) ^ ((1 - s) - 1) else 0) volume := by
    have h := (integrable_zetaIntegralR_of_decay (stdTestR_continuous δ) (stdTestR_decay δ) (1 - s) (-τ) δ
      (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.neg_re] at h2 ⊢; linarith)).const_mul
        (Complex.I ^ δ.val)
    exact h.congr (Filter.Eventually.of_forall fun x => by
      by_cases hx : x = 0 <;> simp [hx, hf_std, mul_assoc])
  have hmul := zetaIntegralR_mul_eq_one_aux f (stdTestR_continuous δ) (stdTestR_integrable δ)
    (by rw [hf_std]; exact continuous_const.mul (stdTestR_continuous δ)) s τ δ hstd_zint hstd_hat_zint h1 h2
  have hstd := zetaIntegralR_stdTestR_functional_eq s τ δ 1 h1' h2'
  have hstd_ne : zetaIntegralR s (stdTestR δ) (realChar δ τ) ≠ 0 := by
    rw [zetaIntegralR_stdTestR s τ δ h1']
    exact Complex.Gammaℝ_ne_zero_of_re_pos h1'
  have hfe1 : zetaIntegralR (1 - s) (fourierR 1 f) (realChar δ τ)⁻¹ =
      gammaFactorIrredR1 δ τ s 1 * zetaIntegralR s f (realChar δ τ) := by
    rw [hstd] at hmul
    apply mul_right_cancel₀ hstd_ne
    calc zetaIntegralR (1 - s) (fourierR 1 f) (realChar δ τ)⁻¹ *
            zetaIntegralR s (stdTestR δ) (realChar δ τ)
        = zetaIntegralR s f (realChar δ τ) *
            (gammaFactorIrredR1 δ τ s 1 * zetaIntegralR s (stdTestR δ) (realChar δ τ)) := hmul.symm
      _ = (gammaFactorIrredR1 δ τ s 1 * zetaIntegralR s f (realChar δ τ)) *
            zetaIntegralR s (stdTestR δ) (realChar δ τ) := by ring
  rw [zetaIntegralR_fourier_scale]
  have hinv_eq : (realChar δ τ)⁻¹ = realChar δ (-τ) := by
    ext x; rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, realChar_coe, realChar_coe, mul_inv,
      ← Complex.exp_neg, show (signC (x : ℝ) ^ δ.val)⁻¹ = signC (x : ℝ) ^ δ.val by
        have hsq : signC (x : ℝ) ^ δ.val * signC (x : ℝ) ^ δ.val = 1 := by
          rw [← mul_pow, ← sq, signC_sq, one_pow]
        exact inv_eq_of_mul_eq_one_left hsq]
    ring_nf
  have hscale_char : (realChar δ (s + τ - 1 / 2) a : ℂ) =
      detIrredR (Sum.inl (δ, τ)) a * ((|(a : ℝ)| : ℝ) : ℂ) ^ (s - 1 / 2) := by
    simp only [detIrredR, realChar_coe_eq_cpow]
    rw [mul_assoc, ← Complex.cpow_add _ _ (by exact_mod_cast abs_ne_zero.mpr a.ne_zero)]
    congr 2; ring
  rw [← hinv_eq, hfe1, ← mul_assoc, gammaFactorIrredR1, gammaFactorIrredR1,
    epsFactorIrredR1_scale δ τ s a, hscale_char]; ring

/-- Inversion invariance of the multiplicative Haar measure `d×z = 2 dx dy / |z|²` on `ℂ`
in `ENNReal` form, proved via polar coordinates `(r, θ) ↦ (r⁻¹, -θ)`. -/
private lemma lintegral_inv_haarC {h : ℂ → ENNReal} (hh : Measurable h) :
    ∫⁻ z : ℂ, (if z ≠ 0 then ENNReal.ofReal (Complex.normSq z)⁻¹ * h z else 0) =
      ∫⁻ w : ℂ, (if w ≠ 0 then ENNReal.ofReal (Complex.normSq w)⁻¹ * h w⁻¹ else 0) := by
  have hto_polar : ∀ φ : ℂ → ENNReal,
      ∫⁻ z : ℂ, φ z =
        ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * φ (Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2) := by
    intro φ
    have htr := Complex.volume_preserving_equiv_real_prod.lintegral_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun q : ℝ × ℝ => φ (Complex.mk q.1 q.2))
    rw [show (∫⁻ z : ℂ, φ z) = ∫⁻ q : ℝ × ℝ, φ (Complex.mk q.1 q.2) by
      convert htr using 1; refine lintegral_congr fun z => ?_; simp [Complex.measurableEquivRealProd]]
    rw [← lintegral_comp_polarCoord_symm]
    simp_rw [smul_eq_mul]
  have hpol_eq : ∀ p : ℝ × ℝ,
      Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2 =
        (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
    intro p
    apply Complex.ext <;>
      simp [polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hmeas_pol : ∀ (ψ : ℂ → ENNReal), Measurable ψ →
      Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 *
        (if Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2 ≠ 0 then
          ENNReal.ofReal (Complex.normSq (Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2))⁻¹ *
            ψ (Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2) else 0)) := by
    intro ψ hψ
    have hcp : Continuous (fun p : ℝ × ℝ => Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2) := by
      have : (fun p : ℝ × ℝ => Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2) =
          fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := funext hpol_eq
      rw [this]; fun_prop
    have hns : Measurable (fun p : ℝ × ℝ =>
        Complex.normSq (Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2)) := by
      have : (fun p : ℝ × ℝ => Complex.normSq (Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2)) =
          fun p : ℝ × ℝ => ‖Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2‖ ^ 2 :=
        funext fun p => Complex.normSq_eq_norm_sq _
      rw [this]; exact (hcp.norm.pow 2).measurable
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (Measurable.ite (hcp.measurable (measurableSet_singleton 0).compl)
        ((ENNReal.measurable_ofReal.comp hns.inv).mul (hψ.comp hcp.measurable)) measurable_const)
  have hrew : ∀ (ψ : ℂ → ENNReal), Measurable ψ →
      ∫⁻ z : ℂ, (if z ≠ 0 then ENNReal.ofReal (Complex.normSq z)⁻¹ * ψ z else 0) =
        ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          ∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal r⁻¹ * ψ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro ψ hψ
    rw [hto_polar, polarCoord_target,
      show (volume : Measure (ℝ × ℝ)).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) =
        ((volume : Measure ℝ).restrict (Set.Ioi 0)).prod ((volume : Measure ℝ).restrict (Set.Ioo (-Real.pi) Real.pi)) from
      (Measure.prod_restrict _ _).symm,
      lintegral_prod_symm _ (hmeas_pol ψ hψ).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hz_eq : Complex.mk (polarCoord.symm (r, θ)).1 (polarCoord.symm (r, θ)).2 =
        (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := hpol_eq (r, θ)
    have hz_ne : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)
    have hns : Complex.normSq ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = r ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hz_eq, ite_eq_left hz_ne, hns, ← mul_assoc, ← ENNReal.ofReal_mul hr.le]
    congr 2; field_simp [hr.ne']
  rw [hrew h hh, hrew (fun w => h w⁻¹) (hh.comp measurable_inv)]
  have hneg_Ioo : ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r⁻¹ * h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r⁻¹ * h ((r : ℂ) * Complex.exp (((-θ) : ℂ) * Complex.I)) := by
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume := Measure.measurePreserving_neg volume
    have hcomp := hmp.setLIntegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun θ : ℝ => ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r⁻¹ * h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (Set.Ioo (-Real.pi) Real.pi)
    have himg : Neg.neg '' Set.Ioo (-Real.pi) Real.pi = Set.Ioo (-Real.pi) Real.pi := by
      ext θ; constructor
      · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · intro ⟨h1, h2⟩; exact ⟨-θ, ⟨by linarith, by linarith⟩, neg_neg θ⟩
    rw [himg] at hcomp; simpa using hcomp.symm
  rw [hneg_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun r : ℝ => r⁻¹) (-(r ^ 2)⁻¹) (Set.Ioi 0) r :=
    fun r hr => (hasDerivAt_inv hr.ne').hasDerivWithinAt
  have hinj : Set.InjOn (fun r : ℝ => r⁻¹) (Set.Ioi 0) := fun a _ b _ hab => inv_injective hab
  have himg : (fun r : ℝ => r⁻¹) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext r; constructor
    · rintro ⟨t, ht, rfl⟩; exact inv_pos.mpr ht
    · intro hr; exact ⟨r⁻¹, inv_pos.mpr hr, inv_inv r⟩
  conv_lhs => rw [← himg]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hinv_z : ((r⁻¹ : ℝ) : ℂ) * Complex.exp (((-θ) : ℂ) * Complex.I) =
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
    rw [mul_inv, Complex.ofReal_inv, ← Complex.exp_neg]; congr 2; ring
  rw [hinv_z, abs_neg, abs_inv, inv_inv, abs_pow, abs_of_pos hr,
    ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg r))]
  congr 2; field_simp [hr.ne']

/-- Inversion invariance of the multiplicative Haar measure `d×z = 2 dx dy / |z|²` on `ℂ`
for Bochner integrals, proved via polar coordinates `(r, θ) ↦ (r⁻¹, -θ)`. -/
private lemma integral_inv_haarC {h : ℂ → ℂ} (hh : Measurable h)
    (hint : Integrable (fun z : ℂ =>
      if z ≠ 0 then ((Complex.normSq z)⁻¹ : ℝ) • h z else 0) volume) :
    ∫ z : ℂ, (if z ≠ 0 then ((Complex.normSq z)⁻¹ : ℝ) • h z else 0) =
      ∫ w : ℂ, (if w ≠ 0 then ((Complex.normSq w)⁻¹ : ℝ) • h w⁻¹ else 0) := by
  have hto_polar : ∀ φ : ℂ → ℂ,
      ∫ z : ℂ, φ z =
        ∫ p in polarCoord.target, p.1 • φ (Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2) := by
    intro φ
    have htr := Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun q : ℝ × ℝ => φ (Complex.mk q.1 q.2))
    rw [show (∫ z : ℂ, φ z) = ∫ q : ℝ × ℝ, φ (Complex.mk q.1 q.2) by
      convert htr using 1; refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp [Complex.measurableEquivRealProd]]
    rw [← integral_comp_polarCoord_symm]
  have hpol_eq : ∀ p : ℝ × ℝ,
      Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2 =
        (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
    intro p
    apply Complex.ext <;>
      simp [polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hpol_int : IntegrableOn (fun p : ℝ × ℝ =>
      p.1 • (if Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2 ≠ 0 then
        ((Complex.normSq (Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2))⁻¹ : ℝ) •
          h (Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2) else 0)) polarCoord.target volume := by
    have hns_m : Measurable (fun z : ℂ => Complex.normSq z) := by
      have : (fun z : ℂ => Complex.normSq z) = fun z : ℂ => ‖z‖ ^ 2 := funext Complex.normSq_eq_norm_sq
      rw [this]; exact measurable_norm.pow_const 2
    have hcp : Continuous (fun p : ℝ × ℝ => Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2) := by
      have : (fun p : ℝ × ℝ => Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2) =
          fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := funext hpol_eq
      rw [this]; fun_prop
    refine ⟨(measurable_fst.smul (Measurable.ite (hcp.measurable (measurableSet_singleton 0).compl)
      ((hns_m.comp hcp.measurable).inv.smul (hh.comp hcp.measurable)) measurable_const)).aestronglyMeasurable, ?_⟩
    have hfin_q : ∫⁻ q : ℝ × ℝ,
        ‖if Complex.mk q.1 q.2 ≠ 0 then
          ((Complex.normSq (Complex.mk q.1 q.2))⁻¹ : ℝ) • h (Complex.mk q.1 q.2) else 0‖ₑ < ∞ := by
      have htr := Complex.volume_preserving_equiv_real_prod.lintegral_comp_emb
        Complex.measurableEquivRealProd.measurableEmbedding
        (fun q : ℝ × ℝ => ‖if Complex.mk q.1 q.2 ≠ 0 then
          ((Complex.normSq (Complex.mk q.1 q.2))⁻¹ : ℝ) • h (Complex.mk q.1 q.2) else 0‖ₑ)
      have heq : (∫⁻ q : ℝ × ℝ,
            ‖if Complex.mk q.1 q.2 ≠ 0 then
              ((Complex.normSq (Complex.mk q.1 q.2))⁻¹ : ℝ) • h (Complex.mk q.1 q.2) else 0‖ₑ) =
          ∫⁻ z : ℂ, ‖if z ≠ 0 then ((Complex.normSq z)⁻¹ : ℝ) • h z else 0‖ₑ := by
        rw [← htr]; refine lintegral_congr fun z => by simp [Complex.measurableEquivRealProd]
      rw [heq]; exact hint.2
    rw [← lintegral_comp_polarCoord_symm] at hfin_q
    refine (setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_).trans_lt hfin_q
    simp only [smul_eq_mul, enorm_smul, Real.enorm_eq_ofReal hp.1.le]
  have hns_meas : Measurable (fun z : ℂ => Complex.normSq z) := by
    have : (fun z : ℂ => Complex.normSq z) = fun z : ℂ => ‖z‖ ^ 2 := funext Complex.normSq_eq_norm_sq
    rw [this]; exact measurable_norm.pow_const 2
  have hmeas' : AEStronglyMeasurable
      (fun w : ℂ => if w ≠ 0 then ((Complex.normSq w)⁻¹ : ℝ) • h w⁻¹ else 0) volume :=
    (Measurable.ite (measurableSet_singleton 0).compl
      (hns_meas.inv.smul (hh.comp measurable_inv)) measurable_const).aestronglyMeasurable
  have hint' : Integrable (fun w : ℂ => if w ≠ 0 then ((Complex.normSq w)⁻¹ : ℝ) • h w⁻¹ else 0) volume := by
    refine ⟨hmeas', ?_⟩
    have hl := lintegral_inv_haarC hh.enorm
    have heq_en : ∀ (φ : ℂ → ℂ),
        (∫⁻ z : ℂ, ‖if z ≠ 0 then ((Complex.normSq z)⁻¹ : ℝ) • φ z else 0‖ₑ) =
          ∫⁻ z : ℂ, if z ≠ 0 then ENNReal.ofReal (Complex.normSq z)⁻¹ * ‖φ z‖ₑ else 0 := by
      intro φ; refine lintegral_congr fun z => ?_
      by_cases hz : z = 0
      · simp [hz]
      · simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte, enorm_smul,
          Real.enorm_eq_ofReal (inv_nonneg.mpr (Complex.normSq_pos.mpr hz).le)]
    change (∫⁻ w : ℂ, ‖if w ≠ 0 then ((Complex.normSq w)⁻¹ : ℝ) • h w⁻¹ else 0‖ₑ) < ∞
    rw [heq_en (fun w => h w⁻¹), ← hl, ← heq_en h]
    exact hint.2
  have hL : ∫ z : ℂ, (if z ≠ 0 then ((Complex.normSq z)⁻¹ : ℝ) • h z else 0) =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ∫ r in Set.Ioi (0 : ℝ), r⁻¹ • h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [hto_polar, polarCoord_target,
      show (volume : Measure (ℝ × ℝ)).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) =
        ((volume : Measure ℝ).restrict (Set.Ioi 0)).prod ((volume : Measure ℝ).restrict (Set.Ioo (-Real.pi) Real.pi)) from
      (Measure.prod_restrict _ _).symm,
      MeasureTheory.integral_prod_symm _ (by
        rw [← (Measure.prod_restrict _ _).symm, ← polarCoord_target]; exact hpol_int)]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hz_eq := hpol_eq (r, θ)
    have hz_ne : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)
    have hns : Complex.normSq ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = r ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hz_eq, ite_eq_left hz_ne, hns, smul_smul]; congr 1; field_simp [hr.ne']
  have hpol_int' : IntegrableOn (fun p : ℝ × ℝ =>
      p.1 • (if Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2 ≠ 0 then
        ((Complex.normSq (Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2))⁻¹ : ℝ) •
          h (Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2)⁻¹ else 0)) polarCoord.target volume := by
    have hcp : Continuous (fun p : ℝ × ℝ => Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2) := by
      have : (fun p : ℝ × ℝ => Complex.mk (polarCoord.symm p).1 (polarCoord.symm p).2) =
          fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := funext hpol_eq
      rw [this]; fun_prop
    refine ⟨(measurable_fst.smul (Measurable.ite (hcp.measurable (measurableSet_singleton 0).compl)
      ((hns_meas.comp hcp.measurable).inv.smul (hh.comp (measurable_inv.comp hcp.measurable)))
      measurable_const)).aestronglyMeasurable, ?_⟩
    have hfin_q : ∫⁻ q : ℝ × ℝ,
        ‖if Complex.mk q.1 q.2 ≠ 0 then
          ((Complex.normSq (Complex.mk q.1 q.2))⁻¹ : ℝ) • h (Complex.mk q.1 q.2)⁻¹ else 0‖ₑ < ∞ := by
      have htr := Complex.volume_preserving_equiv_real_prod.lintegral_comp_emb
        Complex.measurableEquivRealProd.measurableEmbedding
        (fun q : ℝ × ℝ => ‖if Complex.mk q.1 q.2 ≠ 0 then
          ((Complex.normSq (Complex.mk q.1 q.2))⁻¹ : ℝ) • h (Complex.mk q.1 q.2)⁻¹ else 0‖ₑ)
      have heq : (∫⁻ q : ℝ × ℝ,
            ‖if Complex.mk q.1 q.2 ≠ 0 then
              ((Complex.normSq (Complex.mk q.1 q.2))⁻¹ : ℝ) • h (Complex.mk q.1 q.2)⁻¹ else 0‖ₑ) =
          ∫⁻ z : ℂ, ‖if z ≠ 0 then ((Complex.normSq z)⁻¹ : ℝ) • h z⁻¹ else 0‖ₑ := by
        rw [← htr]; refine lintegral_congr fun z => by simp [Complex.measurableEquivRealProd]
      rw [heq]; exact hint'.2
    rw [← lintegral_comp_polarCoord_symm] at hfin_q
    refine (setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_).trans_lt hfin_q
    simp only [smul_eq_mul, enorm_smul, Real.enorm_eq_ofReal hp.1.le]
  have hR : ∫ w : ℂ, (if w ≠ 0 then ((Complex.normSq w)⁻¹ : ℝ) • h w⁻¹ else 0) =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ∫ r in Set.Ioi (0 : ℝ), r⁻¹ • h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
    rw [hto_polar, polarCoord_target,
      show (volume : Measure (ℝ × ℝ)).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) =
        ((volume : Measure ℝ).restrict (Set.Ioi 0)).prod ((volume : Measure ℝ).restrict (Set.Ioo (-Real.pi) Real.pi)) from
      (Measure.prod_restrict _ _).symm,
      MeasureTheory.integral_prod_symm _ (by
        rw [← (Measure.prod_restrict _ _).symm, ← polarCoord_target]; exact hpol_int')]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hz_eq := hpol_eq (r, θ)
    have hz_ne : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)
    have hns : Complex.normSq ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = r ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hz_eq, ite_eq_left hz_ne, hns, smul_smul]; congr 1; field_simp [hr.ne']
  rw [hL, hR]
  have hneg : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      ∫ r in Set.Ioi (0 : ℝ), r⁻¹ • h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      ∫ r in Set.Ioi (0 : ℝ), r⁻¹ • h ((r : ℂ) * Complex.exp (((-θ) : ℂ) * Complex.I)) := by
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume := Measure.measurePreserving_neg volume
    have hcomp := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun θ : ℝ => ∫ r in Set.Ioi (0 : ℝ), r⁻¹ • h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (Set.Ioo (-Real.pi) Real.pi)
    have hpre : Neg.neg ⁻¹' Set.Ioo (-Real.pi) Real.pi = Set.Ioo (-Real.pi) Real.pi := by
      ext θ; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hpre] at hcomp; simpa using hcomp.symm
  rw [hneg]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun r : ℝ => r⁻¹) (-(r ^ 2)⁻¹) (Set.Ioi 0) r :=
    fun r hr => (hasDerivAt_inv hr.ne').hasDerivWithinAt
  have hinj : Set.InjOn (fun r : ℝ => r⁻¹) (Set.Ioi 0) := fun a _ b _ hab => inv_injective hab
  have himg : (fun r : ℝ => r⁻¹) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext r; constructor
    · rintro ⟨t, ht, rfl⟩; exact inv_pos.mpr ht
    · intro hr; exact ⟨r⁻¹, inv_pos.mpr hr, inv_inv r⟩
  conv_lhs => rw [← himg]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hinv_z : ((r⁻¹ : ℝ) : ℂ) * Complex.exp (((-θ) : ℂ) * Complex.I) =
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
    rw [mul_inv, Complex.ofReal_inv, ← Complex.exp_neg]; congr 2; ring
  rw [hinv_z, abs_neg, abs_inv, inv_inv, abs_pow, abs_of_pos hr, smul_smul]; congr 1; field_simp [hr.ne']

private lemma zetaIntegralC_mul_eq_one_aux (f : 𝓢(ℂ, ℂ)) {g : ℂ → ℂ}
    (hg_cont : Continuous g) (hg_int_L1 : Integrable g volume)
    (hghat_cont : Continuous (fourierC 1 g))
    (s τ : ℂ) (n : ℤ)
    (hg_int : Integrable (fun z : ℂ => if hz : z ≠ 0 then
      g z * (complexChar n τ (Units.mk0 z hz) : ℂ) * ((Complex.normSq z : ℝ) : ℂ) ^ (s - 1) else 0) volume)
    (hghat_int : Integrable (fun z : ℂ => if hz : z ≠ 0 then
      fourierC 1 g z * (complexChar (-n) (-τ) (Units.mk0 z hz) : ℂ) *
        ((Complex.normSq z : ℝ) : ℂ) ^ ((1 - s) - 1) else 0) volume)
    (h1 : 0 < (s + τ).re) (h2 : (s + τ).re < 1) :
    zetaIntegralC s f (complexChar n τ) *
      zetaIntegralC (1 - s) (fourierC 1 g) (complexChar n τ)⁻¹ =
    zetaIntegralC (1 - s) (fourierC 1 f) (complexChar n τ)⁻¹ *
      zetaIntegralC s g (complexChar n τ) := by
  have hchar_inv : ∀ z : ℂˣ, ((complexChar n τ)⁻¹ z : ℂ) = (complexChar (-n) (-τ) z : ℂ) := fun z => by
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, complexChar_coe_eq_cpow, complexChar_coe_eq_cpow,
      mul_inv, ← Complex.cpow_neg, ← zpow_neg]
  have hf_int := integrable_zetaIntegralC f s τ n h1
  have hfhat_int : Integrable (fun z : ℂ => if hz : z ≠ 0 then
      fourierC 1 f z * (complexChar (-n) (-τ) (Units.mk0 z hz) : ℂ) *
        ((Complex.normSq z : ℝ) : ℂ) ^ ((1 - s) - 1) else 0) volume :=
    (integrable_zetaIntegralC (fourierCSchwartz f) (1 - s) (-τ) (-n)
      (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.neg_re] at h2 ⊢; linarith)).congr
      (Filter.Eventually.of_forall fun z => by by_cases hz : z = 0 <;> simp [hz, fourierCSchwartz_apply])
  have hneC : ∀ᵐ z : ℂ ∂volume, z ≠ 0 :=
    MeasureTheory.compl_mem_ae_iff.mpr (by simp : (volume : Measure ℂ) {0} = 0)
  have hne0_prod : ∀ᵐ p : ℂ × ℂ ∂volume, p.1 ≠ 0 := by
    rw [show (volume : Measure (ℂ × ℂ)) = volume.prod volume from rfl]
    exact Measure.quasiMeasurePreserving_fst.ae hneC
  have hdet_mul : ∀ c : ℂ,
      let L : ℂ →L[ℝ] ℂ :=
        { toFun := fun u => c * u, map_add' := mul_add _,
          map_smul' := fun r u => by simp [Complex.real_smul, mul_left_comm],
          cont := continuous_const.mul continuous_id }
      L.det = Complex.normSq c := by
    intro c L
    let b := Complex.basisOneI
    change LinearMap.det L.toLinearMap = Complex.normSq c
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have h0 : b 0 = 1 := by simp [b]
    have h1 : b 1 = Complex.I := by simp [b]
    simp only [LinearMap.toMatrix_apply, h0, h1]
    change (b.repr (c * 1) 0) * (b.repr (c * Complex.I) 1) -
      (b.repr (c * Complex.I) 0) * (b.repr (c * 1) 1) = Complex.normSq c
    simp [b, Complex.normSq]
  have hjacobC : ∀ (c : ℂ) (hc : c ≠ 0) (φ : ℂ → ℂ),
      ∫ u : ℂ, φ (c * u) = ((Complex.normSq c)⁻¹ : ℝ) • ∫ v : ℂ, φ v := by
    intro c hc φ
    let L : ℂ →L[ℝ] ℂ :=
      { toFun := fun u => c * u, map_add' := mul_add _,
        map_smul' := fun r u => by simp [Complex.real_smul, mul_left_comm],
        cont := continuous_const.mul continuous_id }
    have hdet : L.det = Complex.normSq c := hdet_mul c
    have hcomp := integral_image_eq_integral_abs_det_fderiv_smul (μ := (volume : Measure ℂ))
      MeasurableSet.univ (fun u _ => L.hasFDerivAt.hasFDerivWithinAt)
      (fun u₁ _ u₂ _ hu => mul_left_cancel₀ hc hu) φ
    have himg : L '' Set.univ = Set.univ := by
      ext v; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      exact ⟨c⁻¹ * v, mul_inv_cancel_left₀ hc v⟩
    rw [himg, setIntegral_univ, setIntegral_univ] at hcomp
    simp only [hdet, abs_of_pos (Complex.normSq_pos.mpr hc), integral_smul] at hcomp
    rw [hcomp, smul_smul, inv_mul_cancel₀ (Complex.normSq_pos.mpr hc).ne', one_smul]; rfl
  have hlint_scaleC : ∀ (c : ℂ) (hc : c ≠ 0) (φ : ℂ → ENNReal),
      ∫⁻ u : ℂ, φ (c * u) = ENNReal.ofReal (Complex.normSq c)⁻¹ * ∫⁻ v : ℂ, φ v := by
    intro c hc φ
    let L : ℂ →L[ℝ] ℂ :=
      { toFun := fun u => c * u, map_add' := mul_add _,
        map_smul' := fun r u => by simp [Complex.real_smul, mul_left_comm],
        cont := continuous_const.mul continuous_id }
    have hdet : L.det = Complex.normSq c := hdet_mul c
    have hcomp := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := (volume : Measure ℂ)) MeasurableSet.univ
      (f' := fun _ => L)
      (fun u _ => L.hasFDerivAt.hasFDerivWithinAt)
      (fun u₁ _ u₂ _ hu => mul_left_cancel₀ hc hu) φ
    have himg : (L : ℂ → ℂ) '' Set.univ = Set.univ := by
      ext v; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      exact ⟨c⁻¹ * v, mul_inv_cancel_left₀ hc v⟩
    rw [himg, Measure.restrict_univ, hdet, abs_of_pos (Complex.normSq_pos.mpr hc)] at hcomp
    calc ∫⁻ u : ℂ, φ (c * u)
        = ENNReal.ofReal (Complex.normSq c)⁻¹ * (ENNReal.ofReal (Complex.normSq c) * ∫⁻ u : ℂ, φ (c * u)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Complex.normSq_pos.mpr hc).le),
            inv_mul_cancel₀ (Complex.normSq_pos.mpr hc).ne', ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal (Complex.normSq c)⁻¹ * ∫⁻ u : ℂ, ENNReal.ofReal (Complex.normSq c) * φ (c * u) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (Complex.normSq c)⁻¹ * ∫⁻ v : ℂ, φ v := by congr 1; exact hcomp.symm
  have hnorm_charC : ∀ (m : ℤ) (α : ℂ) {z : ℂ} (hz : z ≠ 0),
      ‖(complexChar m α (Units.mk0 z hz) : ℂ)‖ = Complex.normSq z ^ α.re := by
    intro m α z hz
    have hnr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
    rw [complexChar_coe_eq_cpow]
    dsimp only [Units.val_mk0]
    rw [norm_mul, norm_zpow, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hns,
      Complex.norm_real, Real.norm_of_nonneg hnr.le, div_self hnr.ne', one_zpow, one_mul]
  let K_L : ℂ → ℂ → ℂ := fun u z =>
    if hu : u ≠ 0 then f (u * z) * fourierC 1 g z *
      (complexChar n τ (Units.mk0 u hu) : ℂ) * ((Complex.normSq u : ℝ) : ℂ) ^ (s - 1) else 0
  let K_R : ℂ → ℂ → ℂ := fun u w =>
    if hu : u ≠ 0 then ((Complex.normSq u)⁻¹ : ℂ) * (fourierC 1 f (u⁻¹ * w) * g w) *
      (complexChar n τ (Units.mk0 u hu) : ℂ) * ((Complex.normSq u : ℝ) : ℂ) ^ (s - 1) else 0
  have hKL_eq_prod : ∀ z (hz : z ≠ (0 : ℂ)),
      2 * ∫ u : ℂ, K_L u z =
        zetaIntegralC s f (complexChar n τ) *
          (fourierC 1 g z * (complexChar (-n) (-τ) (Units.mk0 z hz) : ℂ) *
            ((Complex.normSq z : ℝ) : ℂ) ^ ((1 - s) - 1)) := by
    intro z hz
    have hzp : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
    have hrew : (fun u : ℂ => K_L u z) = fun u : ℂ =>
        ((Complex.normSq z : ℝ) : ℂ) * (fourierC 1 g z * (complexChar (-n) (-τ) (Units.mk0 z hz) : ℂ) *
          ((Complex.normSq z : ℝ) : ℂ) ^ (-s)) *
        (if huz : z * u ≠ 0 then f (z * u) * (complexChar n τ (Units.mk0 (z * u) huz) : ℂ) *
          ((Complex.normSq (z * u) : ℝ) : ℂ) ^ (s - 1) else 0) := by
      ext u; by_cases hu : u = 0
      · subst hu; simp [K_L]
      · have huz : z * u ≠ 0 := mul_ne_zero hz hu
        dsimp only [K_L]; rw [dite_eq_left hu, dite_eq_left huz]
        have hmul_c : (complexChar n τ (Units.mk0 (z * u) huz) : ℂ) =
            (complexChar n τ (Units.mk0 z hz) : ℂ) * (complexChar n τ (Units.mk0 u hu) : ℂ) := by
          rw [show Units.mk0 (z * u) huz = Units.mk0 z hz * Units.mk0 u hu by ext; rfl, map_mul, Units.val_mul]
        have hcan_c : (complexChar (-n) (-τ) (Units.mk0 z hz) : ℂ) * (complexChar n τ (Units.mk0 z hz) : ℂ) = 1 := by
          rw [← hchar_inv, ← Units.val_mul, MonoidHom.inv_apply, inv_mul_cancel, Units.val_one]
        have hns_mul : Complex.normSq (z * u) = Complex.normSq z * Complex.normSq u := by simp [Complex.normSq, map_mul]
        rw [hmul_c, hns_mul,
          show ((Complex.normSq z * Complex.normSq u : ℝ) : ℂ) = ((Complex.normSq z : ℝ) : ℂ) * ((Complex.normSq u : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_cpow_ofReal_nonneg hzp.le (Complex.normSq_pos.mpr hu).le]
        have hcan_p : ((Complex.normSq z : ℝ) : ℂ) * ((Complex.normSq z : ℝ) : ℂ) ^ (-s) * ((Complex.normSq z : ℝ) : ℂ) ^ (s - 1) = 1 := by
          conv_lhs => arg 1; arg 1; rw [← Complex.cpow_one ((Complex.normSq z : ℝ) : ℂ)]
          rw [← Complex.cpow_add _ _ (by exact_mod_cast hzp.ne'),
            ← Complex.cpow_add _ _ (by exact_mod_cast hzp.ne'),
            show (1 : ℂ) + -s + (s - 1) = 0 by ring, Complex.cpow_zero]
        rw [mul_comm u z]
        calc f (z * u) * fourierC 1 g z * (complexChar n τ (Units.mk0 u hu) : ℂ) *
                ((Complex.normSq u : ℝ) : ℂ) ^ (s - 1)
            = ((complexChar (-n) (-τ) (Units.mk0 z hz) : ℂ) * (complexChar n τ (Units.mk0 z hz) : ℂ)) *
                (((Complex.normSq z : ℝ) : ℂ) * ((Complex.normSq z : ℝ) : ℂ) ^ (-s) * ((Complex.normSq z : ℝ) : ℂ) ^ (s - 1)) *
                (f (z * u) * fourierC 1 g z * (complexChar n τ (Units.mk0 u hu) : ℂ) *
                  ((Complex.normSq u : ℝ) : ℂ) ^ (s - 1)) := by rw [hcan_c, hcan_p, one_mul, one_mul]
          _ = _ := by ring
    rw [hrew, integral_const_mul,
      hjacobC z hz (fun v : ℂ => if hv : v ≠ 0 then
        f v * (complexChar n τ (Units.mk0 v hv) : ℂ) * ((Complex.normSq v : ℝ) : ℂ) ^ (s - 1) else 0),
      Complex.real_smul, show (1 - s) - 1 = -s by ring]
    have hz_ne : ((Complex.normSq z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hzp.ne'
    change 2 * (((Complex.normSq z : ℝ) : ℂ) * (fourierC 1 g z * (complexChar (-n) (-τ) (Units.mk0 z hz) : ℂ) *
        ((Complex.normSq z : ℝ) : ℂ) ^ (-s)) * ((((Complex.normSq z : ℝ)⁻¹ : ℝ) : ℂ) * _)) =
      (2 * _) * (fourierC 1 g z * (complexChar (-n) (-τ) (Units.mk0 z hz) : ℂ) * ((Complex.normSq z : ℝ) : ℂ) ^ (-s))
    push_cast; field_simp [hz_ne]
  have hmid : (∫ u : ℂ, ∫ z : ℂ, K_L u z) = ∫ u : ℂ, ∫ w : ℂ, K_R u w := by
    refine integral_congr_ae (hneC.mono fun u hu => ?_)
    have hp := parsevalC_one_aux f hg_cont hg_int_L1 hu
    have hp' : ∫ z : ℂ, f (u * z) * fourierC 1 g z =
        ((Complex.normSq u)⁻¹ : ℝ) • ∫ w : ℂ, fourierC 1 f (u⁻¹ * w) * g w := by
      have h := congrArg ((2 : ℂ)⁻¹ * ·) hp
      simp only [Complex.real_smul] at h ⊢; linear_combination h
    have h := congrArg (fun c : ℂ => c * ((complexChar n τ (Units.mk0 u hu) : ℂ) *
      ((Complex.normSq u : ℝ) : ℂ) ^ (s - 1))) hp'
    simp only [Complex.real_smul, ← integral_mul_const, ← integral_const_mul] at h
    refine (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)).trans
      (h.trans (integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)))
    · dsimp only [K_L]; rw [dite_eq_left hu]; ring
    · dsimp only [K_R]; rw [dite_eq_left hu]; push_cast; ring
  have hns_cont : Continuous (fun z : ℂ => (Complex.normSq z : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).congr
      (fun z => by simp [Complex.normSq_eq_norm_sq])
  have hns_m : Measurable (fun u : ℂ => Complex.normSq u) := by
    have : (fun u : ℂ => Complex.normSq u) = fun u : ℂ => ‖u‖ ^ 2 := funext Complex.normSq_eq_norm_sq
    rw [this]; exact measurable_norm.pow_const 2
  have hKL_meas : AEStronglyMeasurable (Function.uncurry K_L) volume := by
    have hcont : ContinuousOn (fun p : ℂ × ℂ =>
        f (p.1 * p.2) * fourierC 1 g p.2 *
        ((p.1 / ((‖p.1‖ : ℝ) : ℂ)) ^ n * ((Complex.normSq p.1 : ℝ) : ℂ) ^ τ) *
        ((Complex.normSq p.1 : ℝ) : ℂ) ^ (s - 1))
        (({0}ᶜ : Set ℂ) ×ˢ Set.univ) := by
      refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul
        (f.continuous.comp (continuous_fst.mul continuous_snd)).continuousOn
        (hghat_cont.comp continuous_snd).continuousOn) ?_) ?_
      · refine ContinuousOn.mul ?_ ?_
        · intro p hp
          have hnr : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.mpr hp.1
          have hnr_c : ((‖p.1‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnr
          exact ((continuous_fst.continuousAt.div
            (Complex.continuous_ofReal.continuousAt.comp (continuous_norm.comp continuous_fst).continuousAt)
            hnr_c).zpow₀ n (Or.inl (div_ne_zero hp.1 hnr_c))).continuousWithinAt
        · intro p hp
          exact ((hns_cont.comp continuous_fst).continuousAt.cpow continuousAt_const
            (Or.inl (by exact_mod_cast Complex.normSq_pos.mpr hp.1))).continuousWithinAt
      · intro p hp
        exact ((hns_cont.comp continuous_fst).continuousAt.cpow continuousAt_const
          (Or.inl (by exact_mod_cast Complex.normSq_pos.mpr hp.1))).continuousWithinAt
    have hS_meas : MeasurableSet (({0}ᶜ : Set ℂ) ×ˢ (Set.univ : Set ℂ)) :=
      (measurableSet_singleton (0 : ℂ)).compl.prod MeasurableSet.univ
    have hae : (volume : Measure (ℂ × ℂ)).restrict (({0}ᶜ : Set ℂ) ×ˢ (Set.univ : Set ℂ)) = volume :=
      Measure.restrict_eq_self_of_ae_mem (hne0_prod.mono fun _ hx => ⟨hx, trivial⟩)
    have hc : AEStronglyMeasurable (fun p : ℂ × ℂ =>
        f (p.1 * p.2) * fourierC 1 g p.2 *
        ((p.1 / ((‖p.1‖ : ℝ) : ℂ)) ^ n * ((Complex.normSq p.1 : ℝ) : ℂ) ^ τ) *
        ((Complex.normSq p.1 : ℝ) : ℂ) ^ (s - 1)) volume := by
      rw [← hae]; exact hcont.aestronglyMeasurable hS_meas
    exact hc.congr (hne0_prod.mono fun p hp => by
      symm; dsimp only [Function.uncurry, K_L]; rw [dite_eq_left hp, complexChar_coe_eq_cpow]; rfl)
  have hKL_int : Integrable (Function.uncurry K_L) volume := by
    refine ⟨hKL_meas, ?_⟩
    change (∫⁻ p : ℂ × ℂ, ‖Function.uncurry K_L p‖ₑ) < ∞
    rw [show (volume : Measure (ℂ × ℂ)) = volume.prod volume from rfl,
      lintegral_prod_symm _ hKL_meas.enorm]
    have hinner : ∀ z ≠ (0 : ℂ),
        ∫⁻ u : ℂ, ‖K_L u z‖ₑ =
          (∫⁻ v : ℂ, ‖if hv : v ≠ 0 then
            f v * (complexChar n τ (Units.mk0 v hv) : ℂ) * ((Complex.normSq v : ℝ) : ℂ) ^ (s - 1) else 0‖ₑ) *
          ‖if hz' : z ≠ 0 then
            fourierC 1 g z * (complexChar (-n) (-τ) (Units.mk0 z hz') : ℂ) *
              ((Complex.normSq z : ℝ) : ℂ) ^ ((1 - s) - 1) else 0‖ₑ := by
      intro z hz
      have hzp : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
      set c := ‖if hz' : z ≠ 0 then
        fourierC 1 g z * (complexChar (-n) (-τ) (Units.mk0 z hz') : ℂ) *
          ((Complex.normSq z : ℝ) : ℂ) ^ ((1 - s) - 1) else 0‖ₑ
      have hrew : (fun u : ℂ => ‖K_L u z‖ₑ) = fun u : ℂ =>
          (ENNReal.ofReal (Complex.normSq z) * c) *
          ‖if huz : z * u ≠ 0 then
            f (z * u) * (complexChar n τ (Units.mk0 (z * u) huz) : ℂ) *
              ((Complex.normSq (z * u) : ℝ) : ℂ) ^ (s - 1) else 0‖ₑ := by
        ext u; by_cases hu : u = 0
        · subst hu; simp [K_L]
        · have hup : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
          have huz : z * u ≠ 0 := mul_ne_zero hz hu
          have hns_mul : Complex.normSq (z * u) = Complex.normSq z * Complex.normSq u := by simp [Complex.normSq, map_mul]
          dsimp only [K_L]; rw [dite_eq_left hu, dite_eq_left huz]
          simp only [c, dite_eq_left hz, ← ofReal_norm, norm_mul, hnorm_charC _ _ hu,
            hnorm_charC _ _ hz, hnorm_charC _ _ huz, Complex.norm_cpow_eq_rpow_re_of_pos hup,
            Complex.norm_cpow_eq_rpow_re_of_pos hzp,
            Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hzp hup),
            hns_mul, Real.mul_rpow hzp.le hup.le, mul_comm u z,
            ← ENNReal.ofReal_mul hzp.le,
            ← ENNReal.ofReal_mul (mul_nonneg hzp.le (mul_nonneg (mul_nonneg (norm_nonneg _)
              (Real.rpow_nonneg hzp.le _)) (Real.rpow_nonneg hzp.le _)))]
          congr 1
          have hzc : Complex.normSq z * Complex.normSq z ^ (-τ).re * Complex.normSq z ^ ((1 - s) - 1).re *
              Complex.normSq z ^ τ.re * Complex.normSq z ^ (s - 1).re = 1 := by
            conv_lhs => arg 1; arg 1; arg 1; arg 1; rw [← Real.rpow_one (Complex.normSq z)]
            rw [← Real.rpow_add hzp, ← Real.rpow_add hzp, ← Real.rpow_add hzp, ← Real.rpow_add hzp,
              show (1 : ℝ) + (-τ).re + ((1 - s) - 1).re + τ.re + (s - 1).re = 0 by simp; ring,
              Real.rpow_zero]
          calc ‖f (z * u)‖ * ‖fourierC 1 g z‖ * Complex.normSq u ^ τ.re * Complex.normSq u ^ (s - 1).re
              = (Complex.normSq z * Complex.normSq z ^ (-τ).re * Complex.normSq z ^ ((1 - s) - 1).re *
                  Complex.normSq z ^ τ.re * Complex.normSq z ^ (s - 1).re) *
                  (‖f (z * u)‖ * ‖fourierC 1 g z‖ * Complex.normSq u ^ τ.re * Complex.normSq u ^ (s - 1).re) := by
                rw [hzc, one_mul]
            _ = _ := by ring
      rw [hrew, lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp [c])),
        hlint_scaleC z hz (fun v : ℂ => ‖if hv : v ≠ 0 then
          f v * (complexChar n τ (Units.mk0 v hv) : ℂ) * ((Complex.normSq v : ℝ) : ℂ) ^ (s - 1) else 0‖ₑ)]
      rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul hzp.le, mul_inv_cancel₀ hzp.ne',
        ENNReal.ofReal_one, one_mul, mul_comm]
    simp only [Function.uncurry]
    rw [lintegral_congr_ae (hneC.mono fun z hz => hinner z hz),
      lintegral_const_mul' _ _ hf_int.2.ne]
    exact ENNReal.mul_lt_top hf_int.2 hghat_int.2
  have hKR_meas : AEStronglyMeasurable (Function.uncurry K_R) volume := by
    have hcont : ContinuousOn (fun p : ℂ × ℂ =>
        ((Complex.normSq p.1)⁻¹ : ℂ) * (fourierC 1 f (p.1⁻¹ * p.2) * g p.2) *
        ((p.1 / ((‖p.1‖ : ℝ) : ℂ)) ^ n * ((Complex.normSq p.1 : ℝ) : ℂ) ^ τ) *
        ((Complex.normSq p.1 : ℝ) : ℂ) ^ (s - 1))
        (({0}ᶜ : Set ℂ) ×ˢ Set.univ) := by
      refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_) ?_
      · intro p hp
        have hns_ne : ((Complex.normSq p.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.mpr hp.1).ne'
        exact ((hns_cont.comp continuous_fst).continuousAt.inv₀ hns_ne).continuousWithinAt
      · refine ContinuousOn.mul ?_ (hg_cont.comp continuous_snd).continuousOn
        intro p hp
        simp_rw [← fourierCSchwartz_apply]
        have hcomp : ContinuousAt (fun q : ℂ × ℂ => q.1⁻¹ * q.2) p :=
          (continuous_fst.continuousAt.inv₀ hp.1).mul continuous_snd.continuousAt
        exact ((fourierCSchwartz f).continuous.continuousAt.comp hcomp).continuousWithinAt
      · refine ContinuousOn.mul ?_ ?_
        · intro p hp
          have hnr : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.mpr hp.1
          have hnr_c : ((‖p.1‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnr
          exact ((continuous_fst.continuousAt.div
            (Complex.continuous_ofReal.continuousAt.comp (continuous_norm.comp continuous_fst).continuousAt)
            hnr_c).zpow₀ n (Or.inl (div_ne_zero hp.1 hnr_c))).continuousWithinAt
        · intro p hp
          exact ((hns_cont.comp continuous_fst).continuousAt.cpow continuousAt_const
            (Or.inl (by exact_mod_cast Complex.normSq_pos.mpr hp.1))).continuousWithinAt
      · intro p hp
        exact ((hns_cont.comp continuous_fst).continuousAt.cpow continuousAt_const
          (Or.inl (by exact_mod_cast Complex.normSq_pos.mpr hp.1))).continuousWithinAt
    have hS_meas : MeasurableSet (({0}ᶜ : Set ℂ) ×ˢ (Set.univ : Set ℂ)) :=
      (measurableSet_singleton (0 : ℂ)).compl.prod MeasurableSet.univ
    have hae : (volume : Measure (ℂ × ℂ)).restrict (({0}ᶜ : Set ℂ) ×ˢ (Set.univ : Set ℂ)) = volume :=
      Measure.restrict_eq_self_of_ae_mem (hne0_prod.mono fun _ hx => ⟨hx, trivial⟩)
    have hc : AEStronglyMeasurable (fun p : ℂ × ℂ =>
        ((Complex.normSq p.1)⁻¹ : ℂ) * (fourierC 1 f (p.1⁻¹ * p.2) * g p.2) *
        ((p.1 / ((‖p.1‖ : ℝ) : ℂ)) ^ n * ((Complex.normSq p.1 : ℝ) : ℂ) ^ τ) *
        ((Complex.normSq p.1 : ℝ) : ℂ) ^ (s - 1)) volume := by
      rw [← hae]; exact hcont.aestronglyMeasurable hS_meas
    exact hc.congr (hne0_prod.mono fun p hp => by
      symm; dsimp only [Function.uncurry, K_R]; rw [dite_eq_left hp, complexChar_coe_eq_cpow]; rfl)
  have hKR_enorm_inner : ∀ w ≠ (0 : ℂ),
      ∫⁻ u : ℂ, ‖K_R u w‖ₑ =
        (∫⁻ v : ℂ, ‖if hv : v ≠ 0 then
          fourierC 1 f v * (complexChar (-n) (-τ) (Units.mk0 v hv) : ℂ) *
            ((Complex.normSq v : ℝ) : ℂ) ^ ((1 - s) - 1) else 0‖ₑ) *
        ‖if hw' : w ≠ 0 then
          g w * (complexChar n τ (Units.mk0 w hw') : ℂ) * ((Complex.normSq w : ℝ) : ℂ) ^ (s - 1) else 0‖ₑ := by
    intro w hw
    have hwp : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
    have hmh : Measurable (fun u : ℂ =>
        ENNReal.ofReal (‖fourierC 1 f (u⁻¹ * w)‖ * ‖g w‖ * Complex.normSq u ^ (τ.re + (s - 1).re))) := by
      have hf1 : Measurable (fun u : ℂ => ‖fourierC 1 f (u⁻¹ * w)‖) := by
        have heq : (fun u : ℂ => ‖fourierC 1 f (u⁻¹ * w)‖) = fun u : ℂ => ‖fourierCSchwartz f (u⁻¹ * w)‖ :=
          funext fun u => by rw [fourierCSchwartz_apply]
        rw [heq]; exact (fourierCSchwartz f).continuous.norm.measurable.comp (measurable_inv.mul measurable_const)
      exact ENNReal.measurable_ofReal.comp ((hf1.mul measurable_const).mul (hns_m.pow_const _))
    have h1 : ∫⁻ u : ℂ, ‖K_R u w‖ₑ =
        ∫⁻ t : ℂ, (if t ≠ 0 then ENNReal.ofReal (Complex.normSq t)⁻¹ *
          ENNReal.ofReal (‖fourierC 1 f (t * w)‖ * ‖g w‖ * Complex.normSq t ^ (1 - s - τ).re) else 0) := by
      have h := lintegral_inv_haarC hmh
      refine (lintegral_congr fun u => ?_).trans (h.trans (lintegral_congr fun t => ?_))
      · by_cases hu : u = 0
        · subst hu; simp [K_R]
        · have hup : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
          dsimp only [K_R]; rw [dite_eq_left hu, ite_eq_left hu]
          simp only [← ofReal_norm, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hup.le, hnorm_charC _ _ hu,
            Complex.norm_cpow_eq_rpow_re_of_pos hup, ← ENNReal.ofReal_mul (inv_nonneg.mpr hup.le)]
          rw [Real.rpow_add hup]; congr 1; ring
      · by_cases ht : t = 0
        · simp [ht]
        · have htp : 0 < Complex.normSq t := Complex.normSq_pos.mpr ht
          have hns_i : Complex.normSq t⁻¹ = (Complex.normSq t)⁻¹ := by simp [Complex.normSq, map_inv₀]
          rw [ite_eq_left ht, ite_eq_left ht, inv_inv, hns_i,
            Real.inv_rpow htp.le, ← Real.rpow_neg htp.le]
          congr 2; congr 1; simp; ring
    rw [h1]
    set c := ‖if hw' : w ≠ 0 then
      g w * (complexChar n τ (Units.mk0 w hw') : ℂ) * ((Complex.normSq w : ℝ) : ℂ) ^ (s - 1) else 0‖ₑ
    have hrew : (fun t : ℂ => if t ≠ 0 then ENNReal.ofReal (Complex.normSq t)⁻¹ *
          ENNReal.ofReal (‖fourierC 1 f (t * w)‖ * ‖g w‖ * Complex.normSq t ^ (1 - s - τ).re) else 0) =
        fun t : ℂ => (ENNReal.ofReal (Complex.normSq w) * c) *
          ‖if hwt : w * t ≠ 0 then
            fourierC 1 f (w * t) * (complexChar (-n) (-τ) (Units.mk0 (w * t) hwt) : ℂ) *
              ((Complex.normSq (w * t) : ℝ) : ℂ) ^ ((1 - s) - 1) else 0‖ₑ := by
      ext t; by_cases ht : t = 0
      · subst ht; simp
      · have htp : 0 < Complex.normSq t := Complex.normSq_pos.mpr ht
        have hwt : w * t ≠ 0 := mul_ne_zero hw ht
        have hns_mul : Complex.normSq (w * t) = Complex.normSq w * Complex.normSq t := by simp [Complex.normSq, map_mul]
        rw [ite_eq_left ht, dite_eq_left hwt]
        simp only [c, dite_eq_left hw, ← ofReal_norm, norm_mul, hnorm_charC _ _ hw,
          hnorm_charC _ _ hwt, Complex.norm_cpow_eq_rpow_re_of_pos hwp,
          Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hwp htp),
          hns_mul, Real.mul_rpow hwp.le htp.le, mul_comm t w,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr htp.le),
          ← ENNReal.ofReal_mul hwp.le,
          ← ENNReal.ofReal_mul (mul_nonneg hwp.le (mul_nonneg (mul_nonneg (norm_nonneg _)
            (Real.rpow_nonneg hwp.le _)) (Real.rpow_nonneg hwp.le _)))]
        congr 1
        have hwc : Complex.normSq w * Complex.normSq w ^ τ.re * Complex.normSq w ^ (s - 1).re *
            Complex.normSq w ^ (-τ).re * Complex.normSq w ^ ((1 - s) - 1).re = 1 := by
          conv_lhs => arg 1; arg 1; arg 1; arg 1; rw [← Real.rpow_one (Complex.normSq w)]
          rw [← Real.rpow_add hwp, ← Real.rpow_add hwp, ← Real.rpow_add hwp, ← Real.rpow_add hwp,
            show (1 : ℝ) + τ.re + (s - 1).re + (-τ).re + ((1 - s) - 1).re = 0 by simp; ring,
            Real.rpow_zero]
        have htc : (Complex.normSq t)⁻¹ * Complex.normSq t ^ (1 - s - τ).re =
            Complex.normSq t ^ (-τ).re * Complex.normSq t ^ ((1 - s) - 1).re := by
          conv_lhs => arg 1; rw [← Real.rpow_neg_one (Complex.normSq t)]
          rw [← Real.rpow_add htp, ← Real.rpow_add htp]; congr 1; simp; ring
        calc (Complex.normSq t)⁻¹ * (‖fourierC 1 f (w * t)‖ * ‖g w‖ * Complex.normSq t ^ (1 - s - τ).re)
            = ((Complex.normSq t)⁻¹ * Complex.normSq t ^ (1 - s - τ).re) * (‖fourierC 1 f (w * t)‖ * ‖g w‖) := by ring
          _ = (Complex.normSq w * Complex.normSq w ^ τ.re * Complex.normSq w ^ (s - 1).re *
                Complex.normSq w ^ (-τ).re * Complex.normSq w ^ ((1 - s) - 1).re) *
                ((Complex.normSq t ^ (-τ).re * Complex.normSq t ^ ((1 - s) - 1).re) *
                  (‖fourierC 1 f (w * t)‖ * ‖g w‖)) := by rw [htc, hwc, one_mul]
          _ = _ := by ring
    rw [hrew, lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp [c])),
      hlint_scaleC w hw (fun v : ℂ => ‖if hv : v ≠ 0 then
        fourierC 1 f v * (complexChar (-n) (-τ) (Units.mk0 v hv) : ℂ) *
          ((Complex.normSq v : ℝ) : ℂ) ^ ((1 - s) - 1) else 0‖ₑ)]
    rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul hwp.le, mul_inv_cancel₀ hwp.ne',
      ENNReal.ofReal_one, one_mul, mul_comm]
  have hKR_int : Integrable (Function.uncurry K_R) volume := by
    refine ⟨hKR_meas, ?_⟩
    change (∫⁻ p : ℂ × ℂ, ‖Function.uncurry K_R p‖ₑ) < ∞
    rw [show (volume : Measure (ℂ × ℂ)) = volume.prod volume from rfl,
      lintegral_prod_symm _ hKR_meas.enorm]
    simp only [Function.uncurry]
    rw [lintegral_congr_ae (hneC.mono fun w hw => hKR_enorm_inner w hw),
      lintegral_const_mul' _ _ hfhat_int.2.ne]
    exact ENNReal.mul_lt_top hfhat_int.2 hg_int.2
  have hKR_eq_prod : ∀ w (hw : w ≠ (0 : ℂ)),
      2 * ∫ u : ℂ, K_R u w =
        zetaIntegralC (1 - s) (fourierC 1 f) (complexChar n τ)⁻¹ *
          (g w * (complexChar n τ (Units.mk0 w hw) : ℂ) * ((Complex.normSq w : ℝ) : ℂ) ^ (s - 1)) := by
    intro w hw
    have hwp : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
    let hfun : ℂ → ℂ := fun u =>
      fourierC 1 f (u⁻¹ * w) * g w *
      (if hu : u ≠ 0 then (complexChar n τ (Units.mk0 u hu) : ℂ) else 0) *
      ((Complex.normSq u : ℝ) : ℂ) ^ (s - 1)
    have hh_meas : Measurable hfun := by
      have hf1 : Measurable (fun u : ℂ => fourierC 1 f (u⁻¹ * w)) := by
        have heq : (fun u : ℂ => fourierC 1 f (u⁻¹ * w)) = fun u : ℂ => fourierCSchwartz f (u⁻¹ * w) :=
          funext fun u => (fourierCSchwartz_apply f (u⁻¹ * w)).symm
        rw [heq]; exact (fourierCSchwartz f).continuous.measurable.comp (measurable_inv.mul measurable_const)
      have hc : Measurable (fun u : ℂ =>
          if hu : u ≠ 0 then (complexChar n τ (Units.mk0 u hu) : ℂ) else 0) := by
        have heq : (fun u : ℂ => if hu : u ≠ 0 then (complexChar n τ (Units.mk0 u hu) : ℂ) else 0) =
            fun u : ℂ => if u ≠ 0 then
              (u / ((‖u‖ : ℝ) : ℂ)) ^ n * ((Complex.normSq u : ℝ) : ℂ) ^ τ else 0 :=
          funext fun u => by
            by_cases hu : u = 0
            · subst hu; simp
            · rw [dite_eq_left hu, ite_eq_left hu, complexChar_coe_eq_cpow]; rfl
        rw [heq]
        refine Measurable.ite (measurableSet_singleton 0).compl ?_ measurable_const
        have hns_cm : Measurable (fun u : ℂ => ((Complex.normSq u : ℝ) : ℂ)) :=
          Complex.measurable_ofReal.comp hns_m
        exact ((measurable_id.div (Complex.measurable_ofReal.comp measurable_norm)).pow_const n).mul
          (hns_cm.pow_const τ)
      exact ((hf1.mul measurable_const).mul hc).mul
        ((Complex.measurable_ofReal.comp hns_m).pow_const (s - 1))
    have hh_int : Integrable (fun u : ℂ => if u ≠ 0 then ((Complex.normSq u)⁻¹ : ℝ) • hfun u else 0) volume := by
      refine (show Integrable (fun u : ℂ => K_R u w) volume from ?_).congr
        (Filter.Eventually.of_forall fun u => by
          by_cases hu : u = 0
          · subst hu; simp [K_R]
          · dsimp only [K_R, hfun]; rw [dite_eq_left hu, ite_eq_left hu, dite_eq_left hu, Complex.real_smul]
            push_cast; ring)
      have hmeas_u : AEStronglyMeasurable (fun u : ℂ => K_R u w) volume := by
        refine (((Complex.measurable_ofReal.comp hns_m).inv.mul hh_meas).indicator
          (measurableSet_singleton (0 : ℂ)).compl).aestronglyMeasurable.congr
          (Filter.Eventually.of_forall fun u => ?_)
        by_cases hu : u = 0
        · subst hu; simp [K_R]
        · rw [Set.indicator_of_mem (Set.mem_compl_singleton_iff.mpr hu)]
          dsimp only [K_R, hfun, Pi.mul_apply, Pi.inv_apply, Function.comp_apply]
          rw [dite_eq_left hu, dite_eq_left hu]; ring
      refine ⟨hmeas_u, ?_⟩
      change (∫⁻ u : ℂ, ‖K_R u w‖ₑ) < ∞
      rw [hKR_enorm_inner w hw]
      exact ENNReal.mul_lt_top hfhat_int.2 enorm_lt_top
    have hstep1 : ∫ u : ℂ, K_R u w =
        ∫ t : ℂ, (if ht : t ≠ 0 then
          ((Complex.normSq t)⁻¹ : ℂ) * (fourierC 1 f (t * w) * g w *
            (complexChar (-n) (-τ) (Units.mk0 t ht) : ℂ) * ((Complex.normSq t : ℝ) : ℂ) ^ (1 - s)) else 0) := by
      have hinv := integral_inv_haarC hh_meas hh_int
      refine (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)).trans
        (hinv.trans (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)))
      · by_cases hu : u = 0
        · simp [K_R, hu]
        · dsimp only [K_R, hfun]; rw [dite_eq_left hu, ite_eq_left hu, dite_eq_left hu, Complex.real_smul]
          push_cast; ring
      · by_cases ht : t = 0
        · simp [ht]
        · have hti : t⁻¹ ≠ 0 := inv_ne_zero ht
          have htp : 0 < Complex.normSq t := Complex.normSq_pos.mpr ht
          have hns_i : Complex.normSq t⁻¹ = (Complex.normSq t)⁻¹ := by simp [Complex.normSq, map_inv₀]
          dsimp only [hfun]
          rw [ite_eq_left ht, dite_eq_left ht, dite_eq_left hti, inv_inv, hns_i, Complex.real_smul]
          have hc : (complexChar n τ (Units.mk0 t⁻¹ hti) : ℂ) = (complexChar (-n) (-τ) (Units.mk0 t ht) : ℂ) := by
            rw [← hchar_inv, MonoidHom.inv_apply,
              show Units.mk0 t⁻¹ hti = (Units.mk0 t ht)⁻¹ by ext; rfl, map_inv]
          have hp : (((Complex.normSq t)⁻¹ : ℝ) : ℂ) ^ (s - 1) = ((Complex.normSq t : ℝ) : ℂ) ^ (1 - s) := by
            rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast inv_ne_zero htp.ne'),
              Complex.cpow_def_of_ne_zero (by exact_mod_cast htp.ne'),
              ← Complex.ofReal_log (inv_nonneg.mpr htp.le), Real.log_inv,
              ← Complex.ofReal_log htp.le]
            congr 1; push_cast; ring
          rw [hc, hp]; push_cast; ring
    rw [hstep1]
    have hrew : (fun t : ℂ => if ht : t ≠ 0 then
          ((Complex.normSq t)⁻¹ : ℂ) * (fourierC 1 f (t * w) * g w *
            (complexChar (-n) (-τ) (Units.mk0 t ht) : ℂ) * ((Complex.normSq t : ℝ) : ℂ) ^ (1 - s)) else 0) =
        fun t : ℂ =>
          ((Complex.normSq w : ℝ) : ℂ) * (g w * (complexChar n τ (Units.mk0 w hw) : ℂ) * ((Complex.normSq w : ℝ) : ℂ) ^ (s - 1)) *
          (if hwt : w * t ≠ 0 then
            fourierC 1 f (w * t) * (complexChar (-n) (-τ) (Units.mk0 (w * t) hwt) : ℂ) *
              ((Complex.normSq (w * t) : ℝ) : ℂ) ^ ((1 - s) - 1) else 0) := by
      ext t; by_cases ht : t = 0
      · subst ht; simp
      · have htp : 0 < Complex.normSq t := Complex.normSq_pos.mpr ht
        have hwt : w * t ≠ 0 := mul_ne_zero hw ht
        rw [dite_eq_left ht, dite_eq_left hwt]
        have hmul_c : (complexChar (-n) (-τ) (Units.mk0 (w * t) hwt) : ℂ) =
            (complexChar (-n) (-τ) (Units.mk0 w hw) : ℂ) * (complexChar (-n) (-τ) (Units.mk0 t ht) : ℂ) := by
          rw [show Units.mk0 (w * t) hwt = Units.mk0 w hw * Units.mk0 t ht by ext; rfl, map_mul, Units.val_mul]
        have hcan_c : (complexChar n τ (Units.mk0 w hw) : ℂ) * (complexChar (-n) (-τ) (Units.mk0 w hw) : ℂ) = 1 := by
          rw [← hchar_inv, ← Units.val_mul, MonoidHom.inv_apply, mul_inv_cancel, Units.val_one]
        have hns_mul : Complex.normSq (w * t) = Complex.normSq w * Complex.normSq t := by simp [Complex.normSq, map_mul]
        rw [hmul_c, hns_mul,
          show ((Complex.normSq w * Complex.normSq t : ℝ) : ℂ) = ((Complex.normSq w : ℝ) : ℂ) * ((Complex.normSq t : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_cpow_ofReal_nonneg hwp.le htp.le]
        have hcan_pw : ((Complex.normSq w : ℝ) : ℂ) * ((Complex.normSq w : ℝ) : ℂ) ^ (s - 1) *
            ((Complex.normSq w : ℝ) : ℂ) ^ ((1 - s) - 1) = 1 := by
          conv_lhs => arg 1; arg 1; rw [← Complex.cpow_one ((Complex.normSq w : ℝ) : ℂ)]
          rw [← Complex.cpow_add _ _ (by exact_mod_cast hwp.ne'),
            ← Complex.cpow_add _ _ (by exact_mod_cast hwp.ne'),
            show (1 : ℂ) + (s - 1) + ((1 - s) - 1) = 0 by ring, Complex.cpow_zero]
        have hpt : ((Complex.normSq t : ℝ) : ℂ)⁻¹ * ((Complex.normSq t : ℝ) : ℂ) ^ (1 - s) =
            ((Complex.normSq t : ℝ) : ℂ) ^ ((1 - s) - 1) := by
          conv_lhs => arg 1; rw [← Complex.cpow_neg_one ((Complex.normSq t : ℝ) : ℂ)]
          rw [← Complex.cpow_add _ _ (by exact_mod_cast htp.ne')]; congr 1; ring
        rw [mul_comm t w]
        calc ((Complex.normSq t)⁻¹ : ℂ) * (fourierC 1 f (w * t) * g w *
                (complexChar (-n) (-τ) (Units.mk0 t ht) : ℂ) * ((Complex.normSq t : ℝ) : ℂ) ^ (1 - s))
            = (((Complex.normSq t : ℝ) : ℂ)⁻¹ * ((Complex.normSq t : ℝ) : ℂ) ^ (1 - s)) *
                (fourierC 1 f (w * t) * g w * (complexChar (-n) (-τ) (Units.mk0 t ht) : ℂ)) := by ring
          _ = ((complexChar n τ (Units.mk0 w hw) : ℂ) * (complexChar (-n) (-τ) (Units.mk0 w hw) : ℂ)) *
                (((Complex.normSq w : ℝ) : ℂ) * ((Complex.normSq w : ℝ) : ℂ) ^ (s - 1) *
                  ((Complex.normSq w : ℝ) : ℂ) ^ ((1 - s) - 1)) *
                (((Complex.normSq t : ℝ) : ℂ) ^ ((1 - s) - 1) *
                  (fourierC 1 f (w * t) * g w * (complexChar (-n) (-τ) (Units.mk0 t ht) : ℂ))) := by
              rw [hpt, hcan_c, hcan_pw, one_mul, one_mul]
          _ = _ := by ring
    rw [hrew, integral_const_mul,
      hjacobC w hw (fun v : ℂ => if hv : v ≠ 0 then
        fourierC 1 f v * (complexChar (-n) (-τ) (Units.mk0 v hv) : ℂ) *
          ((Complex.normSq v : ℝ) : ℂ) ^ ((1 - s) - 1) else 0),
      Complex.real_smul]
    have hZ_eq : (∫ v : ℂ, if hv : v ≠ 0 then
          fourierC 1 f v * (complexChar (-n) (-τ) (Units.mk0 v hv) : ℂ) *
            ((Complex.normSq v : ℝ) : ℂ) ^ ((1 - s) - 1) else 0) =
        ∫ v : ℂ, if hv : v ≠ 0 then
          fourierC 1 f v * ((complexChar n τ)⁻¹ (Units.mk0 v hv) : ℂ) *
            ((Complex.normSq v : ℝ) : ℂ) ^ ((1 - s) - 1) else 0 :=
      integral_congr_ae (Filter.Eventually.of_forall fun v => by
        by_cases hv : v = 0
        · subst hv; simp
        · simp only [hv, ne_eq, not_false_eq_true, ↓reduceDIte, hchar_inv])
    rw [hZ_eq, zetaIntegralC]
    have hw_ne : ((Complex.normSq w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hwp.ne'
    push_cast; field_simp [hw_ne]
  have hL : 4 * ∫ u : ℂ, ∫ z : ℂ, K_L u z =
      zetaIntegralC s f (complexChar n τ) * zetaIntegralC (1 - s) (fourierC 1 g) (complexChar n τ)⁻¹ := by
    rw [MeasureTheory.integral_integral_swap hKL_int,
      show (4 : ℂ) = 2 * 2 by norm_num, mul_assoc, ← integral_const_mul]
    have hrhs_eq : zetaIntegralC s f (complexChar n τ) *
        zetaIntegralC (1 - s) (fourierC 1 g) (complexChar n τ)⁻¹ =
      2 * ∫ z : ℂ, zetaIntegralC s f (complexChar n τ) * (if hz : z ≠ 0 then
        fourierC 1 g z * ((complexChar n τ)⁻¹ (Units.mk0 z hz) : ℂ) * ((Complex.normSq z : ℝ) : ℂ) ^ ((1 - s) - 1) else 0) := by
      rw [integral_const_mul]; unfold zetaIntegralC; ring
    rw [hrhs_eq]
    congr 1; refine integral_congr_ae (hneC.mono fun z hz => ?_)
    dsimp only; rw [hKL_eq_prod z hz, dite_eq_left hz, hchar_inv]
  have hR : 4 * ∫ u : ℂ, ∫ w : ℂ, K_R u w =
      zetaIntegralC (1 - s) (fourierC 1 f) (complexChar n τ)⁻¹ * zetaIntegralC s g (complexChar n τ) := by
    rw [MeasureTheory.integral_integral_swap hKR_int,
      show (4 : ℂ) = 2 * 2 by norm_num, mul_assoc, ← integral_const_mul]
    have hrhs_eq : zetaIntegralC (1 - s) (fourierC 1 f) (complexChar n τ)⁻¹ *
        zetaIntegralC s g (complexChar n τ) =
      2 * ∫ w : ℂ, zetaIntegralC (1 - s) (fourierC 1 f) (complexChar n τ)⁻¹ * (if hw : w ≠ 0 then
        g w * (complexChar n τ (Units.mk0 w hw) : ℂ) * ((Complex.normSq w : ℝ) : ℂ) ^ (s - 1) else 0) := by
      rw [integral_const_mul]; unfold zetaIntegralC; ring
    rw [hrhs_eq]
    congr 1; refine integral_congr_ae (hneC.mono fun w hw => ?_)
    dsimp only; rw [hKR_eq_prod w hw, dite_eq_left hw]
  rw [← hL, hmid, hR]

/-- Tate's multiplication formula over `ℂ` for `ψ_{ℂ, 1}` (distinct integration variable `u`). -/
theorem zetaIntegralC_mul_eq_one (f g : 𝓢(ℂ, ℂ)) (s τ : ℂ) (n : ℤ)
    (h1 : 0 < (s + τ).re) (h2 : (s + τ).re < 1) :
    zetaIntegralC s f (complexChar n τ) *
      zetaIntegralC (1 - s) (fourierC 1 g) (complexChar n τ)⁻¹ =
    zetaIntegralC (1 - s) (fourierC 1 f) (complexChar n τ)⁻¹ *
      zetaIntegralC s g (complexChar n τ) :=
  zetaIntegralC_mul_eq_one_aux f g.continuous g.integrable
    (by rw [show fourierC 1 (⇑g) = ⇑(fourierCSchwartz g) from funext fun z => (fourierCSchwartz_apply g z).symm]
        exact (fourierCSchwartz g).continuous) s τ n
    (integrable_zetaIntegralC g s τ n h1)
    ((integrable_zetaIntegralC (fourierCSchwartz g) (1 - s) (-τ) (-n)
      (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.neg_re] at h2 ⊢; linarith)).congr
      (Filter.Eventually.of_forall fun z => by by_cases hz : z = 0 <;> simp [hz, fourierCSchwartz_apply]))
    h1 h2

/-- Local functional equation over `ℂ` for ALL Schwartz functions `f : 𝓢(ℂ, ℂ)` and ALL
fixed `a ∈ ℂˣ` on the convergence strip `0 < Re(s + τ) < 1` (Tate 1950, §2.5; Tate 1979, §3.1). -/
theorem zetaIntegralC_functional_eq (f : 𝓢(ℂ, ℂ)) (s τ : ℂ) (n : ℤ) (a : ℂˣ)
    (h1 : 0 < (s + τ).re) (h2 : (s + τ).re < 1) :
    zetaIntegralC (1 - s) (fourierC a f) (complexChar n τ)⁻¹ =
      gammaFactorIrredC n τ s a * zetaIntegralC s f (complexChar n τ) := by
  have hn_nn : (0 : ℝ) ≤ (n.natAbs : ℝ) / 2 := by positivity
  have h1' : 0 < (s + τ + (n.natAbs : ℂ) / 2).re := by
    have : (s + τ + (n.natAbs : ℂ) / 2).re = (s + τ).re + (n.natAbs : ℝ) / 2 := by
      simp [Complex.add_re]
    linarith
  have h2' : 0 < ((1 - s) + (-τ) + ((-n).natAbs : ℂ) / 2).re := by
    have hre : ((1 - s) + (-τ) + ((-n).natAbs : ℂ) / 2).re = 1 - (s + τ).re + (n.natAbs : ℝ) / 2 := by
      simp [Complex.add_re, Complex.sub_re, Int.natAbs_neg]; ring
    linarith
  have hf_std : fourierC 1 (stdTestC n) = fun w => Complex.I ^ n.natAbs * stdTestC (-n) w :=
    funext (fourierC_stdTestC n)
  have hstd_zint := integrable_zetaIntegralC_of_decay (stdTestC_continuous n) (stdTestC_decay n) s τ n h1
  have hstd_hat_zint : Integrable (fun z : ℂ => if hz : z ≠ 0 then
      fourierC 1 (stdTestC n) z * (complexChar (-n) (-τ) (Units.mk0 z hz) : ℂ) *
        ((Complex.normSq z : ℝ) : ℂ) ^ ((1 - s) - 1) else 0) volume := by
    have h := (integrable_zetaIntegralC_of_decay (stdTestC_continuous (-n)) (stdTestC_decay (-n)) (1 - s) (-τ) (-n)
      (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.neg_re] at h2 ⊢; linarith)).const_mul
        (Complex.I ^ n.natAbs)
    exact h.congr (Filter.Eventually.of_forall fun z => by
      by_cases hz : z = 0 <;> simp [hz, hf_std, mul_assoc])
  have hmul := zetaIntegralC_mul_eq_one_aux f (stdTestC_continuous n) (stdTestC_integrable n)
    (by rw [hf_std]; exact continuous_const.mul (stdTestC_continuous (-n))) s τ n hstd_zint hstd_hat_zint h1 h2
  have hstd := zetaIntegralC_stdTestC_functional_eq s τ n 1 h1' h2'
  have hstd_ne : zetaIntegralC s (stdTestC n) (complexChar n τ) ≠ 0 := by
    rw [zetaIntegralC_stdTestC s τ n h1']
    exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) (LFactorIrredC_ne_zero_of_re_pos n τ s h1')
  have hfe1 : zetaIntegralC (1 - s) (fourierC 1 f) (complexChar n τ)⁻¹ =
      gammaFactorIrredC n τ s 1 * zetaIntegralC s f (complexChar n τ) := by
    rw [hstd] at hmul
    apply mul_right_cancel₀ hstd_ne
    calc zetaIntegralC (1 - s) (fourierC 1 f) (complexChar n τ)⁻¹ *
            zetaIntegralC s (stdTestC n) (complexChar n τ)
        = zetaIntegralC s f (complexChar n τ) *
            (gammaFactorIrredC n τ s 1 * zetaIntegralC s (stdTestC n) (complexChar n τ)) := hmul.symm
      _ = (gammaFactorIrredC n τ s 1 * zetaIntegralC s f (complexChar n τ)) *
            zetaIntegralC s (stdTestC n) (complexChar n τ) := by ring
  rw [zetaIntegralC_fourier_scale]
  have hinv_eq : (complexChar n τ)⁻¹ = complexChar (-n) (-τ) := by
    ext z; rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, complexChar_coe_eq_cpow,
      complexChar_coe_eq_cpow, mul_inv, ← Complex.cpow_neg, ← zpow_neg]
  have hscale_char : (complexChar n (s + τ - 1 / 2) a : ℂ) =
      detIrredC (n, τ) a * ((Complex.normSq (a : ℂ) : ℝ) : ℂ) ^ (s - 1 / 2) := by
    simp only [detIrredC, complexChar_coe_eq_cpow]
    rw [mul_assoc, ← Complex.cpow_add _ _ (by exact_mod_cast (Complex.normSq_pos.mpr a.ne_zero).ne')]
    congr 2; ring
  rw [← hinv_eq, hfe1, ← mul_assoc, gammaFactorIrredC, gammaFactorIrredC,
    epsFactorIrredC_scale n τ s a, hscale_char]; ring

/-! ### Analytic-continuation uniqueness of local `γ`-factors from the strip -/

/-- Any function `γ' : ℂ → ℂ` analytic on a connected open set `U` containing a point `s₀`
of the convergence strip `0 < Re(s + τ) < 1` that satisfies the real Tate functional equation
with `stdTestR δ` on `U ∩ {0 < Re(s + τ) < 1}` agrees with `gammaFactorIrredR1 δ τ · a` on
all of `U`. -/
theorem gammaFactorIrredR1_unique_on_domain (δ : ZMod 2) (τ : ℂ) (a : ℝˣ)
    {U : Set ℂ} (hU_conn : IsPreconnected U) (hU_open : IsOpen U)
    {s₀ : ℂ} (hs₀ : s₀ ∈ U) (h1 : 0 < (s₀ + τ).re) (h2 : (s₀ + τ).re < 1)
    {γ' : ℂ → ℂ} (hγ'_ana : AnalyticOnNhd ℂ γ' U)
    (hγ_ana : AnalyticOnNhd ℂ (fun s => gammaFactorIrredR1 δ τ s a) U)
    (hfe : ∀ s ∈ U, 0 < (s + τ).re → (s + τ).re < 1 →
      zetaIntegralR (1 - s) (fourierR a (stdTestR δ)) (realChar δ τ)⁻¹ =
        γ' s * zetaIntegralR s (stdTestR δ) (realChar δ τ)) :
    Set.EqOn γ' (fun s => gammaFactorIrredR1 δ τ s a) U := by
  have hstrip_open : IsOpen {s : ℂ | 0 < (s + τ).re ∧ (s + τ).re < 1} :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.add continuous_const))).inter
      (isOpen_lt (Complex.continuous_re.comp (continuous_id.add continuous_const)) continuous_const)
  have heq_nhd : ∀ᶠ s in 𝓝 s₀, γ' s = gammaFactorIrredR1 δ τ s a := by
    filter_upwards [(hU_open.inter hstrip_open).mem_nhds ⟨hs₀, h1, h2⟩] with s ⟨hsU, hs1, hs2⟩
    have h1' : 0 < (s + τ + (δ.val : ℂ)).re := by
      have : (0 : ℝ) ≤ (δ.val : ℝ) := Nat.cast_nonneg _
      simp only [Complex.add_re, Complex.natCast_re] at hs1 ⊢; linarith
    have h2' : 0 < ((1 - s) + (-τ) + (δ.val : ℂ)).re := by
      have : (0 : ℝ) ≤ (δ.val : ℝ) := Nat.cast_nonneg _
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hs2 ⊢
      linarith
    have hne : zetaIntegralR s (stdTestR δ) (realChar δ τ) ≠ 0 := by
      rw [zetaIntegralR_stdTestR s τ δ h1']; exact Complex.Gammaℝ_ne_zero_of_re_pos h1'
    exact mul_right_cancel₀ hne
      ((hfe s hsU hs1 hs2).symm.trans (zetaIntegralR_stdTestR_functional_eq s τ δ a h1' h2'))
  exact hγ'_ana.eqOn_of_preconnected_of_eventuallyEq hγ_ana hU_conn hs₀ heq_nhd

/-- Complex analogue of `gammaFactorIrredR1_unique_on_domain`. -/
theorem gammaFactorIrredC_unique_on_domain (n : ℤ) (τ : ℂ) (a : ℂˣ)
    {U : Set ℂ} (hU_conn : IsPreconnected U) (hU_open : IsOpen U)
    {s₀ : ℂ} (hs₀ : s₀ ∈ U) (h1 : 0 < (s₀ + τ).re) (h2 : (s₀ + τ).re < 1)
    {γ' : ℂ → ℂ} (hγ'_ana : AnalyticOnNhd ℂ γ' U)
    (hγ_ana : AnalyticOnNhd ℂ (fun s => gammaFactorIrredC n τ s a) U)
    (hfe : ∀ s ∈ U, 0 < (s + τ).re → (s + τ).re < 1 →
      zetaIntegralC (1 - s) (fourierC a (stdTestC n)) (complexChar n τ)⁻¹ =
        γ' s * zetaIntegralC s (stdTestC n) (complexChar n τ)) :
    Set.EqOn γ' (fun s => gammaFactorIrredC n τ s a) U := by
  have hstrip_open : IsOpen {s : ℂ | 0 < (s + τ).re ∧ (s + τ).re < 1} :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.add continuous_const))).inter
      (isOpen_lt (Complex.continuous_re.comp (continuous_id.add continuous_const)) continuous_const)
  have heq_nhd : ∀ᶠ s in 𝓝 s₀, γ' s = gammaFactorIrredC n τ s a := by
    filter_upwards [(hU_open.inter hstrip_open).mem_nhds ⟨hs₀, h1, h2⟩] with s ⟨hsU, hs1, hs2⟩
    have hn_nn : (0 : ℝ) ≤ (n.natAbs : ℝ) / 2 := by positivity
    have h1' : 0 < (s + τ + (n.natAbs : ℂ) / 2).re := by
      have : (s + τ + (n.natAbs : ℂ) / 2).re = (s + τ).re + (n.natAbs : ℝ) / 2 := by
        simp [Complex.add_re]
      linarith
    have h2' : 0 < ((1 - s) + (-τ) + ((-n).natAbs : ℂ) / 2).re := by
      have hre : ((1 - s) + (-τ) + ((-n).natAbs : ℂ) / 2).re = 1 - (s + τ).re + (n.natAbs : ℝ) / 2 := by
        simp [Complex.add_re, Complex.sub_re, Int.natAbs_neg]; ring
      linarith
    have hne : zetaIntegralC s (stdTestC n) (complexChar n τ) ≠ 0 := by
      rw [zetaIntegralC_stdTestC s τ n h1']
      exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) (LFactorIrredC_ne_zero_of_re_pos n τ s h1')
    exact mul_right_cancel₀ hne
      ((hfe s hsU hs1 hs2).symm.trans (zetaIntegralC_stdTestC_functional_eq s τ n a h1' h2'))
  exact hγ'_ana.eqOn_of_preconnected_of_eventuallyEq hγ_ana hU_conn hs₀ heq_nhd

end TruthMines.Core.NumberTheory.Automorphic.ArchimedeanWeil
