/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.GaussianIntegral
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # The normalized Euclidean heat kernel

On a finite-dimensional real inner product space, the Gaussian heat kernel
has unit Lebesgue integral and genuine smooth Fréchet derivatives. The
derivative estimates use the native chain rule for iterated derivatives of
a composition with the exponential and the quadratic norm function.
-/


@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped NNReal Topology

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The real Gaussian of quadratic decay parameter b. -/
def gaussian (b : ℝ) (x : E) : ℝ := Real.exp (-b * ‖x‖ ^ 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gaussian_contDiff (b : ℝ) : ContDiff ℝ ⊤ (gaussian (E := E) b) :=
  Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem quadratic_fderiv (b : ℝ) :
    fderiv ℝ (fun x : E => -b * ‖x‖ ^ 2) =
      ((-2*b) • innerSL ℝ (E := E) : E → (E →L[ℝ] ℝ)) := by
  change fderiv ℝ ((-b) • (fun x : E => ‖x‖ ^ 2)) = _
  rw [fderiv_const_smul_field, fderiv_norm_sq]
  funext x
  apply ContinuousLinearMap.ext
  intro v
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem quadratic_derivative_bound {b : ℝ} (hb : 0 ≤ b) (x : E)
    (i : ℕ) (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun x : E => -b * ‖x‖ ^ 2) x‖ ≤
      (1 + 2*b*(1+‖x‖)) ^ i := by
  let D : ℝ := 1 + 2*b*(1+‖x‖)
  have hD : 1 ≤ D := by
    dsimp [D]
    have h : 0 ≤ 2*b*(1+‖x‖) := by positivity
    linarith
  have hDb : 2*b ≤ D := by dsimp [D]; nlinarith [norm_nonneg x]
  have hDx : 2*b * ‖x‖ ≤ D := by dsimp [D]; nlinarith [norm_nonneg x]
  cases i with
  | zero => omega
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv, quadratic_fderiv]
    let L : E →L[ℝ] (E →L[ℝ] ℝ) := (-2*b) • innerSL ℝ
    change ‖iteratedFDeriv ℝ n (L : E → (E →L[ℝ] ℝ)) x‖ ≤ D ^ (n+1)
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero, pow_one]
      change ‖(-2*b) • innerSL ℝ x‖ ≤ D
      rw [norm_smul, Real.norm_of_nonpos (by linarith), innerSL_apply_norm]
      simpa using hDx
    | succ n =>
      rw [← norm_iteratedFDeriv_fderiv]
      have hL : fderiv ℝ (L : E → (E →L[ℝ] ℝ)) = fun _ => L :=
        funext fun y => L.fderiv
      rw [hL]
      cases n with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        have hbound : ‖L‖ ≤ 2*b := by
          apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
          intro v
          change ‖(-2*b) • innerSL ℝ v‖ ≤ 2*b*‖v‖
          rw [norm_smul, Real.norm_of_nonpos (by linarith), innerSL_apply_norm]
          ring_nf
          exact le_rfl
        change ‖L‖ ≤ D^2
        exact hbound.trans (hDb.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hD) (show 0 ≤ D by linarith)]))
      | succ n =>
        simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using
          (pow_nonneg (show 0 ≤ D by linarith) (n+3))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A polynomial times Gaussian bound on each genuine iterated derivative.
Only a quadratic inner function is needed in the composition estimate. -/
theorem gaussian_derivative_bound {b : ℝ} (hb : 0 ≤ b) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (gaussian b) x‖ ≤
      (n.factorial : ℝ) * gaussian b x * (1 + 2*b*(1+‖x‖)) ^ n := by
  have hq : ContDiff ℝ ⊤ (fun x : E => -b * ‖x‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  change ‖iteratedFDeriv ℝ n (Real.exp ∘ fun x : E => -b * ‖x‖ ^ 2) x‖ ≤ _
  apply norm_iteratedFDeriv_comp_le Real.contDiff_exp hq (by simp) x
  · intro i hi
    have h : iteratedDeriv i Real.exp = Real.exp := by
      simpa using iteratedDeriv_exp_const_mul i 1
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, h, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact le_rfl
  · intro i hi hn
    exact quadratic_derivative_bound hb x i hi

/-- The normalizing mass factor of the heat kernel. -/
def heatFactor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (t : ℝ) : ℝ :=
  ((4 * Real.pi * t) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹

/-- The standard Euclidean heat kernel of positive time t. -/
def heatKernel (t : ℝ) (x : E) : ℝ :=
  heatFactor E t * gaussian ((4*t)⁻¹) x

omit [MeasurableSpace E] [BorelSpace E] in
theorem heatFactor_pos {t : ℝ} (ht : 0 < t) : 0 < heatFactor E t := by
  unfold heatFactor
  positivity

omit [MeasurableSpace E] [BorelSpace E] in
theorem heatKernel_pos {t : ℝ} (ht : 0 < t) (x : E) : 0 < heatKernel t x :=
  mul_pos (heatFactor_pos ht) (Real.exp_pos _)

theorem gaussian_integrable {b : ℝ} (hb : 0 < b) : Integrable (gaussian (E := E) b) := by
  have h := TruthMines.Core.Analysis.GaussianIntegral.integrable_exp_neg_mul_norm_sub_sq hb (0 : E)
  unfold gaussian
  simpa only [sub_zero] using h

theorem heatKernel_integrable {t : ℝ} (ht : 0 < t) : Integrable (heatKernel (E := E) t) := by
  exact (gaussian_integrable (by positivity : 0 < (4*t)⁻¹)).const_mul (heatFactor E t)

/-- Normalization of the actual kernel with respect to Euclidean Lebesgue measure. -/
theorem integral_heatKernel {t : ℝ} (ht : 0 < t) : (∫ x : E, heatKernel t x) = 1 := by
  simp only [heatKernel, gaussian, integral_const_mul]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity : 0 < (4*t)⁻¹)]
  have h : Real.pi / (4*t)⁻¹ = 4 * Real.pi * t := by
    rw [div_inv_eq_mul]
    ring
  rw [h, heatFactor, inv_mul_cancel₀ (by positivity)]

omit [MeasurableSpace E] [BorelSpace E] in
theorem heatKernel_contDiff (t : ℝ) : ContDiff ℝ ⊤ (heatKernel (E := E) t) :=
  contDiff_const.mul (gaussian_contDiff _)

omit [MeasurableSpace E] [BorelSpace E] in
theorem heatKernel_derivative_bound {t : ℝ} (ht : 0 < t) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (heatKernel t) x‖ ≤
      (n.factorial : ℝ) * heatKernel t x * (1 + 2*(4*t)⁻¹*(1+‖x‖)) ^ n := by
  change ‖iteratedFDeriv ℝ n (heatFactor E t • gaussian ((4*t)⁻¹)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply
      ((gaussian_contDiff (E := E) ((4*t)⁻¹)).contDiffAt.of_le (by simp)),
      norm_smul, Real.norm_of_nonneg (heatFactor_pos ht).le]
  calc
    _ ≤ heatFactor E t *
      ((n.factorial : ℝ) * gaussian ((4*t)⁻¹) x * (1 + 2*(4*t)⁻¹*(1+‖x‖)) ^ n) :=
      mul_le_mul_of_nonneg_left (gaussian_derivative_bound (by positivity) n x)
        (heatFactor_pos ht).le
    _ = _ := by unfold heatKernel; ring

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
