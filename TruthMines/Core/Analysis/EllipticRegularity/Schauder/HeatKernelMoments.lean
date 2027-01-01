/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.HeatKernel
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Genuine Gaussian derivative moments

All Gaussian derivative moments required for the Hölder estimate are
integrable. Dilation of the actual derivatives and of Euclidean Lebesgue
measure gives their exact scaling in positive time.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped NNReal Topology

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Polynomial growth can be absorbed by half of the Gaussian decay. -/
theorem gaussian_polynomial_dominated {b : ℝ} (hb : 0 < b) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, (1+‖x‖)^j * gaussian b x ≤ C * gaussian (b/2) x := by
  let c := b/2
  have hc : 0 < c := by dsimp [c]; positivity
  let A := 2 + c⁻¹
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let C := A^j * (j.factorial : ℝ) * Real.exp 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro x
  have hA₂ : 2 ≤ A := le_add_of_nonneg_right (inv_nonneg.mpr hc.le)
  have hAc : 1 ≤ A*c := by
    dsimp [A]
    rw [add_mul, inv_mul_cancel₀ hc.ne']
    linarith
  have hx : 1+‖x‖ ≤ A*(1+c*‖x‖^2) := by
    calc
      _ ≤ 2 + ‖x‖^2 := by nlinarith [sq_nonneg (‖x‖-1/2)]
      _ ≤ A + A*c*‖x‖^2 := add_le_add hA₂
        (by simpa using mul_le_mul_of_nonneg_right hAc (sq_nonneg ‖x‖))
      _ = _ := by ring
  have he := (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos j : (0:ℝ) < j.factorial)).mp
    (Real.pow_div_factorial_le_exp (1+c*‖x‖^2) (by positivity) j)
  have hp : (1+‖x‖)^j ≤ C * Real.exp (c*‖x‖^2) := by
    calc
      _ ≤ (A*(1+c*‖x‖^2))^j := pow_le_pow_left₀ (by positivity) hx _
      _ = A^j*(1+c*‖x‖^2)^j := mul_pow _ _ _
      _ ≤ A^j*(Real.exp (1+c*‖x‖^2)*(j.factorial:ℝ)) :=
        mul_le_mul_of_nonneg_left he (pow_nonneg hA _)
      _ = _ := by rw [Real.exp_add]; dsimp [C]; ring
  calc
    _ ≤ (C * Real.exp (c*‖x‖^2)) * gaussian b x :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = C * gaussian c x := by
      simp only [gaussian]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [c]
      ring

/-- Every polynomially weighted Gaussian is integrable. -/
theorem gaussian_polynomial_integrable {b : ℝ} (hb : 0 < b) (j : ℕ) :
    Integrable (fun x : E => (1+‖x‖)^j * gaussian b x) := by
  obtain ⟨C, hC, h⟩ := gaussian_polynomial_dominated (E := E) hb j
  apply ((gaussian_integrable (E := E) (by positivity : 0 < b/2)).const_mul C).mono'
  · exact ((continuous_const.add continuous_norm).pow j |>.mul
      (gaussian_contDiff b).continuous).aestronglyMeasurable
  · filter_upwards [] with x
    rw [Real.norm_of_nonneg (by unfold gaussian; positivity)]
    exact h x

/-- The actual weighted derivative of the Gaussian heat kernel is L¹ for
positive time, in particular for every classical Hölder exponent. -/
theorem heatKernel_derivative_moment_integrable {t : ℝ} (ht : 0 < t)
    (n : ℕ) (α : ℝ≥0) (hα : α ≤ 1) :
    Integrable (fun x : E => ‖iteratedFDeriv ℝ n (heatKernel t) x‖ * ‖x‖ ^ (α:ℝ)) := by
  let b := (4*t)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  let C := (n.factorial : ℝ) * heatFactor E t * (1+2*b)^n
  have hC : 0 ≤ C := by
    have := heatFactor_pos (E := E) ht
    dsimp [C]
    positivity
  apply ((gaussian_polynomial_integrable (E := E) hb (n+1)).const_mul C).mono'
  · have hc := (heatKernel_contDiff (E := E) t).continuous_iteratedFDeriv (m := n) (by simp)
    have hp : Continuous (fun x : E => ‖x‖ ^ (α : ℝ)) :=
      continuous_norm.rpow_const (fun _ => Or.inr α.coe_nonneg)
    exact (hc.norm.mul hp).aestronglyMeasurable
  · filter_upwards [] with x
    have hr : ‖x‖ ^ (α : ℝ) ≤ 1+‖x‖ := by
      by_cases hsmall : ‖x‖ ≤ 1
      · exact (Real.rpow_le_one (norm_nonneg _) hsmall α.coe_nonneg).trans
          (le_add_of_nonneg_right (norm_nonneg _))
      · have hh : (α:ℝ) ≤ 1 := by exact_mod_cast hα
        calc
          _ ≤ ‖x‖ ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hsmall) hh
          _ ≤ 1+‖x‖ := by simp
    have hpoly : 1+2*b*(1+‖x‖) ≤ (1+2*b)*(1+‖x‖) := by
      nlinarith [norm_nonneg x]
    have hD := heatKernel_derivative_bound ht n x
    have hK := heatKernel_pos ht x
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ ((n.factorial:ℝ) * heatKernel t x * (1+2*b*(1+‖x‖))^n) *
          (1+‖x‖) :=
        mul_le_mul hD hr (by positivity) (by positivity)
      _ ≤ ((n.factorial:ℝ) * heatKernel t x * ((1+2*b)*(1+‖x‖))^n) *
          (1+‖x‖) := by
        gcongr
      _ = C * ((1+‖x‖)^(n+1) * gaussian b x) := by
        rw [mul_pow, pow_succ]
        dsimp [C, heatKernel, b]
        ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- Heat kernels of all positive times are dilates of the time-one kernel. -/
theorem heatKernel_scale {t : ℝ} (ht : 0 < t) :
    heatKernel (E := E) t =
      fun x => (Real.sqrt t ^ (Module.finrank ℝ E))⁻¹ *
        heatKernel 1 ((Real.sqrt t)⁻¹ • x) := by
  let d := Module.finrank ℝ E
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hd : t ^ ((d:ℝ)/2) = Real.sqrt t ^ d := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    ring
  funext x
  have hF : heatFactor E t = (Real.sqrt t ^ d)⁻¹ * heatFactor E 1 := by
    simp only [heatFactor, mul_one]
    rw [Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) ht.le, hd, mul_inv_rev]
  have hG : gaussian ((4*t)⁻¹) x = gaussian ((4*1)⁻¹) ((Real.sqrt t)⁻¹ • x) := by
    unfold gaussian
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_pow, inv_pow,
      Real.sq_sqrt ht.le]
    congr 1
    field_simp
  simp only [heatKernel, hF, hG, mul_assoc, d]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The actual iterated derivative scales by the Gaussian mass factor
and one inverse length for every derivative slot. -/
theorem heatKernel_derivative_scale {t : ℝ} (ht : 0 < t) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (heatKernel t) x =
      ((Real.sqrt t ^ (Module.finrank ℝ E))⁻¹ * ((Real.sqrt t)⁻¹)^n) •
        iteratedFDeriv ℝ n (heatKernel 1) ((Real.sqrt t)⁻¹ • x) := by
  let A : E →L[ℝ] E := (Real.sqrt t)⁻¹ • ContinuousLinearMap.id ℝ E
  have hA (y : E) : A y = (Real.sqrt t)⁻¹ • y := rfl
  rw [heatKernel_scale ht]
  change iteratedFDeriv ℝ n ((Real.sqrt t ^ (Module.finrank ℝ E))⁻¹ •
    (heatKernel 1 ∘ A)) x = _
  have hsm := (heatKernel_contDiff (E := E) 1).comp A.contDiff
  rw [iteratedFDeriv_const_smul_apply (hsm.contDiffAt.of_le (by simp)),
    A.iteratedFDeriv_comp_right (heatKernel_contDiff (E := E) 1) x (by simp)]
  let M := iteratedFDeriv ℝ n (heatKernel 1) (A x)
  have hM : M.compContinuousLinearMap (fun _ => A) = ((Real.sqrt t)⁻¹)^n • M := by
    ext v
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hA,
      smul_apply]
    rw [M.map_smul_univ]
    simp
  change _ • M.compContinuousLinearMap (fun _ => A) = _
  rw [hM, smul_smul]
  rfl

/-- Moment of the time-one kernel; it is finite and nonnegative. -/
def heatMoment (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (n : ℕ) (α : ℝ≥0) : ℝ :=
  ∫ x : E, ‖iteratedFDeriv ℝ n (heatKernel 1) x‖ * ‖x‖ ^ (α : ℝ)

theorem heatMoment_nonneg (n : ℕ) (α : ℝ≥0) : 0 ≤ heatMoment E n α :=
  integral_nonneg fun _ => by positivity

/-- Exact time scaling of the weighted Gaussian derivative moment. -/
theorem heatKernel_moment_scaling {t : ℝ} (ht : 0 < t) (n : ℕ) (α : ℝ≥0) :
    (∫ x : E, ‖iteratedFDeriv ℝ n (heatKernel t) x‖ * ‖x‖ ^ (α:ℝ)) =
      t ^ (((α:ℝ) - n)/2) * heatMoment E n α := by
  let s := Real.sqrt t
  let d := Module.finrank ℝ E
  have hs : 0 < s := Real.sqrt_pos.2 ht
  let C := (s^d)⁻¹*(s⁻¹)^n*s^(α:ℝ)
  let f : E → ℝ := fun x =>
    ‖iteratedFDeriv ℝ n (heatKernel 1) x‖ * ‖x‖ ^ (α:ℝ)
  have hf (x : E) : ‖x‖ ^ (α:ℝ) = s^(α:ℝ) * ‖s⁻¹ • x‖ ^ (α:ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), Real.mul_rpow
      (inv_nonneg.mpr hs.le) (norm_nonneg _), Real.inv_rpow hs.le]
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hpt (x : E) : ‖iteratedFDeriv ℝ n (heatKernel t) x‖ * ‖x‖ ^ (α:ℝ) =
      C * f (s⁻¹ • x) := by
    rw [heatKernel_derivative_scale ht, norm_smul, Real.norm_of_nonneg (by positivity), hf]
    dsimp [C, f, s, d]
    ring
  simp_rw [hpt, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume f _ (hR := inv_nonneg.mpr hs.le)]
  rw [inv_pow, inv_inv, smul_eq_mul]
  have hk : C * s^d = t ^ (((α:ℝ)-n)/2) := by
    dsimp [C]
    rw [inv_pow]
    calc
      _ = (s^n)⁻¹ * s^(α:ℝ) := by field_simp
      _ = s^((α:ℝ)-n) := by
        rw [mul_comm, Real.rpow_sub hs, Real.rpow_natCast, div_eq_mul_inv]
      _ = _ := by
        dsimp [s]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
        congr 1
        ring
  rw [← mul_assoc, hk]
  rfl

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
