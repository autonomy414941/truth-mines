module

public import TruthMines.MahlerCount.Energy
public import Mathlib.Tactic.LinearCombination

/-!
# Contractive reflection of a pole
-/

@[expose] public section

noncomputable section
namespace TruthMines.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries


def ray (a : ℂ) : Series := 1 - C a * X
def resolvent (a : ℂ) : Series := PowerSeries.mk fun n => a^n
def moment (a : ℂ) : Series := resolvent a - 1
def discFactor (b : ℂ) : Series := (C b - X) * resolvent (conj b)

@[simp] theorem ray_resolvent (a : ℂ) : ray a * resolvent a = 1 := by
  ext n
  cases n with
  | zero => simp [ray, resolvent]
  | succ n =>
    rw [ray, sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul]
    simp [resolvent, coeff_mk, pow_succ', coeff_one]

theorem cancel_ray {a : ℂ} {f g : Series} (h : f * ray a = g * ray a) : f = g := by
  simpa only [mul_assoc, ray_resolvent, mul_one] using congrArg (· * resolvent a) h

@[simp] theorem discFactor_ray (b : ℂ) :
    discFactor b * ray (conj b) = C b - X := by
  rw [discFactor, mul_assoc, mul_comm (resolvent _), ray_resolvent, mul_one]

@[simp] theorem constant_discFactor (b : ℂ) : constantCoeff (discFactor b) = b := by
  have h := congrArg constantCoeff (discFactor_ray b)
  simpa [ray] using h

@[simp] theorem coeff_moment (a : ℂ) (n : ℕ) :
    coeff n (moment a) = if n = 0 then 0 else a^n := by
  by_cases hn : n = 0 <;> simp [moment, resolvent, coeff_mk, coeff_one, hn]

theorem ray_log (a : ℂ) : ray a * moment a = -euler (ray a) := by
  rw [moment, mul_sub, ray_resolvent, mul_one]
  simp [ray, euler]
  ring

/-- Reflecting the pole subtracts the logarithmic derivative of its Blaschke factor. -/
theorem discFactor_log {a : ℂ} (ha : a ≠ 0) :
    discFactor a⁻¹ * (moment a - moment (conj a⁻¹)) = -euler (discFactor a⁻¹) := by
  have h1 : discFactor a⁻¹ * ray (conj a⁻¹) = C a⁻¹ * ray a := by
    rw [discFactor_ray, ray, mul_sub, mul_one, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one,
      one_mul]
  have h2 := congrArg euler h1
  rw [euler_mul, euler_mul, show euler (C a⁻¹) = 0 by simp [euler]] at h2
  apply cancel_ray (a := conj a⁻¹)
  linear_combination
    moment a * h1 + C a⁻¹ * ray_log a - discFactor a⁻¹ * ray_log (conj a⁻¹) + h2

private theorem conservation (a u v : ℂ) :
    ‖u - conj a * v‖^2 - ‖a * u - v‖^2 = (1-‖a‖^2)*(‖u‖^2-‖v‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem contractive_discFactor {b : ℂ} (hb : ‖b‖ ≤ 1) : Contractive (discFactor b) := by
  intro d v
  let u := resolvent (conj b) * v
  have horig : v = u - C (conj b) * (X*u) := by
    change v = (resolvent _ * v) - C _ * (X * (resolvent _ * v))
    simpa only [ray, sub_mul, one_mul, mul_assoc] using
      (show ray (conj b) * (resolvent (conj b)*v) = v by rw [← mul_assoc, ray_resolvent, one_mul]).symm
  have hnew : discFactor b * v = C b * u - X * u := by
    rw [discFactor, mul_assoc, sub_mul]
  have he : energy d v - energy d (discFactor b * v) =
      (1-‖b‖^2)*(energy d u - energy d (X*u)) := by
    unfold energy
    rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [hnew, horig, map_sub, map_sub, coeff_C_mul, coeff_C_mul]
    exact conservation b _ _
  have hx : energy d u - energy d (X*u) = ‖coeff d u‖^2 := by
    unfold energy
    rw [sum_range_succ, sum_range_succ' (fun k => ‖coeff k (X * u)‖^2)]
    simp [coeff_succ_X_mul]
  apply sub_nonneg.mp
  rw [he, hx]
  exact mul_nonneg (by nlinarith [norm_nonneg b]) (sq_nonneg _)

end TruthMines.MahlerCount
