module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Truncated coefficient energy and contractive Blaschke filters

Finite `ℓ²` coefficient energy on formal complex power series, the Euler
derivative `X * d/dX`, contractive multipliers, and elementary Blaschke
factors `discFactor b` reflecting poles across the unit circle.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.MahlerMeasure.SeriesFilter

open scoped Classical ComplexConjugate
open Finset PowerSeries

abbrev Series := PowerSeries ℂ

/-- The sum of squared moduli of coefficients up to and including degree `d`. -/
def energy (d : ℕ) (u : Series) : ℝ := ∑ k ∈ range (d + 1), ‖coeff k u‖ ^ 2

theorem energy_nonneg (d : ℕ) (u : Series) : 0 ≤ energy d u :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem energy_mono {n d : ℕ} (h : n ≤ d) (u : Series) : energy n u ≤ energy d u :=
  sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h)) fun _ _ _ ↦ sq_nonneg _

theorem coeff_sq_le_energy {n d : ℕ} (h : n ≤ d) (u : Series) :
    ‖coeff n u‖ ^ 2 ≤ energy d u :=
  single_le_sum (f := fun k ↦ ‖coeff k u‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    (mem_range.mpr (Nat.lt_succ_of_le h))

theorem energy_sub (d : ℕ) (u v : Series) :
    energy d (u - v) ≤ 2 * energy d u + 2 * energy d v := by
  unfold energy
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ ↦ ?_
  rw [map_sub]
  have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
    (norm_sub_le (coeff k u) (coeff k v))
  nlinarith [sq_nonneg (‖coeff k u‖ - ‖coeff k v‖)]

theorem energy_C_mul (d : ℕ) (a : ℂ) (u : Series) :
    energy d (C a * u) = ‖a‖ ^ 2 * energy d u := by
  simp only [energy, coeff_C_mul, norm_mul, mul_pow, mul_sum]

theorem coeff_mul_bound {n d : ℕ} (hn : n ≤ d) (u v : Series) :
    ‖coeff n (u * v)‖ ^ 2 ≤ energy d u * energy d v := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i u * coeff j v)]
  calc
    _ ≤ (∑ k ∈ range (n + 1), ‖coeff k u * coeff (n - k) v‖) ^ 2 := by
      gcongr; exact norm_sum_le _ _
    _ ≤ energy n u * energy n v := by
      simp_rw [norm_mul]
      have h := sum_mul_sq_le_sq_mul_sq (range (n + 1)) (fun k ↦ ‖coeff k u‖)
        (fun k ↦ ‖coeff (n - k) v‖)
      have hr := sum_range_reflect (fun j ↦ ‖coeff j v‖ ^ 2) (n + 1)
      rw [Nat.add_sub_cancel] at hr
      rw [hr] at h
      exact h
    _ ≤ _ := mul_le_mul (energy_mono hn _) (energy_mono hn _) (energy_nonneg _ _)
      (energy_nonneg _ _)

/-- Multiplication decreases the truncated `ℓ²` norm of every finite segment. -/
def Contractive (B : Series) : Prop := ∀ d v, energy d (B * v) ≤ energy d v

theorem Contractive.mul {B C : Series} (hb : Contractive B) (hc : Contractive C) :
    Contractive (B * C) := by
  intro d v
  rw [mul_assoc]
  exact (hb _ _).trans (hc _ _)

theorem Contractive.prod {ι : Type*} (s : Finset ι) (b : ι → Series)
    (hb : ∀ i ∈ s, Contractive (b i)) : Contractive (∏ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => intro d v; simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (hb i (mem_insert_self ..)).mul (ih fun j hj ↦ hb j (mem_insert_of_mem hj))

theorem Contractive.energy_le {B : Series} (hb : Contractive B) (d : ℕ) :
    energy d B ≤ 1 := by
  simpa [energy, coeff_one, apply_ite (fun x : ℂ ↦ ‖x‖), ite_pow] using hb d 1

theorem Contractive.coeff_le {B : Series} (hb : Contractive B) (n : ℕ) :
    ‖coeff n B‖ ≤ 1 := by
  have h := (coeff_sq_le_energy le_rfl B (n := n)).trans (hb.energy_le _)
  nlinarith

def euler (f : Series) : Series := X * derivative f

theorem coeff_euler (u : Series) (n : ℕ) : coeff n (euler u) = coeff n u * n := by
  cases n with
  | zero => simp [euler]
  | succ n => simp [euler, coeff_succ_X_mul, coeff_derivative]

theorem euler_mul (f g : Series) : euler (f * g) = f * euler g + g * euler f := by
  simp only [euler, Derivation.leibniz, smul_eq_mul]
  ring

def ray (a : ℂ) : Series := 1 - C a * X
def resolvent (a : ℂ) : Series := PowerSeries.mk fun n ↦ a ^ n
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
    coeff n (moment a) = if n = 0 then 0 else a ^ n := by
  by_cases hn : n = 0 <;> simp [moment, resolvent, coeff_mk, coeff_one, hn]

theorem ray_log (a : ℂ) : ray a * moment a = -euler (ray a) := by
  rw [moment, mul_sub, ray_resolvent, mul_one]
  simp [ray, euler]
  ring

/-- Reflecting a pole subtracts the logarithmic derivative of its Blaschke factor. -/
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
    ‖u - conj a * v‖ ^ 2 - ‖a * u - v‖ ^ 2 = (1 - ‖a‖ ^ 2) * (‖u‖ ^ 2 - ‖v‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem contractive_discFactor {b : ℂ} (hb : ‖b‖ ≤ 1) : Contractive (discFactor b) := by
  intro d v
  let u := resolvent (conj b) * v
  have horig : v = u - C (conj b) * (X * u) := by
    change v = (resolvent _ * v) - C _ * (X * (resolvent _ * v))
    simpa only [ray, sub_mul, one_mul, mul_assoc] using
      (show ray (conj b) * (resolvent (conj b) * v) = v by
        rw [← mul_assoc, ray_resolvent, one_mul]).symm
  have hnew : discFactor b * v = C b * u - X * u := by
    rw [discFactor, mul_assoc, sub_mul]
  have he : energy d v - energy d (discFactor b * v) =
      (1 - ‖b‖ ^ 2) * (energy d u - energy d (X * u)) := by
    unfold energy
    rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [hnew, horig, map_sub, map_sub, coeff_C_mul, coeff_C_mul]
    exact conservation b _ _
  have hx : energy d u - energy d (X * u) = ‖coeff d u‖ ^ 2 := by
    unfold energy
    rw [sum_range_succ, sum_range_succ' (fun k ↦ ‖coeff k (X * u)‖ ^ 2)]
    simp [coeff_succ_X_mul]
  apply sub_nonneg.mp
  rw [he, hx]
  exact mul_nonneg (by nlinarith [norm_nonneg b]) (sq_nonneg _)

end TruthMines.Core.NumberTheory.MahlerMeasure.SeriesFilter
