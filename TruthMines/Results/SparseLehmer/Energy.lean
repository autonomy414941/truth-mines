module

public import TruthMines.Core.NumberTheory.MahlerMeasure.LogarithmicKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circle energy and radial contraction bounds

Specializations of the logarithmic kernel to weighted positive-definite
quadratic forms and points contracted uniformly onto the circle of radius
`exp (-t)`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseLehmer

open Core.NumberTheory.MahlerMeasure.LogKernel Real Finset
open scoped ComplexConjugate

lemma kernel_ne {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : 1 - u * conj v ≠ 0 := by
  apply sub_ne_zero.mpr
  have h : ‖u * conj v‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv.le).trans_lt hu
  intro he
  rw [← he, norm_one] at h
  exact lt_irrefl _ h

/-- Moving a point towards the origin loses at most the logarithm of the scale. -/
private lemma log_contraction {z : ℂ} (hz : ‖z‖ < 1) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    -log ‖1 - (r : ℂ) * z‖ ≤ -log ‖1 - z‖ - log r := by
  have hne : 0 < ‖1 - z‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hz; exact lt_irrefl _ hz)
  have hsq : (r * ‖1 - z‖) ^ 2 ≤ ‖1 - (r : ℂ) * z‖ ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_sub,
      Complex.normSq_mul, Complex.normSq_ofReal]
    simp only [Complex.normSq_one, one_mul, Complex.conj_re, Complex.re_ofReal_mul]
    have h := (Complex.re_le_norm z).trans hz.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hr')
      (show 0 ≤ 1 + r - 2 * r * z.re by nlinarith)]
  have he := log_le_log (mul_pos hr hne) (le_of_sq_le_sq hsq (norm_nonneg _))
  rw [log_mul hr.ne' hne.ne'] at he
  linarith

private def radial (x : ℂ) : ℝ := ‖x‖ / size x ^ 2

private lemma radial_pos {x : ℂ} (hx : x ≠ 0) : 0 < radial x :=
  div_pos (norm_pos_iff.mpr hx) (pow_pos (size_pos _) _)

private lemma radial_le (x : ℂ) : radial x ≤ 1 :=
  (div_le_one (pow_pos (size_pos _) _)).mpr ((norm_le_size x).trans
    (le_self_pow₀ (size_one x) (by decide)))

private lemma point_phase (t : ℝ) {x : ℂ} (hx : x ≠ 0) :
    point t x = (radial x : ℂ) * (↑(exp (-t)) * phase x) := by
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  simp only [point, denom, radial, phase, exp_neg, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_div, Complex.ofReal_pow]
  field_simp

lemma norm_radius {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(exp (-t) : ℂ) * z‖ < 1 := by
  rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)

/-- Compare the reflected diagonal energy with the purely angular one. -/
theorem kernel_phase {t : ℝ} (ht : 0 < t) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    kernel (point t x) (point t y) ≤
      kernel (↑(exp (-t)) * phase x) (↑(exp (-t)) * phase y) +
        (2 * cost x - log ‖x‖) + (2 * cost y - log ‖y‖) := by
  have hnorm : ‖((exp (-t) : ℂ) * phase x) * conj ((exp (-t) : ℂ) * phase y)‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (norm_radius ht (phase_norm hy)).le).trans_lt (norm_radius ht (phase_norm hx))
  have h := log_contraction hnorm (mul_pos (radial_pos hx) (radial_pos hy))
    ((mul_le_of_le_one_left (radial_pos hy).le (radial_le _)).trans (radial_le _))
  have he : point t x * conj (point t y) = (↑(radial x * radial y) : ℂ) *
      (((exp (-t) : ℂ) * phase x) * conj ((exp (-t) : ℂ) * phase y)) := by
    rw [point_phase t hx, point_phase t hy, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hl (z : ℂ) (hz : z ≠ 0) : log (radial z) = log ‖z‖ - 2 * cost z := by
    rw [radial, log_div (norm_ne_zero_iff.mpr hz) (pow_ne_zero _ (size_pos z).ne'),
      log_pow, cost, Nat.cast_ofNat]
  rw [log_mul (radial_pos hx).ne' (radial_pos hy).ne', hl _ hx, hl _ hy] at h
  rw [kernel, he, kernel]
  linarith

variable {ι J : Type*}

lemma energy_symm (s : Finset ι) (f g : ι → ℂ) : energy s f g = energy s g f := by
  rw [energy, energy, sum_comm]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [kernel, kernel, ← Complex.norm_conj (1 - g x * conj (f y)), map_sub, map_mul, map_one,
    starRingEnd_self_apply, mul_comm]

theorem weighted_energy_nonneg (s : Finset ι) (t : Finset J) (f : J → ι → ℂ) (w : J → ℝ)
    (hf : ∀ i ∈ t, ∀ x ∈ s, ‖f i x‖ < 1) :
    0 ≤ ∑ i ∈ t, ∑ j ∈ t, (w i * w j) * energy s (f i) (f j) := by
  have h := hasSum_sum (s := t) fun i hi ↦ hasSum_sum (s := t) fun j hj ↦
    (energy_series (hf i hi) (hf j hj)).mul_left (w i * w j)
  apply HasSum.nonneg _ h
  intro n
  let z := ∑ i ∈ t, (w i : ℂ) * moment s (f i) n
  have he : 0 ≤ (z * conj z).re / (n : ℝ) := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    positivity
  apply he.trans_eq
  simp only [z, map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum, Complex.re_sum, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.re_ofReal_mul, mul_div_assoc]

/-- Points on the unit circle at common radius `exp (-t)`, so each pair
carries damping `exp (-(2*t))`. The energy is not divided by `s.card`. -/
def circleEnergy (s : Finset ι) (f : ι → ℂ) (t : ℝ) : ℝ :=
  energy s (fun x ↦ (exp (-t) : ℂ) * f x) (fun x ↦ (exp (-t) : ℂ) * f x)

theorem circleEnergy_series {s : Finset ι} {f : ι → ℂ} {t : ℝ} (ht : 0 < t)
    (hf : ∀ x ∈ s, ‖f x‖ = 1) :
    HasSum (fun n : ℕ ↦ ‖moment s f n‖ ^ 2 * exp (- (2 * t * n)) / n)
      (circleEnergy s f t) := by
  have h (x) (hx : x ∈ s) := norm_radius ht (hf x hx)
  convert! energy_series h h using 2 with n
  have hm : moment s (fun x ↦ (exp (-t) : ℂ) * f x) n =
      (exp (-t) : ℂ) ^ n * moment s f n := by
    simp only [moment, mul_pow, mul_sum]
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hm, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _), mul_pow,
    ← exp_nat_mul, ← exp_nat_mul, mul_comm _ (‖moment s f n‖ ^ 2)]
  push_cast
  ring_nf

lemma circleEnergy_nonneg {s : Finset ι} {f : ι → ℂ} {t : ℝ} (ht : 0 < t)
    (hf : ∀ x ∈ s, ‖f x‖ = 1) : 0 ≤ circleEnergy s f t :=
  energy_nonneg fun x hx ↦ norm_radius ht (hf x hx)

end TruthMines.Results.SparseLehmer
