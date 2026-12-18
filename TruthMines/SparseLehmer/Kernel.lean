module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The logarithmic kernel and radial contraction

Fold each point outside the unit disk into the disk by reflection, then
move it slightly inward. Chordal distances give lower bounds for the
resulting pair factors, which are nonzero even on the diagonal.
-/

@[expose] public noncomputable section

namespace TruthMines.SparseLehmer

open Real
open scoped ComplexConjugate

def size (x : ℂ) : ℝ := max 1 ‖x‖
def cost (x : ℂ) : ℝ := log (size x)
def denom (t : ℝ) (x : ℂ) : ℝ := exp t * size x ^ 2
def point (t : ℝ) (x : ℂ) : ℂ := x / ↑(denom t x)
def phase (x : ℂ) : ℂ := x / ↑‖x‖
def kernel (u v : ℂ) : ℝ := -log ‖1 - u * conj v‖

lemma size_one (x : ℂ) : 1 ≤ size x := le_max_left _ _
lemma size_pos (x : ℂ) : 0 < size x := zero_lt_one.trans_le (size_one _)
lemma norm_le_size (x : ℂ) : ‖x‖ ≤ size x := le_max_right _ _
lemma size_pow (x : ℂ) (n : ℕ) : size (x ^ n) = size x ^ n := by
  unfold size
  rw [norm_pow]
  rcases le_total ‖x‖ 1 with h | h
  · rw [max_eq_left h, max_eq_left (pow_le_one₀ (norm_nonneg _) h), one_pow]
  · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]

lemma cost_pow (x : ℂ) (n : ℕ) : cost (x ^ n) = n * cost x := by
  rw [cost, size_pow, log_pow, cost]

lemma denom_pos (t : ℝ) (x : ℂ) : 0 < denom t x :=
  mul_pos (exp_pos _) (pow_pos (size_pos _) _)

lemma sq_le_denom {t : ℝ} (ht : 0 ≤ t) (x : ℂ) : ‖x‖ ^ 2 ≤ denom t x :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_le_size _) _).trans
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_exp_iff.mpr ht))

lemma one_le_denom {t : ℝ} (ht : 0 ≤ t) (x : ℂ) : 1 ≤ denom t x :=
  one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr ht) (one_le_pow₀ (size_one x))

lemma point_pow (t : ℝ) (x : ℂ) (n : ℕ) :
    point t x ^ n = point (n * t) (x ^ n) := by
  simp only [point, denom, div_pow, size_pow, exp_nat_mul, Complex.ofReal_mul,
    Complex.ofReal_pow, mul_pow]
  rw [pow_right_comm (size x : ℂ) 2 n]

lemma point_norm (t : ℝ) (x : ℂ) : ‖point t x‖ = ‖x‖ / denom t x := by
  rw [point, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (denom_pos _ _)]

lemma point_inside {t : ℝ} (ht : 0 < t) (x : ℂ) : ‖point t x‖ < 1 := by
  rw [point_norm, div_lt_one (denom_pos _ _)]
  calc
    ‖x‖ ≤ size x := norm_le_size _
    _ ≤ size x ^ 2 := le_self_pow₀ (size_one x) (by decide)
    _ < denom t x := lt_mul_of_one_lt_left (pow_pos (size_pos _) _) (one_lt_exp_iff.mpr ht)

lemma phase_norm {x : ℂ} (hx : x ≠ 0) : ‖phase x‖ = 1 := by
  rw [phase, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    div_self (norm_ne_zero_iff.mpr hx)]

lemma kernel_ne {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : 1 - u * conj v ≠ 0 := by
  apply sub_ne_zero.mpr
  have h : ‖u * conj v‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv.le).trans_lt hu
  intro he
  rw [← he, norm_one] at h
  exact lt_irrefl _ h

private lemma chordal_sq (x y : ℂ) {R : ℝ} (hx : ‖x‖ ^ 2 ≤ R) (hy : ‖y‖ ^ 2 ≤ R) :
    R * ‖x - y‖ ^ 2 ≤ ‖(R : ℂ) - x * conj y‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_sub,
    Complex.normSq_ofReal, Complex.normSq_mul, Complex.normSq_conj,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul,
    Complex.conj_re]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

/-- Chordal comparison for two different conjugates, with their own smoothing parameters. -/
theorem kernel_chord {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) {x y : ℂ} (hxy : x ≠ y) :
    kernel (point t x) (point u y) ≤ cost x + cost y + (t + u) / 2 - log ‖x - y‖ := by
  let R := denom t x * denom u y
  have hR : 0 < R := mul_pos (denom_pos _ _) (denom_pos _ _)
  have hc : R * ‖x - y‖ ^ 2 ≤ ‖(R : ℂ) - x * conj y‖ ^ 2 :=
    chordal_sq x y ((sq_le_denom ht x).trans
      (le_mul_of_one_le_right (denom_pos _ _).le (one_le_denom hu _)))
      ((sq_le_denom hu y).trans
        (le_mul_of_one_le_left (denom_pos _ _).le (one_le_denom ht _)))
  have hxy' := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hn := lt_of_lt_of_le (mul_pos hR (pow_pos hxy' 2)) hc
  have hz : ‖(R : ℂ) - x * conj y‖ ≠ 0 :=
    fun h ↦ (by rw [h, zero_pow (by decide)] at hn; exact lt_irrefl _ hn)
  have hl := log_le_log (mul_pos hR (pow_pos hxy' 2)) hc
  rw [log_mul hR.ne' (pow_ne_zero _ hxy'.ne'), log_pow, log_pow] at hl
  have he : 1 - point t x * conj (point u y) = ((R : ℂ) - x * conj y) / (R : ℂ) := by
    rw [sub_div, div_self (Complex.ofReal_ne_zero.mpr hR.ne'), point, point, map_div₀,
      Complex.conj_ofReal, div_mul_div_comm]
    simp [R]
  have hr : log R = t + 2 * cost x + (u + 2 * cost y) := by
    rw [log_mul (denom_pos _ _).ne' (denom_pos _ _).ne']
    simp only [denom, cost, log_mul (exp_pos _).ne' (pow_ne_zero _ (size_pos _).ne'),
      log_exp, log_pow, Nat.cast_ofNat]
  rw [kernel, he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, log_div hz hR.ne']
  norm_num at hl
  linarith

/-- Moving a point towards the origin loses at most the logarithm of the scale. -/
lemma log_contraction {z : ℂ} (hz : ‖z‖ < 1) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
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

end TruthMines.SparseLehmer
