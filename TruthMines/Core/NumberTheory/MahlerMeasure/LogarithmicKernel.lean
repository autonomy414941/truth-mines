module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The logarithmic kernel and radial contraction

Fold each complex number outside the unit disk into the disk by reflection,
then contract slightly inward. Chordal distances bound off-diagonal pair
factors from above, while the Taylor expansion of `-log (1 - z)` yields
positivity and moment series for finite logarithmic energies.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.MahlerMeasure.LogKernel

open Real Finset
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

private lemma denom_pos (t : ℝ) (x : ℂ) : 0 < denom t x :=
  mul_pos (exp_pos _) (pow_pos (size_pos _) _)

private lemma sq_le_denom {t : ℝ} (ht : 0 ≤ t) (x : ℂ) : ‖x‖ ^ 2 ≤ denom t x :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_le_size _) _).trans
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_exp_iff.mpr ht))

private lemma one_le_denom {t : ℝ} (ht : 0 ≤ t) (x : ℂ) : 1 ≤ denom t x :=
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

private lemma chordal_sq (x y : ℂ) {R : ℝ} (hx : ‖x‖ ^ 2 ≤ R) (hy : ‖y‖ ^ 2 ≤ R) :
    R * ‖x - y‖ ^ 2 ≤ ‖(R : ℂ) - x * conj y‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_sub,
    Complex.normSq_ofReal, Complex.normSq_mul, Complex.normSq_conj,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul,
    Complex.conj_re]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

/-- Chordal comparison for two distinct points, with independent smoothing parameters. -/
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

/-- Uniform upper bound for the smoothed logarithmic kernel at displacement `1 / D`. -/
lemma kernel_bound {D : ℝ} (hd : 0 < D) (x y : ℂ) :
    kernel (point (1 / D) x) (point (1 / D) y) ≤ log (D + 1) := by
  let z := point (1 / D) x
  have ht : 0 < 1 / D := by positivity
  have hu : ‖z‖ ≤ 1 / (1 + 1 / D) := by
    rw [show z = point _ _ from rfl, point_norm, div_le_div_iff₀ (denom_pos _ _) (by positivity)]
    rw [one_mul, mul_comm, denom]
    exact mul_le_mul (by linarith [add_one_le_exp (1 / D)])
      ((norm_le_size x).trans (le_self_pow₀ (size_one x) (by decide)))
      (norm_nonneg _) (exp_pos _).le
  have he : 1 / (D + 1) = 1 - 1 / (1 + 1 / D) := by field_simp; ring
  have hdist : 1 / (D + 1) ≤ ‖1 - z * conj (point (1 / D) y)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (z * conj (point (1 / D) y))
    rw [norm_one, norm_mul, Complex.norm_conj] at h
    rw [he]
    exact le_trans (sub_le_sub_left ((mul_le_of_le_one_right (norm_nonneg z)
      (point_inside ht y).le).trans hu) _) h
  have hh := log_le_log (by positivity) hdist
  rw [one_div, log_inv] at hh
  exact neg_le.mp hh

lemma kernel_self {D : ℝ} (hd : 0 < D) (x : ℂ) :
    kernel (point (1 / D) x) (point (1 / D) x) ≤ log (D + 1) :=
  kernel_bound hd x x

variable {ι : Type*}

def energy (s : Finset ι) (f g : ι → ℂ) : ℝ :=
  ∑ x ∈ s, ∑ y ∈ s, kernel (f x) (g y)

def moment (s : Finset ι) (f : ι → ℂ) (n : ℕ) : ℂ :=
  ∑ x ∈ s, f x ^ n

private lemma kernel_series {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    HasSum (fun n : ℕ ↦ (u ^ n * conj (v ^ n)).re / n) (kernel u v) := by
  have hw : ‖u * conj v‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv.le).trans_lt hu
  simpa only [kernel, mul_pow, map_pow, Complex.div_natCast_re, Complex.neg_re, Complex.log_re]
    using Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hw)

theorem energy_series {s : Finset ι} {f g : ι → ℂ}
    (hf : ∀ x ∈ s, ‖f x‖ < 1) (hg : ∀ y ∈ s, ‖g y‖ < 1) :
    HasSum (fun n : ℕ ↦ (moment s f n * conj (moment s g n)).re / n) (energy s f g) := by
  have h := hasSum_sum (s := s) fun x hx ↦ hasSum_sum (s := s) fun y hy ↦
    kernel_series (hf x hx) (hg y hy)
  convert! h using 2 with n
  simp only [moment, map_sum, sum_mul, mul_sum, Complex.re_sum, sum_div]
  rw [sum_comm]

lemma energy_nonneg {s : Finset ι} {f : ι → ℂ} (hf : ∀ x ∈ s, ‖f x‖ < 1) :
    0 ≤ energy s f f := by
  apply HasSum.nonneg _ (energy_series hf hf)
  intro n
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  positivity

end TruthMines.Core.NumberTheory.MahlerMeasure.LogKernel
