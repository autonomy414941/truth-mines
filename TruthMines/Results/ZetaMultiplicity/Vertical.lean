module

public import TruthMines.Results.ZetaMultiplicity.Fejer
import all TruthMines.Results.ZetaMultiplicity.Fejer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Fejér sums on a vertical line

On the circle of reciprocals of points of real part one, the triangular
sum is nonnegative without any additive correction. Its average over the
first M lengths controls the tails at all lengths. Two units to the right,
the leading term is instead a Poisson kernel.
-/

@[expose] public noncomputable section

open Complex Finset

namespace TruthMines.ZetaMultiplicity

/-- Poisson kernel without the factor of π. -/
def poisson (a y : ℝ) : ℝ := a / (a^2 + y^2)

variable {z : ℂ} {N M : ℕ}

private lemma vertical_geom (hz : z ≠ 0) (hd : z - 1 ≠ 0) (n : ℕ) :
    z⁻¹ * ∑ i ∈ range n, (z⁻¹) ^ i = (1 - (z⁻¹)^n) / (z - 1) := by
  rw [eq_div_iff hd, mul_comm z⁻¹, mul_assoc,
    show z⁻¹ * (z - 1) = -(z⁻¹ - 1) by field_simp; ring, mul_neg, geom_sum_mul]
  ring

private lemma closed_form (hz : z ≠ 0) (hd : z - 1 ≠ 0) (N : ℕ) :
    fejer N z⁻¹ = ((N : ℂ) / (z - 1) - (1 - (z⁻¹)^N) / (z - 1)^2).re := by
  induction N with
  | zero => simp [fejer]
  | succ N ih =>
    rw [fejer_succ, ih, vertical_geom hz hd, ← add_re]
    congr 1
    push_cast
    rw [pow_succ]
    field_simp
    ring_nf
    rw [mul_inv_cancel₀ hz]
    ring

private lemma inverse_le (hz : 1 ≤ z.re) : ‖z⁻¹‖ ≤ 1 := by
  have h := hz.trans (re_le_norm z)
  rwa [norm_inv, inv_le_one₀ (by linarith)]

private lemma numerator (hz : 1 ≤ z.re) (N : ℕ) : ‖1 - (z⁻¹)^N‖ ≤ 2 := by
  have h := pow_le_one₀ (norm_nonneg _) (inverse_le hz) (n := N)
  refine (norm_sub_le ..).trans ?_
  rw [norm_one, norm_pow]
  linarith

private lemma vertical (hz : z.re = 1) (N : ℕ) :
    z.im^2 * fejer N z⁻¹ = 1 - ((z⁻¹)^N).re := by
  by_cases hi : z.im = 0
  · have he : z = 1 := by apply Complex.ext <;> simp [hz, hi]
    simp [he]
  have h : z ≠ 0 := by rintro rfl; simp at hz
  have hd : z - 1 ≠ 0 := by intro e; rw [sub_eq_zero.mp e] at hi; simp at hi
  have he : (z - 1)^2 = -((z.im^2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [sq, hz]
  rw [closed_form h hd, sub_re, he, div_neg, neg_re, div_ofReal_re, div_re]
  simp only [natCast_re, natCast_im, sub_re, hz, one_re, sub_self, mul_zero, zero_mul,
    add_zero, zero_div, zero_sub, neg_neg]
  field_simp

theorem fejer_vertical_nonneg (hz : z.re = 1) (N : ℕ) : 0 ≤ fejer N z⁻¹ := by
  by_cases hi : z.im = 0
  · have he : z = 1 := by apply Complex.ext <;> simp [hz, hi]
    have h := fejer_near (N := N) (inverse_le hz.ge) (by simp [he])
    exact (by positivity : 0 ≤ (N : ℝ)^2 / 4).trans h
  have h := re_le_norm ((z⁻¹)^N)
  rw [norm_pow] at h
  have hu := h.trans (pow_le_one₀ (norm_nonneg _) (inverse_le hz.ge))
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero hi)
  rw [vertical hz]
  exact sub_nonneg.mpr hu

theorem fejer_vertical_upper (hz : z.re = 1) (N : ℕ) : fejer N z⁻¹ ≤ (N : ℝ)^2 := by
  rw [fejer]
  calc
    _ ≤ ∑ _i ∈ range N, (N : ℝ) := by
      refine sum_le_sum fun i hi => ?_
      have hn : (i : ℝ) ≤ N := by exact_mod_cast (mem_range.mp hi).le
      refine (mul_le_of_le_one_right (sub_nonneg.mpr hn) ?_).trans (sub_le_self _ (Nat.cast_nonneg _))
      refine (re_le_norm _).trans ?_
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (inverse_le hz.ge)
    _ = _ := by simp [sq]

/-- Outside a window of radius 4/M the average of shorter sums majorizes
one fourth of the long sum. No hypothesis on their relative lengths is needed. -/
theorem fejer_vertical_tail (hz : z.re = 1) (h : 4 ≤ M * |z.im|) (N : ℕ) :
    M * fejer N z⁻¹ ≤ 4 * ∑ j ∈ range M, fejer (j+1) z⁻¹ := by
  have hi : z.im ≠ 0 := by intro e; rw [e, abs_zero, mul_zero] at h; norm_num at h
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  have hd : z - 1 ≠ 0 := by intro e; rw [sub_eq_zero.mp e] at hi; simp at hi
  have hb : (∑ j ∈ range M, ((z⁻¹)^(j+1)).re) ≤ (M : ℝ)/2 := by
    simp_rw [pow_succ']
    rw [← re_sum, ← mul_sum, vertical_geom hn hd]
    refine (re_le_norm _).trans ?_
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hd)]
    have hl := abs_im_le_norm (z-1)
    rw [sub_im, one_im, sub_zero] at hl
    linarith [numerator hz.ge M, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg M : 0 ≤ (M : ℝ))]
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hi)
  rw [mul_left_comm, vertical hz, mul_left_comm _ (4 : ℝ), mul_sum]
  simp_rw [vertical hz]
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have hu := (re_le_norm _).trans (numerator hz.ge N)
  rw [sub_re, one_re] at hu
  linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg M : 0 ≤ (M : ℝ))]

theorem fejer_shift_error (hz : z.re = 3) (N : ℕ) :
    |fejer N z⁻¹ - N * poisson 2 z.im| ≤ poisson 2 z.im := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  have hd : z - 1 ≠ 0 := by intro h; rw [sub_eq_zero.mp h] at hz; norm_num at hz
  have hr : (z-1).re = 2 := by rw [sub_re, hz, one_re]; norm_num
  have hs : normSq (z-1) = 2^2 + z.im^2 := by
    rw [normSq_apply, hr, sub_im, one_im, sub_zero, sq, sq]
  have he : ((N : ℂ) / (z-1)).re = N * poisson 2 z.im := by
    rw [div_re, hr, hs, natCast_re, natCast_im, poisson]
    ring
  rw [closed_form hn hd, sub_re, he, sub_right_comm, sub_self, zero_sub, abs_neg]
  refine (abs_re_le_norm _).trans ?_
  rw [norm_div, norm_pow, ← normSq_eq_norm_sq, hs, poisson]
  exact div_le_div_of_nonneg_right (numerator (by linarith) N) (by positivity)

end TruthMines.ZetaMultiplicity
