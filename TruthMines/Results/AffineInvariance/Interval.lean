module

public import TruthMines.Results.AffineInvariance.Fourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Phase separation by a whole interval of translations -/

@[expose] public section

namespace TruthMines.Results.AffineInvariance

open Finset ZMod Real
open scoped Classical ComplexConjugate

variable {p B : ℕ} [Fact p.Prime]

/-- Absolute value of the centered integer representative. -/
def size (r : ZMod p) : ℕ := r.valMinAbs.natAbs

lemma size_le (r : ZMod p) : 2 * size r ≤ p := by
  have := natAbs_valMinAbs_le r
  unfold size
  omega

lemma size_ne {r : ZMod p} (hr : r ≠ 0) : size r ≠ 0 := by
  simp [size, valMinAbs_eq_zero, hr]

lemma chord (r : ZMod p) :
    4 * (size r : ℝ) / p ≤ ‖stdAddChar r - 1‖ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let u : ℝ := π * (r.valMinAbs : ℝ) / p
  have hu : |u| = π * (size r : ℝ) / p := by
    have hs : (size r : ℝ) = |(r.valMinAbs : ℝ)| := by
      unfold size
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [hs, show u = _ from rfl, abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hp]
  have hu' : |u| ≤ π / 2 := by
    rw [hu, div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 2)]
    have hs : 2 * (size r : ℝ) ≤ p := by exact_mod_cast size_le r
    nlinarith [mul_le_mul_of_nonneg_left hs pi_pos.le]
  have he : stdAddChar r = Complex.exp (Complex.I * ((2 * u : ℝ) : ℂ)) := by
    rw [← coe_valMinAbs r, stdAddChar_coe]
    unfold u
    push_cast
    congr 1
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs : sin |u| ≤ |sin u| := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
      exact le_abs_self _
    · rw [abs_of_nonpos h, sin_neg]
      exact neg_le_abs _
  calc
    _ = 2 * (2 / π * |u|) := by
      rw [hu]
      field_simp [pi_ne_zero]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.mul_le_sin (abs_nonneg _) hu').trans hs)
      (by norm_num)

/-- A geometric series of length 2B has modulus at most B outside the
centered interval of radius p/(2B). -/
lemma geometric_bound (r : ZMod p) (hr : p ≤ 2 * B * size r) :
    ‖∑ j ∈ range (2 * B), stdAddChar r ^ j‖ ≤ (B : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc : 2 ≤ B * ‖stdAddChar r - 1‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (chord r) (Nat.cast_nonneg B))
    rw [← mul_div_assoc, le_div_iff₀ hp]
    have hr' : (p : ℝ) ≤ 2 * B * size r := by exact_mod_cast hr
    linarith
  have hz : 0 < ‖stdAddChar r - 1‖ := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) B) h]
  apply le_of_mul_le_mul_right _ hz
  rw [← norm_mul, geom_sum_mul]
  exact (norm_sub_le _ _).trans (by simpa [AddChar.norm_apply, one_add_one_eq_two] using hc)

lemma phase_sum (r : ZMod p) (hr : p ≤ 2 * B * size r) :
    ((2 * B : ℕ) : ℝ) ≤ ∑ j ∈ range (2 * B), ‖stdAddChar (-(j : ZMod p) * r) - 1‖ ^ 2 := by
  have hs (j : ℕ) : ‖stdAddChar (-(j : ZMod p) * r) - 1‖ ^ 2 =
      2 * (1 - (stdAddChar r ^ j).re) := by
    rw [neg_mul, AddChar.map_neg_eq_conj, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow,
      Complex.norm_sub_one_sq_eq_of_norm_eq_one, Complex.conj_re]
    simp [AddChar.norm_apply]
  simp only [hs, ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
    ← Complex.re_sum]
  have he := (Complex.re_le_norm _).trans (geometric_bound r hr)
  push_cast
  linarith

end TruthMines.Results.AffineInvariance
