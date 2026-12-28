module

public import TruthMines.Results.ZetaMultiplicity.JetSeries
import Mathlib.Tactic.Linarith

/-! # Exponential majorants for the sampling coefficients

The unscaled exponential bounds the square sum below the cutoff.
A rescaling by four gives a summable majorant for the tail.
-/

@[expose] public noncomputable section

open Finset Real

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K] {N m : ℕ}

theorem mass_sum {x : ℝ} (hx : 1 < x) :
    HasSum (fun m => mangoldt K m * exp (-x * log m)) (mass K x) := by
  have h := Complex.hasSum_re (jet_series K (s := x) hx 0)
  rw [mass, inv_log K (s := x) hx]
  simp only [jet, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    iteratedDeriv_zero] at h
  apply h.congr_fun
  intro m
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_one]

theorem mass_nonneg {x : ℝ} (hx : 1 < x) : 0 ≤ mass K x := by
  rw [← (mass_sum K hx).tsum_eq]
  exact tsum_nonneg fun m => mul_nonneg (mangoldt_nonneg K m) (exp_pos _).le

theorem taper_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ taper N x := by
  refine sum_nonneg fun n hn => mul_nonneg (sub_nonneg.mpr ?_) (by positivity)
  exact_mod_cast (mem_range.mp hn).le

theorem taper_le {x : ℝ} (hx : 0 ≤ x) : taper N x ≤ N * exp x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hx N) (Nat.cast_nonneg N))
  rw [mul_sum]
  exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (by simp) (by positivity)

theorem taper_tilt {x : ℝ} (hx : 0 ≤ x) : taper N x ≤ 4^N * (N * exp (x/4)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (taper_le (N := N) (show 0 ≤ x/4 by positivity))
    (by positivity))
  rw [taper, taper, mul_sum]
  refine sum_le_sum fun n hn => ?_
  have h : (0 : ℝ) ≤ (N : ℝ) - n := sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hn).le)
  calc
    _ = 4^n * ((N - (n : ℝ)) * ((x/4)^n / n.factorial)) := by
      rw [div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (mem_range.mp hn).le)
      (by positivity)

private lemma one_sub_nonneg (m : ℕ) : 0 ≤ 1 - exp (-2 * log m) := by
  rw [sub_nonneg, exp_le_one_iff]
  nlinarith [log_natCast_nonneg m]

theorem sampleCoeff_nonneg : 0 ≤ sampleCoeff K N m := by
  unfold sampleCoeff
  exact mul_nonneg (mul_nonneg (mul_nonneg (mangoldt_nonneg K m)
    (one_sub_nonneg m)) (exp_pos _).le) (taper_nonneg (log_natCast_nonneg _))

private lemma coeff_of_taper {B : ℝ} (h : taper N (log m) ≤ B) :
    sampleCoeff K N m ≤ mangoldt K m * exp (-(3/2) * log m) * B := by
  have hm := mangoldt_nonneg K m
  have ht := taper_nonneg (N := N) (log_natCast_nonneg m)
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hm (sub_le_self _ (exp_pos _).le)) (exp_pos _).le)
    h ht (by positivity)

theorem sampleCoeff_le :
    sampleCoeff K N m ≤ N * mangoldt K m * exp (-(1/2) * log m) := by
  apply (coeff_of_taper K (taper_le (log_natCast_nonneg m))).trans_eq
  rw [show -(1/2) * log m = -(3/2) * log m + log m by ring, exp_add]
  ring

theorem sampleCoeff_tail (h : 32 * (N : ℝ) ≤ log m) :
    sampleCoeff K N m ≤ N * (mangoldt K m * exp (-(9/8) * log m)) := by
  have hm := mangoldt_nonneg K m
  have hd : (4 : ℝ)^N ≤ exp (log m / 8) := by
    rw [← exp_log (by norm_num : (0:ℝ) < 4), ← exp_nat_mul]
    exact exp_le_exp.mpr (by nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)])
  apply (coeff_of_taper K (taper_tilt (log_natCast_nonneg m))).trans
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity))
    (by positivity)).trans_eq ?_
  rw [show -(9/8) * log m = -(3/2) * log m + (log m / 8 + log m / 4) by ring,
    exp_add, exp_add]
  ring

end TruthMines.ZetaMultiplicity
