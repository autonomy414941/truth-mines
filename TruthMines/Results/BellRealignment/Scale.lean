module

public import TruthMines.Results.BellRealignment.Tensor
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Choosing the cutoff

The cutoff can grow linearly in the number of copies. Choosing a large
enough slope absorbs both the growth of the two dimensions and arbitrary
exponential loss. The remaining fourth power loses to any exponential gain.
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.BellRealignment
open Real Filter

private lemma tail {d b c : ℝ} (hd : 0 ≤ d) (hdc : d ≤ exp c)
    (hbc : 96 * exp (1/2) ≤ b * exp c) {n : ℕ} (hn : 1 ≤ n) :
    (2 * (n * c) + d^n) * error (2 * (n * c)) ≤ b^n / 16 := by
  have hd' : d^n ≤ exp (n*c) := by
    rw [exp_nat_mul]; exact pow_le_pow_left₀ hd hdc _
  have hx : 2 * (n * c) + d^n ≤ 3 * exp (n*c) := by
    linarith [add_one_le_exp (n*c)]
  have he : 96 * exp (1/2) ≤ b^n * exp (n*c) := by
    rw [exp_nat_mul, ← mul_pow]
    have h1 : 1 ≤ 96 * exp (1/2) := by linarith [one_le_exp (by norm_num : (0:ℝ) ≤ 1/2)]
    exact hbc.trans (by simpa using pow_le_pow_right₀ (h1.trans hbc) hn)
  calc
    _ ≤ (3 * exp (n*c)) * error (2 * (n*c)) :=
      mul_le_mul_of_nonneg_right hx (error_nonneg _)
    _ = 6 * exp (1/2) / exp (n*c) := by
      unfold error
      rw [exp_sub, two_mul ((n:ℝ)*c), exp_add]
      field_simp
      ring
    _ ≤ _ := (div_le_iff₀ (exp_pos _)).mpr (by linarith)

private lemma growth {s r : ℝ} (hs : 0 < s) (hr : s < r) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, 7 * (2 * (n * c))^4 * s^n < r^n := by
  have hp := (one_lt_div hs).mpr hr
  have hl := (tendsto_pow_const_div_const_pow_of_one_lt 4 hp).const_mul (7 * (2*c)^4)
  filter_upwards [hl.eventually_lt_const (show 7*(2*c)^4 * 0 < 1 by simp)] with n hn
  have hpos : 0 < (r/s)^n := pow_pos (zero_lt_one.trans hp) _
  rw [← mul_div_assoc, div_lt_iff₀ hpos, one_mul, div_pow, lt_div_iff₀ (pow_pos hs _)] at hn
  linarith

theorem scales (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {s r : ℝ} (hs : 0 < s) (hr : s < r) :
    ∀ᶠ n : ℕ in atTop, ∃ t δ : ℝ, 1 ≤ t ∧ 0 ≤ δ ∧ δ ≤ 1 ∧
      (t + Fintype.card (Words A n)) * error t ≤ δ ∧
      (t + Fintype.card (Words B n)) * error t ≤ δ ∧
      3 * t^2 * δ < weight (Words A n) * weight (Words B n) *
        (r^n - 4 * t^4 * s^n) := by
  let a := (Fintype.card A : ℝ)
  let d := (Fintype.card B : ℝ)
  let b := min 1 (s / (a * d))
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 < d := by unfold d; positivity
  have hb : 0 < b := by unfold b; positivity
  let c := max (max a d) (max 1 (96 * exp (1/2) / b))
  have hc : 1 ≤ c := le_trans (le_max_left ..) (le_max_right ..)
  have he : c ≤ exp c := by linarith [add_one_le_exp c]
  have hae : a ≤ exp c := le_trans (le_trans (le_max_left ..) (le_max_left ..)) he
  have hde : d ≤ exp c := le_trans (le_trans (le_max_right ..) (le_max_left ..)) he
  have hbe : 96 * exp (1/2) ≤ b * exp c := by
    rw [mul_comm b, ← div_le_iff₀ hb]
    exact le_trans (le_trans (le_max_right ..) (le_max_right ..)) he
  filter_upwards [growth hs hr c, eventually_ge_atTop 1] with n hn hn'
  let t := 2 * (n*c)
  let w := weight (Words A n) * weight (Words B n)
  have ht : 1 ≤ t := by
    have := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hn' : 1 ≤ (n:ℝ)) hc
    unfold t; linarith
  have hw : w = 1 / (16 * (a*d)^n) := by
    simp only [w, weight, Words, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, a, d, mul_pow]
    ring
  have hw' : 0 < w := by rw [hw]; positivity
  have hδ : b^n / 16 ≤ w * s^n := by
    refine (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hb.le (min_le_right 1 (s/(a*d))) n) (by norm_num : (0:ℝ) ≤ 16)).trans ?_
    rw [hw, div_pow]; exact le_of_eq (by ring)
  refine ⟨t, b^n / 16, ht, by positivity, ?_, ?_, ?_, ?_⟩
  · have hh := pow_le_one₀ hb.le (show b ≤ 1 from min_le_left ..) (n := n)
    linarith
  · simpa only [Words, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using
      tail ha.le hae hbe hn'
  · simpa only [Words, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using
      tail hd.le hde hbe hn'
  · have hh := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide : 2 ≤ 4))
      (pow_pos hs n).le
    have hh' : 3 * t^2 * s^n < r^n - 4 * t^4 * s^n := by
      change 7 * t^4 * s^n < r^n at hn
      linarith
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ 3 * t^2)) ?_
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left hh' hw'

end TruthMines.Results.BellRealignment
