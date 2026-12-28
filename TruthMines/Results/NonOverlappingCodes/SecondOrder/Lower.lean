/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.SecondOrder.Window

/-!
# The matching code construction

The first pass through the renewal estimate bounds the last k
right counts before n. Substituting these into the estimate at n
gives the positive logarithmic correction.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.SecondOrder

open Finset
noncomputable section

variable {q k n : ℕ} {t d : ℝ}

namespace Window

variable (w : Window q n k t d)
include w

private lemma scaled_lower {B : ℕ → ℝ} (f : Segment n (scaled (digit t) t) B d) :
    (1-1/q)*(n+(k:ℝ)) - 58 ≤ (n:ℝ)^2 * B n := by
  let a := 1-1/(q:ℝ)
  have hg (i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
      gap (scaled (digit t) t) t i = -d :=
    early_gap w.t_pos w.t_small w.d_pos w.scale hi (w.large_power hik)
  have gain (m : ℕ) (hm : n-k ≤ m) (hmn : m ≤ n) :
      a*d + d*(∑ i ∈ Icc 1 k, B (m-i)) - 29*d^2 ≤ B m := by
    have := w.room
    have hh := f.right_gain w.t_pos w.t_small w.d_pos (greedy_bounds w.t_pos)
      hg w.small_power (w.negligible hm hmn) (by omega) (by omega) hmn
    unfold a
    linarith only [hh, mul_le_mul_of_nonneg_right w.approx w.d_pos.le]
  have hs : (k:ℝ)*(a*d - 29*d^2) ≤ ∑ i ∈ Icc 1 k, B (n-i) := by
    have hh : ∑ _i ∈ Icc 1 k, (a*d - 29*d^2) ≤ ∑ i ∈ Icc 1 k, B (n-i) := by
      refine sum_le_sum fun i hi => ?_
      have := mem_Icc.mp hi
      have ht : 0 ≤ ∑ j ∈ Icc 1 k, B (n-i-j) := sum_nonneg fun _ _ => f.right _
      linarith only [gain (n-i) (by omega) (by omega), mul_nonneg w.d_pos.le ht]
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at hh
    exact hh
  have hk : (k:ℝ)*d ≤ 1 := by
    have hk' : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by have := w.room; omega)
    exact (mul_le_mul_of_nonneg_right hk' w.d_pos.le).trans w.unit.le
  have ht : a*d + k*a*d^2 - 58*d^2 ≤ B n := by
    linarith only [gain n (by omega) le_rfl, mul_le_mul_of_nonneg_left hs w.d_pos.le,
      mul_le_mul_of_nonneg_right hk (sq_nonneg d)]
  calc
    _ = a*(n:ℝ)*(n*d) + (k*a-58)*(n*d)^2 := by rw [w.unit]; unfold a; ring
    _ = (n:ℝ)^2 * (a*d + k*a*d^2 - 58*d^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (sq_nonneg _)

lemma attained :
    (1-1/q)*(n+(k:ℝ)) - 58 ≤
      (n:ℝ)^2 * maxNonOverlappingCard q n / (q:ℝ)^n * Real.exp 1 := by
  have hn := w.length
  obtain ⟨F,hF⟩ := digits_feasible (by omega : 2 ≤ n+1) (digit t) (first_digit w.t_pos w.t_small)
    (digit_bound w.t_pos (show 1 < q*t by linarith [w.d_pos, w.scale]))
  have hf := as_segment F w.t_pos.le (Nat.lt_succ_self n)
  rw [hF, w.scale, add_sub_cancel_left] at hf
  have hh : (F.r n:ℝ) ≤ maxNonOverlappingCard q n := by
    exact_mod_cast right_attained (by omega) F
  have hq : 0 < (q:ℝ) := by linarith [w.q_large]
  calc
    _ ≤ (n:ℝ)^2 * scaled F.r t n := w.scaled_lower hf
    _ ≤ (n:ℝ)^2 * (maxNonOverlappingCard q n * t^n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (pow_pos w.t_pos _).le) (sq_nonneg _)
    _ = (n:ℝ)^2 * maxNonOverlappingCard q n / (q:ℝ)^n * (q*t)^n := by
      rw [mul_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left w.scale_power (by positivity)

end Window

theorem lower (hq : 2 ≤ q) (hn : 1024 ≤ n) :
    (1-1/q)/Real.exp 1 * (n + alphabetLog q n) - 61 ≤
      (n:ℝ)^2 * maxNonOverlappingCard q n / (q:ℝ)^n := by
  obtain ⟨k,hl,hr,hlo,hhi⟩ := lower_index hq hn
  let d := 1/(n:ℝ)
  let t := (1+d)/(q:ℝ)
  have w : Window q n k t d := ⟨hq,hn,hr,hlo,hhi,by unfold d; field_simp,by unfold t; field_simp⟩
  have ha : 0 ≤ 1-1/(q:ℝ) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) w.q_large
    linarith
  have hh : 1-1/(q:ℝ) ≤ 1 := sub_le_self _ (by positivity)
  have he := Real.exp_pos 1
  apply le_of_mul_le_mul_right _ he
  rw [sub_mul, mul_right_comm _ _ (Real.exp 1), div_mul_cancel₀ _ he.ne']
  linarith only [w.attained, hh, mul_le_mul_of_nonneg_left hl ha, Real.add_one_le_exp 1]

end

end TruthMines.NonOverlappingCodes.SecondOrder
