module

public import TruthMines.Results.UniformCantor.Signs
public import Mathlib.Algebra.Order.Round

/-!
# Second and fourth moments of rounded linear forms
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UniformCantor

open scoped Classical
open Finset

variable {ι : Type*} [Fintype ι]

theorem moments (q : ℕ) (s : Finset ι) (a : ι → ℝ) :
    (∑ x : Words ι q, lin s a x ^ 2) ≤ Fintype.card (Words ι q) * ((q:ℝ)^2 * weight s a) ∧
    (∑ x : Words ι q, lin s a x ^ 4) ≤ Fintype.card (Words ι q) * (3*(q:ℝ)^4 * weight s a ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp [lin,weight]
  | @insert i s hi ih =>
    let t := (q:ℝ)^2 * a i ^ 2
    have ht : 0 ≤ t := by unfold t; positivity
    have he : weight (insert i s) a = a i ^ 2 + weight s a := sum_insert hi
    constructor
    · have h := summing_pairs (flipAt i q) (fun x => lin (insert i s) a x ^ 2)
        (fun x => t + lin s a x ^ 2) (by
          intro x
          rw [flip_insert hi,lin,sum_insert hi,← lin]
          have hu : (a i * value (x i))^2 ≤ t := term_sq _ _
          linarith only [hu])
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h
      rw [he]; unfold t at h
      linarith only [h,ih.1]
    · have h := summing_pairs (flipAt i q) (fun x => lin (insert i s) a x ^ 4)
        (fun x => 3*t^2 + 6*t*lin s a x^2 + lin s a x^4) (by
          intro x
          rw [flip_insert hi,lin,sum_insert hi,← lin]
          have hu : (a i * value (x i))^2 ≤ t := term_sq _ _
          linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (lin s a x)),
            pow_le_pow_left₀ (sq_nonneg _) hu 2,sq_nonneg t])
      rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
      have hh := mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ 6*t by positivity)
      rw [he]
      unfold t at h hh
      linarith only [h,hh,ih.2]

theorem round_close {x y : ℝ} (h : round x = round y) : |x-y| < 1 := by
  obtain ⟨hl,hu⟩ := round_eq_iff.mp h
  obtain ⟨hl',hu'⟩ := round_eq_iff.mp (rfl : round y = round y)
  rw [abs_lt]
  constructor <;> linarith

private theorem round_le (x : ℝ) : |(round x:ℝ)| ≤ 2*|x| := by
  by_cases h : round x = 0
  · simp [h]
  have hl : 1 ≤ |(round x:ℝ)| := by exact_mod_cast Int.one_le_abs h
  have he := abs_add_le (x - (round x:ℝ)) (-x)
  rw [show x - (round x:ℝ) + -x = -(round x:ℝ) by ring,abs_neg,abs_neg] at he
  linarith [abs_sub_round x]

theorem round_high (x : ℝ) {k : ℝ} (hk : 0 < k) :
    |(round x:ℝ)| / k ≤ 1 + x^2 / k^2 := by
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right (round_le x) hk.le,
    sq_nonneg (k-|x|),sq_abs x]

theorem round_low (x : ℝ) : |(round x:ℝ)| ≤ 16*x^4 := by
  by_cases h : round x = 0
  · simp [h]; positivity
  have hl : 1 ≤ |(round x:ℝ)| := by exact_mod_cast Int.one_le_abs h
  have he := pow_le_pow_left₀ (abs_nonneg _) (round_le x) 4
  rw [mul_pow,(by decide : Even 4).pow_abs x] at he
  linarith only [he,le_self_pow₀ hl (by decide : (4:ℕ) ≠ 0)]

end TruthMines.Results.UniformCantor
