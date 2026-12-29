/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Decay

/-!
# Uniform exponential error for the renewal count
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

variable {k z n i j m r h a b : ℕ} {d t u x y : ℝ}
variable {D : ℕ → ℕ}

private lemma convolution_bound {A E : ℕ → ℝ}
    (hA : ∀ i, 1 ≤ i → i ≤ j → |A i| ≤ 1/100*(18/25:ℝ)^i)
    (hE : ∀ i, i < j → |E i| ≤ 20*(4/5:ℝ)^i) :
    |applySeq A E j| ≤ 2*(4/5:ℝ)^j := by
  have hh : (∑ i ∈ Icc 1 j, (9/10:ℝ)^i) ≤ 10 := by
    linarith only [geom_sum (9/10) j,show 0 ≤ (9/10:ℝ)^(j+1) by positivity]
  calc
    _ ≤ ∑ i ∈ Icc 1 j, |A i*E (j-i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Icc 1 j, (9/10:ℝ)^i * (1/5*(4/5:ℝ)^j) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      rw [abs_mul]
      refine (mul_le_mul (hA i hl hu) (hE _ (by omega)) (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [show (18/25:ℝ)=(9/10)*(4/5) by norm_num,mul_pow]
      conv_rhs => rw [← Nat.add_sub_of_le hu, pow_add]
      ring
    _ ≤ _ := by
      rw [← sum_mul]
      linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (4/5:ℝ)^j by positivity)]

namespace AtRoot
variable (f : AtRoot D k t y) (hy : y ≤ 1/10^6)
include f hy

lemma mean_bounds : 1 ≤ mean D k t ∧ mean D k t ≤ 5 := by
  have he := f.mean_eq (Nat.zero_le k)
  simp only [Icc_eq_empty_of_lt (by decide : (0:ℕ)<1),sum_empty,add_zero] at he
  have hh := f.beyond_upper hy (Nat.zero_le k)
  rw [pow_zero,mul_one] at hh
  constructor <;> linarith

theorem plateau (hj : j ≤ k) :
    |mean D k t * renew D t j - 1| ≤ 20*(4/5:ℝ)^j := by
  change |err D k t j| ≤ _
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [err,renew_zero,mul_one,pow_zero,abs_le]
      constructor <;> linarith [f.mean_bounds hy]
    | succ j =>
      have hh := convolution_bound (A := fun i =>
        t*rest (scaled D t) (i-1)-rest (scaled D t) i) (E := err D k t) (j := j+1)
        (fun i hl hu => f.coeff_small hy hl (hu.trans hj)) (fun i hi => ih i hi (by omega))
      have h := f.beyond_upper hy hj
      have h' := f.beyond_upper hy (show j ≤ k by omega)
      have hs := mul_le_mul_of_nonneg_left h'.2 f.t_pos.le
      rw [mul_left_comm,← pow_succ'] at hs
      have ht := pow_le_pow_left₀ f.t_pos.le (show t ≤ 4/5 by linarith [f.small_t hy]) (j+1)
      rw [error_step f hj,abs_le]
      rw [applySeq,abs_le] at hh
      constructor <;> linarith only [h,hh,hs,ht,mul_nonneg f.t_pos.le h'.1,pow_nonneg f.t_pos.le (j+1)]

end AtRoot

end

end TruthMines.NonOverlappingCodes.ZeroBlock
