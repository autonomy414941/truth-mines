/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Precision
public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Variation

/-!
# An exact formula for adding allowed lengths
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

variable {k z n i j m r h a b : ℕ} {d t u x y s c g : ℝ}
variable {D : ℕ → ℕ}

def increase (D : ℕ → ℕ) (z : ℕ) (t : ℝ) (i : ℕ) :=
  scaled D t i - kernel z t i

theorem inserted (D : ℕ → ℕ) (z : ℕ) (ht : 0 ≤ t) (j : ℕ) :
    renew D t j = v z t j + applySeq (increase D z t) (solve z t (renew D t)) j := by
  let A := increase D z t
  let W := solve z t (renew D t)
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases Nat.eq_zero_or_pos j with hj|hj
    · simp [hj]
    have he : applySeq A W j = applySeq A (renew D t) j +
        applySeq (kernel z t) (applySeq A W) j := by
      rw [interchange (kernel z t) A,applySeq,applySeq,applySeq,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_add]
      exact congrArg (A i * ·) (solve_eq z ht (renew D t) (j-i))
    change _ = _ + applySeq A W j
    rw [renew_step D t hj,v_step z ht hj,he]
    rw [applySeq,applySeq,applySeq,applySeq,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := mem_Icc.mp hi
    have hh := ih (j-i) (by omega)
    change renew D t (j-i) = v z t (j-i) + applySeq A W (j-i) at hh
    change scaled D t i * renew D t (j-i) = _
    have ha : A i = scaled D t i - kernel z t i := rfl
    rw [ha]
    linarith only [congrArg (fun x => kernel z t i*x) hh]

lemma compare_solve (D : ℕ → ℕ) (z : ℕ) (ht : 0 ≤ t)
    (h : ∀ i, i ≤ j → x * renew D t i ≤ y * v z t i) :
    x*solve z t (renew D t) j ≤ y*solve z t (v z t) j := by
  rw [solve,solve,mul_add,mul_add,← mul_assoc,← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right (h _ (Nat.zero_le _)) (scaled_nonneg _ ht _)) ?_
  rw [applySeq,applySeq,mul_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _ (mem_Icc.mp hi).2) (scaled_nonneg _ ht _)

end

end TruthMines.NonOverlappingCodes.ZeroBlock
