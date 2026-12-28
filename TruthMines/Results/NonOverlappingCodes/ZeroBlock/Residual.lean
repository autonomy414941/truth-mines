/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Root

/-!
# Residual sums and the renewal error
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

variable {k z n i j m r h a b : ℕ} {d t u x y : ℝ}
variable {D : ℕ → ℕ}

/-- Mean length at the chosen scale. -/
def mean (D : ℕ → ℕ) (k : ℕ) (t : ℝ) :=
  ∑ i ∈ Icc 1 k, i * scaled D t i

def beyond (A : ℕ → ℝ) (k j : ℕ) := ∑ i ∈ Icc (j+1) k, rest A i

def err (D : ℕ → ℕ) (k : ℕ) (t : ℝ) (j : ℕ) := mean D k t * renew D t j - 1

variable {A U : ℕ → ℝ}

lemma mean_partial (D : ℕ → ℕ) (j : ℕ) (t : ℝ) :
    1 + ∑ i ∈ Icc 1 j, rest (scaled D t) i =
      mean D j t + ((j:ℝ)+1) * rest (scaled D t) j := by
  induction j with
  | zero => simp [mean]
  | succ j ih =>
    rw [sum_Icc_succ_top (by omega),mean,sum_Icc_succ_top (by omega),rest_step,Nat.cast_succ]
    unfold mean at ih
    linarith

lemma shift_sum (A U : ℕ → ℝ) (j : ℕ) :
    ∑ i ∈ Icc 1 (j+1), rest A (i-1)*U (j+1-i) =
      U j + applySeq (rest A) U j := by
  have he : Icc 1 (j+1) = insert 1 (Icc 2 (j+1)) := by
    ext i
    simp only [mem_Icc,mem_insert]
    omega
  rw [he,sum_insert (by simp), Nat.sub_self,rest_zero,one_mul,Nat.add_sub_cancel]
  congr 1
  symm
  refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · simp only [mem_Icc]; intros; omega
  · intros; omega
  · intro j' hj
    have := mem_Icc.mp hj
    exact ⟨j'-1,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro i _
    rw [Nat.add_sub_cancel,Nat.add_sub_add_right]

lemma renewal_identity (D : ℕ → ℕ) (t : ℝ) (j : ℕ) :
    renew D t j + applySeq (rest (scaled D t)) (renew D t) j = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [renew_step D t (by omega : 1 ≤ j+1),← ih,← shift_sum]
    rw [applySeq,applySeq,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := mem_Icc.mp hi
    have hh := rest_step (scaled D t) (i-1)
    rw [show i-1+1=i by omega] at hh
    rw [hh]
    ring

namespace AtRoot
variable (f : AtRoot D k t y)
include f

lemma mean_eq (hj : j ≤ k) :
    mean D k t = 1 + ∑ i ∈ Icc 1 j, rest (scaled D t) i + beyond (scaled D t) k j := by
  have he := mean_partial D k t
  rw [f.unit,mul_zero,add_zero] at he
  rw [← he,beyond,add_assoc]
  have hu := rest_diff (rest (scaled D t)) hj
  unfold rest at hu
  unfold rest
  linarith only [hu]

lemma error_identity (hj : j ≤ k) :
    err D k t j + applySeq (rest (scaled D t)) (err D k t) j = beyond (scaled D t) k j := by
  have he := congrArg (fun x => mean D k t*x) (renewal_identity D t j)
  rw [mul_add,mul_one,applySeq,mul_sum] at he
  rw [applySeq]
  unfold err
  simp_rw [mul_sub,mul_one,mul_left_comm _ (mean D k t)]
  rw [sum_sub_distrib]
  linarith only [he,f.mean_eq hj]

lemma error_step (hj : j+1 ≤ k) :
    err D k t (j+1) = beyond (scaled D t) k (j+1) - t*beyond (scaled D t) k j +
      ∑ i ∈ Icc 1 (j+1), (t*rest (scaled D t) (i-1)-rest (scaled D t) i)*err D k t (j+1-i) := by
  have he := f.error_identity (by omega : j ≤ k)
  rw [← shift_sum] at he
  simp_rw [sub_mul,mul_assoc t]
  rw [sum_sub_distrib,← mul_sum,he]
  have hu := f.error_identity hj
  rw [applySeq] at hu
  linarith only [hu]
end AtRoot

end

end TruthMines.NonOverlappingCodes.ZeroBlock
