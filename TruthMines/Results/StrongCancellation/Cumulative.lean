module

public import TruthMines.Results.StrongCancellation.Interval

/-!
# Summing the interval inequality

The probability of a letter below the fixed one is the left
endpoint of its cumulative interval. Endpoint differences
telescope, even for letters of probability zero.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.StrongCancellation

open Finset Real
open scoped Classical
open TruthMines.Core.InformationTheory

variable {m : ℕ} (p : Law (Fin m))

def cdf (k : ℕ) := ∑ x with x.val < k, p.w x

theorem cdf_nonneg (k : ℕ) : 0 ≤ cdf p k :=
  sum_nonneg fun x _ ↦ p.nonneg x

theorem cdf_le (k : ℕ) : cdf p k ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ ↦ p.nonneg x)).trans_eq p.total

@[simp] theorem cdf_zero : cdf p 0 = 0 := by simp [cdf]

@[simp] theorem cdf_full : cdf p m = 1 := by
  simp only [cdf,Fin.isLt,filter_true,p.total]

theorem cdf_succ (x : Fin m) : cdf p (x.val+1) = cdf p x.val + p.w x := by
  have he : (univ.filter fun y : Fin m ↦ y.val < x.val+1) =
      insert x (univ.filter fun y : Fin m ↦ y.val < x.val) := by
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_insert,← Fin.val_inj]
    omega
  unfold cdf
  rw [he,sum_insert (by simp),add_comm]

theorem cumulative :
    ∑ i, p.w i * extra (p.w i) (cdf p i.val) ≤ 1/2 - ∑ i, area (p.w i) := by
  have hh (i : Fin m) := interval (p.nonneg i) (cdf_nonneg p i.val)
    (show cdf p i.val + p.w i ≤ 1 by rw [← cdf_succ]; exact cdf_le ..)
  refine (sum_le_sum (s := univ) (fun i _ ↦ hh i)).trans_eq ?_
  rw [sum_sub_distrib]
  congr 1
  simp_rw [← cdf_succ]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ area (cdf p (j+1))-area (cdf p j)) m,
    sum_range_sub (fun j ↦ area (cdf p j))]
  simp


end TruthMines.Results.StrongCancellation
