module

public import TruthMines.Results.MahlerExponent.EulerProduct

/-!
# Counting the low-weight records
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerExponent
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


open Real

def parts (d : ℕ) (A : ℝ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => range (⌊A⌋₊+1)).filter (fun a => weight a ≤ A)

variable {A t : ℝ} {d : ℕ} {a : Fin d → ℕ}

theorem mem_parts : a ∈ parts d A ↔ weight a ≤ A := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  rw [mem_range]
  apply Nat.lt_succ_of_le
  apply Nat.le_floor
  have hh : (a i:ℝ) ≤ (i.val+1:ℝ) * (a i:ℝ) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  exact hh.trans ((single_le_sum (f := fun j : Fin d => (j.val+1:ℝ) * (a j:ℝ))
    (fun j _ => by positivity) (mem_univ i)).trans h)

theorem exponential_sum (ht : 0 < t) (N d : ℕ) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin d => range N), exp (-t * weight a) ≤ exp (2/t) := by
  let f (i : Fin d) (k : ℕ) := exp (-t * (i.val+1:ℝ)) ^ k
  have he (a : Fin d → ℕ) : exp (-t * weight a) = ∏ i, f i (a i) := by
    rw [weight, mul_sum, exp_sum]
    refine prod_congr rfl fun i _ => ?_
    rw [show f i (a i) = _ from (exp_nat_mul _ (a i)).symm]
    congr 1; ring
  simp_rw [he]
  rw [sum_prod_piFinset]
  refine le_trans ?_ (euler_bound ht d)
  refine prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => by unfold f; positivity) fun i _ => ?_
  apply finite_geometric (exp_pos _).le
  rw [exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (by linarith) (by positivity)

theorem parts_bound (ht : 0 < t) (d : ℕ) (A : ℝ) :
    ((parts d A).card:ℝ) ≤ exp (t*A + 2/t) := by
  have h : ((parts d A).card:ℝ) * exp (-t*A) ≤ exp (2/t) := by
    calc
      _ = ∑ _ ∈ parts d A, exp (-t*A) := by simp
      _ ≤ ∑ a ∈ parts d A, exp (-t*weight a) := by
        apply sum_le_sum
        intro a ha
        exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (mem_parts.mp ha) (by linarith))
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => (exp_pos _).le)).trans (exponential_sum ht _ _)
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), ← exp_add, add_comm] at h
  exact h

theorem parts_square {r : ℝ} (hr : 0 < r) (ha : A ≤ 144*r^2) (d : ℕ) :
    ((parts d A).card:ℝ) ≤ exp (36*r) := by
  refine (parts_bound (show 0 < 1/(12*r) by positivity) d A).trans (exp_le_exp.mpr ?_)
  field_simp
  linarith

end TruthMines.Results.MahlerExponent
