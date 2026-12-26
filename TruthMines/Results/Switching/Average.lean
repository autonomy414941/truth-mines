module

public import TruthMines.Results.Switching.Star
import Mathlib.Tactic.Positivity

/-! Weight each choice of a selected vertex by an exponential in its
label. Its gain of one then more than pays for discarding it whenever
the selected label is smaller. -/

@[expose] public noncomputable section

open scoped Classical
open Finset
namespace TruthMines.Results.Switching

variable {n : ℕ}

def weight (z : Site n) : ℕ := (Fintype.card (Site n)+1) ^ (label z).val

def total (n : ℕ) := ∑ z : Site n, weight z

theorem weight_pos (z : Site n) : 0 < weight z := by unfold weight; positivity

theorem total_pos (hn : 0 < n) : 0 < total n := by
  let z : Site n := (⟨0,hn⟩,fun _ => 0)
  exact (weight_pos z).trans_le (single_le_sum (f := weight) (fun _ _ => Nat.zero_le _)
    (mem_univ z))

private theorem cheaper (v : Site n) :
    (∑ z : Site n, if label z < label v then weight z else 0) < weight v := by
  let m := Fintype.card (Site n)
  have hc (z : Site n) :
      (if label z < label v then weight z else 0) * (m + 1) ≤ weight v := by
    split_ifs with h
    · change (m+1)^(label z).val * (m+1) ≤ (m+1)^(label v).val
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) h
    · simp
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (m+1))
  rw [sum_mul]
  refine (sum_le_sum (fun z _ => hc z)).trans_lt ?_
  rw [sum_const,card_univ,smul_eq_mul,mul_comm (weight v)]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self m) (weight_pos v)

theorem gain (v : Site n) : total n < ∑ z, weight z * demand z v := by
  have item (z : Site n) :
      weight z + (if z = v then weight v else 0) =
      weight z * demand z v + (if label z < label v then weight z else 0) := by
    by_cases h : v = z
    · subst v
      simp [demand,mul_two]
    simp [demand,h,Ne.symm h]
    split <;> simp
  have h := sum_congr (s₁ := univ) rfl (fun z _ => item z)
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ v)] at h
  unfold total
  have := cheaper v
  omega

end TruthMines.Results.Switching
