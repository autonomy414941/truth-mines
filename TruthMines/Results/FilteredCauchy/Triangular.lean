module

public import TruthMines.Results.FilteredCauchy.Statement
import Mathlib.Algebra.BigOperators.Intervals

/-! Triangularity and preservation of arbitrary descending subspace conditions. -/

public section

namespace TruthMines.Results.FilteredCauchy

open Finset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {n : ℕ} {x y w : ℕ → K}


theorem below (x y w : ℕ → K) {i j : ℕ} (r : ℕ) (h : j < i) :
    coeff x y w i r j = 0 := by
  unfold coeff
  rw [prod_eq_zero (mem_range.mpr h) (by simp), mul_zero]

theorem diagonal (h : Data n x y w) (i : ℕ) (hi : i < n) :
    coeff x y w i i i ≠ 0 := by
  refine mul_ne_zero (div_ne_zero (h.weight i hi) (h.denominator i hi i hi))
    (prod_ne_zero_iff.mpr ?_)
  intro a ha
  have ha' := mem_range.mp ha
  have han := ha'.trans hi
  exact div_ne_zero (sub_ne_zero.mpr fun he => ha'.ne' (h.right hi han he))
    (h.denominator a han i hi)

theorem transform_apply (v : ℕ → V) (i : ℕ) (hi : i < n) :
    transform n x y w v i = coeff x y w i i i • v i +
       ∑ j ∈ (range n).erase i, coeff x y w i i j • v j := by
  rw [transform, ite_eq_left hi]
  exact (add_sum_erase (range n) (fun j => coeff x y w i i j • v j) (mem_range.mpr hi)).symm

theorem same_after (v v' : ℕ → V) (i : ℕ) (h : ∀ j, i ≤ j → v j = v' j) :
    transform n x y w v i = transform n x y w v' i := by
  by_cases hi : i < n
  · simp only [transform, ite_eq_left hi]
    apply sum_congr rfl
    intro j _
    rcases lt_or_ge j i with hj | hj
    · simp [below x y w i hj]
    · rw [h j hj]
  · simp only [transform, ite_eq_right hi, h i le_rfl]

theorem step_mem (h : Data n x y w) (S : ℕ → Submodule K V) (hS : Antitone S)
    (v : ℕ → V) (i : ℕ) (hi : i < n) (hv : ∀ j, i < j → j < n → v j ∈ S j) :
    transform n x y w v i ∈ S i ↔ v i ∈ S i := by
  have hs : ∑ j ∈ (range n).erase i, coeff x y w i i j • v j ∈ S i := by
    refine (S i).sum_mem ?_
    intro j hj
    have hj' := mem_erase.mp hj
    rcases lt_or_gt_of_ne hj'.1 with hlt | hgt
    · simp [below x y w i hlt]
    · exact (S i).smul_mem _ (hS hgt.le (hv j hgt (mem_range.mp hj'.2)))
  rw [transform_apply v i hi, (S i).add_mem_iff_left hs, (S i).smul_mem_iff (diagonal h i hi)]

theorem flag_tail (h : Data n x y w) (S : ℕ → Submodule K V) (hS : Antitone S)
    (v : ℕ → V) (k : ℕ) :
    (∀ i, k ≤ i → i < n → v i ∈ S i) ↔
      (∀ i, k ≤ i → i < n → transform n x y w v i ∈ S i) := by
  constructor
  · intro hv i hki hi
    exact (step_mem h S hS v i hi fun j hji hj => hv j (hki.trans hji.le) hj).mpr (hv i hki hi)
  · intro ht
    by_cases hk : k ≤ n
    · refine Nat.decreasingInduction' (P := fun a => ∀ i, a ≤ i → i < n → v i ∈ S i)
        ?_ hk (fun i hi hin => (hin.not_ge hi).elim)
      intro a ha hka ih i hai hi
      rcases eq_or_lt_of_le hai with he | he
      · subst i
        exact (step_mem h S hS v a ha ih).mp (ht a hka ha)
      · exact ih i he hi
    · intro i hki hi
      exact (hk (hki.trans hi.le)).elim

theorem flag_iff (h : Data n x y w) (S : ℕ → Submodule K V) (hS : Antitone S)
    (v : ℕ → V) :
    (∀ i < n, v i ∈ S i) ↔ (∀ i < n, transform n x y w v i ∈ S i) := by
  simpa only [Nat.zero_le, forall_const] using flag_tail h S hS v 0

end TruthMines.Results.FilteredCauchy
