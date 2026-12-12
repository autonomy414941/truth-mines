import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pair coverings and their excess multigraph

Blocks are indexed, so all lower bounds allow repeated blocks. For each
pair of distinct points the excess counts occurrences beyond the required
multiplicity. Its row sums are determined by the replication numbers.
-/

namespace TruthMines.PairCoveringBounds

open Finset

variable {v k b lam : ℕ} (B : Fin b → Finset (Fin v))

/-- The block through a given index need not be distinct from all other blocks. -/
def IsPairCover (k lam : ℕ) : Prop :=
  (∀ j, (B j).card = k) ∧ ∀ x y, x ≠ y →
    lam ≤ (univ.filter fun j => x ∈ B j ∧ y ∈ B j).card

def entry (x : Fin v) (j : Fin b) : ℕ := if x ∈ B j then 1 else 0

def rep (x : Fin v) : ℕ := ∑ j, entry B x j

def joint (x y : Fin v) : ℕ := ∑ j, entry B x j * entry B y j

def excess (lam : ℕ) (x y : Fin v) : ℕ := if x = y then 0 else joint B x y - lam

theorem joint_eq (x y : Fin v) :
    joint B x y = (univ.filter fun j => x ∈ B j ∧ y ∈ B j).card := by
  rw [card_filter]
  exact sum_congr rfl fun j _ => by
    by_cases h : x ∈ B j <;> simp [h, entry]

theorem excess_symm (x y : Fin v) :
    excess B lam x y = excess B lam y x := by
  have h : joint B x y = joint B y x := sum_congr rfl fun _ _ => mul_comm _ _
  simp only [excess, h, eq_comm]

@[simp] theorem excess_self (x : Fin v) : excess B lam x x = 0 := by simp [excess]

variable {B} (h : IsPairCover B k lam)
include h

theorem col_sum (j : Fin b) : ∑ x, entry B x j = k := by
  simp [entry, h.1]

theorem rep_sum : ∑ x, rep B x = b * k := by
  unfold rep
  rw [sum_comm]
  simp [col_sum h]

theorem joint_sum (x : Fin v) : ∑ y, joint B x y = rep B x * k := by
  unfold joint rep
  rw [sum_comm, sum_mul]
  exact sum_congr rfl fun j _ => by rw [← mul_sum, col_sum h]

theorem excess_sum (x : Fin v) :
    (∑ y, excess B lam x y) + lam * (v - 1) = rep B x * (k - 1) := by
  have pt (y : Fin v) : joint B x y =
      excess B lam x y + (if x = y then rep B x else lam) := by
    by_cases he : x = y
    · subst y
      simp only [excess_self, ite_true, zero_add]
      exact sum_congr rfl fun j _ => by by_cases hj : x ∈ B j <;> simp [entry, hj]
    · have hxy := h.2 x y he
      rw [← joint_eq] at hxy
      simp [excess, he, Nat.sub_add_cancel hxy]
  have sum : rep B x * k = ∑ y, excess B lam x y + (rep B x + (v - 1) * lam) := by
    rw [← joint_sum h, sum_congr rfl (fun y _ => pt y), sum_add_distrib]
    congr 1
    rw [← add_sum_erase _ _ (mem_univ x)]
    simp [sum_ite_of_false (s := univ.erase x) (p := fun y => x = y)
      (fun y hy => (mem_erase.mp hy).1.symm), card_erase_of_mem]
  rw [Nat.mul_sub (rep B x), mul_one, mul_comm lam]
  omega

theorem rep_lower {r : ℕ} (hr : (r - 1) * (k - 1) < lam * (v - 1))
    (x : Fin v) : r ≤ rep B x := by
  by_contra! hlt
  have := Nat.mul_le_mul_right (k - 1) (show rep B x ≤ r - 1 by omega)
  have := excess_sum h x
  omega

theorem gram_eq {r : ℕ} (hlam : lam ≤ r)
    (hr : (r - 1) * (k - 1) < lam * (v - 1)) (x y : Fin v) :
    ∑ j, entry B x j * entry B y j =
      excess B lam x y + (if x = y then rep B x - lam else 0) + lam := by
  by_cases he : x = y
  · subst y
    simp only [excess_self, ite_true, zero_add, Nat.sub_add_cancel (hlam.trans (rep_lower h hr x))]
    exact sum_congr rfl fun j _ => by by_cases hj : x ∈ B j <;> simp [entry, hj]
  · have hxy := h.2 x y he
    rw [← joint_eq] at hxy
    change joint B x y = _
    simp [excess, he, Nat.sub_add_cancel hxy]

end TruthMines.PairCoveringBounds
