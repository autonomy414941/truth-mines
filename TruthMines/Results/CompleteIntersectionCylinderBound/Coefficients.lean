module

public import TruthMines.Results.CompleteIntersectionCylinderBound.Statement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hilbert coefficients, first differences and variation in one degree
-/

@[expose] public section

namespace TruthMines.Results.CompleteIntersectionCylinderBound

open Finset

variable {c d a : ℕ} {l t : List ℕ} {j : ℤ}

theorem hilbert_neg (c : ℕ) (l : List ℕ) {j : ℤ} (hj : j < 0) :
    hilbert c l j = 0 := by
  induction l generalizing j with
  | nil => simp [hilbert, not_le.mpr hj]
  | cons a l ih =>
    rw [hilbert]
    exact sum_eq_zero fun i _ => ih (by omega)

theorem hilbert_nonneg (c : ℕ) (l : List ℕ) (j : ℤ) : 0 ≤ hilbert c l j := by
  induction l generalizing j with
  | nil => rw [hilbert]; split <;> omega
  | cons a l ih => rw [hilbert]; exact sum_nonneg fun _ _ => ih _

theorem hilbert_nil (c j : ℕ) : hilbert c [] j = ((c+j).choose c : ℤ) := by
  simp [hilbert]

theorem hilbert_diff (c : ℕ) (l : List ℕ) (j : ℤ) :
    hilbert (c+1) l j - hilbert (c+1) l (j-1) = hilbert c l j := by
  induction l generalizing j with
  | nil =>
    by_cases hj : j ≤ 0
    · rcases hj.eq_or_lt with rfl | h
      · simp [hilbert, Nat.choose_self]
      · rw [hilbert_neg _ _ h, hilbert_neg _ _ (show j-1 < 0 by omega), hilbert_neg _ _ h]
        rfl
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, j = ↑(n+1) := ⟨(j-1).toNat, by omega⟩
      rw [hn, show (↑(n+1 : ℕ) : ℤ) - 1 = n by omega, hilbert_nil, hilbert_nil, hilbert_nil]
      rw [show c+1+(n+1) = (c+(n+1))+1 by omega, Nat.choose_succ_succ',
        show c+1+n = c+(n+1) by omega]
      push_cast
      omega
  | cons a l ih =>
    rw [hilbert, hilbert, hilbert, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show j-1-i = j-i-1 by omega]
    exact ih _

theorem hilbert_mono (hc : 1 ≤ c) (l : List ℕ) : Monotone (hilbert c l) := by
  obtain ⟨b, rfl⟩ : ∃ b, c = b + 1 := ⟨c-1, by omega⟩
  apply monotone_int_of_le_succ
  intro i
  have h := hilbert_diff b l (i+1)
  rw [add_sub_cancel_right] at h
  exact sub_nonneg.mp (h.symm ▸ hilbert_nonneg b l (i+1))

theorem hilbert_perm (c : ℕ) (p : List.Perm l t) : hilbert c l = hilbert c t := by
  induction p with
  | nil => rfl
  | cons a p ih => funext j; rw [hilbert, hilbert, ih]
  | swap a b l =>
    funext j
    simp only [hilbert]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [sub_right_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem dimension_perm (c d : ℕ) (p : List.Perm l t) :
    dimension c d l = dimension c d t := by
  unfold dimension
  rw [hilbert_perm c p, (p.map (fun a : ℕ => hilbert c t a)).sum_eq]

theorem hilbert_succ (c a : ℕ) (l : List ℕ) (j : ℤ) :
    hilbert c ((a+1) :: l) j = hilbert c (a :: l) j + hilbert c l (j-a) := by
  rw [hilbert, hilbert, sum_range_succ]

theorem hilbert_one_cons (c : ℕ) (l : List ℕ) (j : ℤ) :
    hilbert c (1 :: l) j = hilbert c l j := by
  simp [hilbert]

theorem hilbert_two_cons (c : ℕ) (l : List ℕ) (j : ℤ) :
    hilbert c (2 :: l) j = hilbert c l j + hilbert c l (j-1) := by
  rw [show 2 = (1:ℕ)+1 by rfl, hilbert_succ, hilbert_one_cons, Nat.cast_one]

theorem hilbert_add_first (c a : ℕ) (l : List ℕ) (j : ℤ) :
    hilbert c ((a+1) :: l) j = hilbert c l j + hilbert c (a :: l) (j-1) := by
  rw [hilbert, hilbert, sum_range_succ']
  rw [add_comm]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, ← sub_sub]
  congr 1
  exact sum_congr rfl fun i _ => by rw [sub_right_comm]

theorem hilbert_zero (c : ℕ) (hl : ∀ a ∈ l, 1 ≤ a) : hilbert c l 0 = 1 := by
  induction l with
  | nil => simp [hilbert]
  | cons a l ih =>
    have ha := hl a (by simp)
    obtain ⟨b, rfl⟩ : ∃ b, a = b+1 := ⟨a-1, by omega⟩
    rw [hilbert_add_first, hilbert_neg _ _ (show (0:ℤ)-1 < 0 by omega), add_zero]
    exact ih fun a h => hl a (by simp [h])

/-- The number of entries of degree at least two. -/
def nonlinear : List ℕ → ℤ
  | [] => 0
  | a :: rest => nonlinear rest + if 2 ≤ a then 1 else 0

theorem nonlinear_nonneg (l : List ℕ) : 0 ≤ nonlinear l := by
  induction l with
  | nil => exact le_refl _
  | cons a l ih => rw [nonlinear]; split <;> omega

theorem hilbert_linear_term (c : ℕ) (hl : ∀ a ∈ l, 1 ≤ a) :
    hilbert c l 1 = c + 1 + nonlinear l := by
  induction l with
  | nil => simp [hilbert, nonlinear, Nat.choose_succ_self_right]
  | cons a l ih =>
    have ha := hl a (by simp)
    have ht : ∀ a ∈ l, 1 ≤ a := fun a h => hl a (by simp [h])
    rcases ha.eq_or_lt with rfl | h
    · rw [hilbert_one_cons, ih ht, nonlinear]
      norm_num
    · obtain ⟨b, rfl⟩ : ∃ b, a = b+1 := ⟨a-1, by omega⟩
      rw [hilbert_add_first, sub_self, hilbert_zero, ih ht, nonlinear, ite_eq_left (by omega)]
      · ring
      · simp only [List.forall_mem_cons]
        exact ⟨by omega, ht⟩

/-- The change in the parameter count when one entry is lowered by one. -/
theorem dimension_step (c d a : ℕ) (l : List ℕ) :
    dimension c d (a :: l) - dimension c d ((a+1) :: l) =
      hilbert c l ((d : ℤ)-a) - hilbert c l ↑(a+1 : ℕ) -
      (l.map fun b : ℕ => hilbert c l ((b : ℤ)-a)).sum := by
  have h : (l.map fun b : ℕ => hilbert c ((a+1) :: l) b).sum =
      (l.map fun b : ℕ => hilbert c (a :: l) b).sum +
      (l.map fun b : ℕ => hilbert c l ((b : ℤ)-a)).sum := by
    simp only [hilbert_succ, List.sum_map_add]
  simp only [dimension, List.map_cons, List.sum_cons]
  rw [h, hilbert_succ c a l d, hilbert_add_first c a l (↑(a+1 : ℕ) : ℤ),
    show (↑(a+1 : ℕ) : ℤ) - 1 = a by omega]
  ring

end TruthMines.Results.CompleteIntersectionCylinderBound
