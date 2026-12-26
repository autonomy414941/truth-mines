module

public import TruthMines.Results.MycielskiHaemers.Widths
import Mathlib.Tactic.Ring

/-! Counting the total demand of the matching construction.
Here k counts steps up from the bottom. -/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.MycielskiHaemers


def allocation (a b k j : ℕ) : ℕ :=
  if k ≤ j then a else if (k-j)%2 = 0 then b else 0

def deficit (a b r k j : ℕ) : ℕ :=
  if j < k ∧ (k-j)%2 = 1 then a * (a^(r-j) * (b-a)^j) else 0

variable {a b k r : ℕ}

theorem balance_step (hab : a ≤ b) (hk : k ≤ r + 1) (i : Fin (r+1)) :
    width a b r i * allocation a b k i.val + deficit a b r k i.val =
      width a b r i * a + deficit a b r k (i.val+1) := by
  by_cases h : k ≤ i.val
  · have h₁ : ¬ i.val < k := by omega
    have h₂ : ¬ i.val+1 < k := by omega
    simp [deficit, allocation, h, h₁, h₂]
  by_cases he : (k-i.val)%2 = 0
  · have h₁ : ¬ (k-i.val)%2 = 1 := by omega
    have h₂ : i.val + 1 < k ∧ (k-(i.val+1))%2 = 1 := by omega
    simp only [allocation, ite_eq_right h, ite_eq_left he, deficit, h₁, and_false, ite_false, add_zero,
      ite_eq_left h₂, width]
    rw [show r-i.val = r-(i.val+1) + 1 by omega, pow_succ, pow_succ _ i.val]
    have hm := Nat.add_sub_of_le hab
    calc
      _ = a^(r-(i.val+1)) * a * (b-a)^i.val * (a + (b-a)) := by rw [hm]
      _ = _ := by ring
  · have h₁ : i.val < k ∧ (k-i.val)%2 = 1 := by omega
    have h₂ : ¬ (i.val + 1 < k ∧ (k-(i.val+1))%2 = 1) := by omega
    simp only [allocation, ite_eq_right h, ite_eq_right he, deficit, ite_eq_left h₁, ite_eq_right h₂, width]
    ring

private theorem shifted (f : ℕ → ℕ) (h : f (r+1) = 0) :
    ∑ i : Fin (r+1), f i.val = (∑ i : Fin (r+1), f (i.val+1)) + f 0 := by
  rw [Fin.sum_univ_eq_sum_range f, Fin.sum_univ_eq_sum_range (fun j => f (j+1))]
  have e := sum_range_succ' f (r+1)
  rw [sum_range_succ, h, add_zero] at e
  exact e

theorem balance (hab : a ≤ b) (hk : k ≤ r + 1) :
    (∑ i, width a b r i * allocation a b k i.val) +
      (if k%2 = 1 then a * width a b r 0 else 0) =
      Fintype.card (Slot (width a b r)) * a := by
  have he := sum_congr (s₁ := univ) rfl (fun i _ => balance_step hab hk i)
  have last : deficit a b r k (r+1) = 0 := by
    simp [deficit, Nat.not_lt_of_ge hk]
  have first : deficit a b r k 0 = if k%2 = 1 then a * width a b r 0 else 0 := by
    by_cases h : k%2 = 1
    · simp [deficit, first_width, h, show 0 < k by omega]
    · simp [deficit, h]
  rw [sum_add_distrib, sum_add_distrib, shifted _ last, first] at he
  rw [card_slot, sum_mul]
  omega

end TruthMines.Results.MycielskiHaemers
