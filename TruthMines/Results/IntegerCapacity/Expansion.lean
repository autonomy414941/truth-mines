module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.IntegerCapacity


/-! Multiplication by a permutes the residues modulo ka+1. In this order
the usable positive differences are 1, ka, and those congruent to
2 through k−1. Reserve zero for the extra word. -/

variable {k a x y i j : ℕ}

def Step (k x y : ℕ) : Prop :=
  y = x + 1 ∨ ∃ h r : ℕ, 2 ≤ r ∧ r < k ∧ y = x + k * h + r

def Apart (k x y : ℕ) : Prop := Step k x y ∨ Step k y x

def Exposed (k a x : ℕ) : Prop := Step k 0 x ∨ x = k * a

theorem Step.lt (h : Step k x y) : x < y := by
  rcases h with e | ⟨u, r, hr, _, e⟩ <;> omega

theorem Apart.symm (h : Apart k x y) : Apart k y x := Or.symm h

theorem short_step (h : x < y) (h' : y < x + k) : Step k x y := by
  by_cases he : y = x + 1
  · exact Or.inl he
  · exact Or.inr ⟨0, y - x, by omega, by omega, by rw [mul_zero]; omega⟩

def left (k x i : ℕ) := x + k * i
def right (k x i : ℕ) := k * x - i

theorem left_range (hx : x ∈ Icc 1 (k*a)) (hi : i < k) :
    left k x i ∈ Icc 1 (k * (a + (k-1))) := by
  rw [mem_Icc] at hx ⊢
  unfold left
  rw [mul_add]
  exact ⟨by omega, Nat.add_le_add hx.2 (Nat.mul_le_mul_left k (by omega))⟩

theorem right_range (hx : x ∈ Icc 1 (k*a)) (hi : i < k) :
    right k x i ∈ Icc 1 (k*(k*a)) := by
  rw [mem_Icc] at hx ⊢
  unfold right
  have hh : k ≤ k*x := Nat.le_mul_of_pos_right _ hx.1
  exact ⟨by omega, (Nat.sub_le ..).trans (Nat.mul_le_mul_left k hx.2)⟩

private theorem shifted (hk : 2 ≤ k) (h : Step k x y) : Apart k (x+k) y := by
  rcases h with he | ⟨u, r, hr, hr', he⟩
  · exact Or.inr (short_step (by omega) (by omega))
  · cases u with
    | zero =>
      rw [mul_zero] at he
      exact Or.inr (short_step (by omega) (by omega))
    | succ u =>
      exact Or.inl (Or.inr ⟨u, r, hr, hr', by rw [he]; ring⟩)

private theorem translate (h : Step k x y) (v : ℕ) : Step k (x+v) (y+v) := by
  rcases h with he | ⟨u, r, hr, hr', he⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨u, r, hr, hr', by omega⟩

/-- Distinct copies of one input are separated in the second coordinate. -/
theorem copies (hx : 0 < x) (hi : i < k) (hj : j < k) (hne : i ≠ j) :
    Apart k (right k x i) (right k x j) := by
  unfold right
  have hh : k ≤ k*x := Nat.le_mul_of_pos_right _ hx
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inr (short_step (by omega) (by omega))
  · exact Or.inl (short_step (by omega) (by omega))

/-- The expansion also works for x=0 when its copy index is zero. -/
theorem expand_step (hk : 2 ≤ k) (h : Step k x y) (hi : i < k) (hj : j < k)
    (hi' : i ≤ k*x) :
    Apart k (left k x i) (left k y j) ∨ Apart k (right k x i) (right k y j) := by
  have hy : k ≤ k*y := Nat.le_mul_of_pos_right _ (Nat.zero_le x |>.trans_lt h.lt)
  unfold left right
  rcases lt_trichotomy i j with hij | hij | hij
  · rcases h with he | ⟨u, r, hr, hr', he⟩
    · have hky : k*y = k*x + k := by rw [he]; ring
      exact Or.inr (Or.inl (short_step (by omega) (by omega)))
    · left
      apply Or.inl
      right
      refine ⟨u + (j-i), r, hr, hr', ?_⟩
      rw [he, mul_add, Nat.mul_sub]
      have hh := Nat.mul_le_mul_left k hij.le
      omega
  · subst j
    exact Or.inl (Or.inl (translate h _))
  · by_cases he : i = j+1
    · rw [he, mul_add, mul_one, add_comm (k*j) k, ← add_assoc]
      exact Or.inl ((shifted hk h).imp (fun e => translate e _) (fun e => translate e _))
    · right
      apply Or.inl
      right
      refine ⟨y-x, i-j, by omega, by omega, ?_⟩
      rw [Nat.mul_sub]
      have hxy := Nat.mul_le_mul_left k h.lt.le
      omega

theorem expand_apart (hk : 2 ≤ k) (h : Apart k x y) (hx : 0 < x) (hy : 0 < y)
    (hi : i < k) (hj : j < k) :
    Apart k (left k x i) (left k y j) ∨ Apart k (right k x i) (right k y j) := by
  rcases h with h | h
  · exact expand_step hk h hi hj (hi.le.trans (Nat.le_mul_of_pos_right _ hx))
  · exact (expand_step hk h hj hi (hj.le.trans (Nat.le_mul_of_pos_right _ hy))).imp
      Apart.symm Apart.symm

theorem expand_exposed (hk : 2 ≤ k) (ha : 0 < a) (h : Exposed k a x) (hi : i < k) :
    Exposed k (a + (k-1)) (left k x i) ∨ Exposed k (k*a) (right k x i) := by
  rcases h with h | he
  · have hh := expand_step hk h (by omega : 0 < k) hi (Nat.zero_le _)
    have h0 {u : ℕ} (e : Apart k 0 u) : Step k 0 u :=
      e.resolve_right fun f => Nat.not_lt_zero _ f.lt
    simp only [show left k 0 0 = 0 by simp [left], show right k 0 0 = 0 by simp [right]] at hh
    exact hh.imp (fun e => Or.inl (h0 e)) (fun e => Or.inl (h0 e))
  · subst x
    by_cases h0 : i = 0
    · exact Or.inr (Or.inr (by simp [right, h0]))
    by_cases h1 : i = k - 1
    · exact Or.inl (Or.inr (by simp [left, h1, mul_add]))
    right
    apply Or.inl
    right
    refine ⟨k*a - 1, k-i, by omega, by omega, ?_⟩
    unfold right
    rw [Nat.mul_sub, mul_one]
    have hka : 0 < k*a := Nat.mul_pos (by omega) ha
    have hh := Nat.le_mul_of_pos_right k hka
    omega

end TruthMines.Results.IntegerCapacity
