module

public import TruthMines.Results.DworkWalks.Statement
import Mathlib.Tactic.Ring

/-! The exact second moment of a finite affine transform. -/

public section

namespace TruthMines.Results.DworkWalks

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- Two different positions give every ordered pair exactly once,
including equal pairs on the constant affine maps. -/
theorem separate {i j : ZMod p} (h : i ≠ j) (f : ZMod p → ℤ) :
    (∑ u, ∑ b, f (u * i + b) * f (u * j + b)) = (∑ x, f x) ^ 2 := by
  calc
    _ = ∑ u, ∑ y, f (u * (i - j) + y) * f y := by
      refine sum_congr rfl fun u _ => ?_
      refine Fintype.sum_equiv (Equiv.addLeft (u * j)) _ _ fun b => ?_
      change f (u * i + b) * f (u * j + b) =
        f (u * (i - j) + (u * j + b)) * f (u * j + b)
      rw [show u * (i - j) + (u * j + b) = u * i + b by ring]
    _ = ∑ y, (∑ x, f x) * f y := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_mul]
      congr 1
      exact Equiv.sum_comp ((Equiv.mulRight₀ (i - j) (sub_ne_zero.mpr h)).trans
        (Equiv.addRight y)) f
    _ = _ := by rw [← mul_sum, sq]

theorem coincide (i : ZMod p) (f : ZMod p → ℤ) :
    (∑ u, ∑ b, f (u * i + b) * f (u * i + b)) = (p : ℤ) * ∑ x, f x ^ 2 := by
  calc
    _ = ∑ _u : ZMod p, ∑ x, f x ^ 2 := by
      refine sum_congr rfl fun u _ => ?_
      refine Fintype.sum_equiv (Equiv.addLeft (u * i)) _ _ fun b => ?_
      exact (sq _).symm
    _ = _ := by simp [ZMod.card]

theorem kernel (i j : ZMod p) (f : ZMod p → ℤ) :
    (∑ u, ∑ b, f (u * i + b) * f (u * j + b)) =
      (if i = j then (p : ℤ) * (∑ x, f x ^ 2) - (∑ x, f x) ^ 2 else 0)
        + (∑ x, f x) ^ 2 := by
  by_cases h : i = j
  · subst j
    rw [coincide, ite_eq_left rfl, sub_add_cancel]
  · rw [separate h, ite_eq_right h, zero_add]

theorem expand (D f : ZMod p → ℤ) (u b : ZMod p) :
    transform D f u b ^ 2 =
      ∑ i, ∑ j, D i * D j * (f (u * i + b) * f (u * j + b)) := by
  rw [transform, sq, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem swap_four (F : ZMod p → ZMod p → ZMod p → ZMod p → ℤ) :
    (∑ u, ∑ b, ∑ i, ∑ j, F i j u b) = ∑ i, ∑ j, ∑ u, ∑ b, F i j u b := by
  calc
    _ = ∑ u, ∑ i, ∑ b, ∑ j, F i j u b := sum_congr rfl fun u _ => sum_comm
    _ = ∑ i, ∑ u, ∑ j, ∑ b, F i j u b := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun u _ => sum_comm
    _ = _ := sum_congr rfl fun i _ => sum_comm

theorem contract (D : ZMod p → ℤ) (hD : (∑ i, D i) = 0) (s t : ℤ) :
    (∑ i, ∑ j, D i * D j * ((if i = j then s else 0) + t)) =
      s * ∑ i, D i ^ 2 := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_add, sum_add_distrib, mul_ite, mul_zero]
  rw [Fintype.sum_ite_eq, ← sum_mul, ← mul_sum, hD]
  ring

theorem moment_eq (D f : ZMod p → ℤ) (hD : (∑ i, D i) = 0) :
    (∑ u, ∑ b, transform D f u b ^ 2) =
      ((p : ℤ) * (∑ x, f x ^ 2) - (∑ x, f x) ^ 2) * ∑ i, D i ^ 2 := by
  simp only [expand]
  rw [swap_four (fun i j u b => D i * D j * (f (u * i + b) * f (u * j + b)))]
  simp only [← mul_sum, kernel]
  exact contract D hD _ _

end TruthMines.Results.DworkWalks
