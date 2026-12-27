module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Keeping the output parity in a two-arm Gram bound

The abstract variables allow a proper subgroup of the full edge parity
space.  For the plane, L indexes the boundary masks once each and G is
the group of all edge masks under symmetric difference.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CommonOutput

open Finset

variable {L G : Type*} [Fintype L] [AddCommGroup G] [DecidableEq G]

/-- Mixed term after dropping all unequal parity pairs. -/
def paired (x : L → G) (t z : G) (f : L → L → ℝ) :=
  ∑ i, ∑ j, if x i + t = x j + z then f i j else 0

theorem missing (x : L → G) (t z : G) (f : L → L → ℝ)
    (h : ∀ i j, x j - x i ≠ t - z) :
    paired x t z f = 0 := by
  have e (i j : L) : x i + t ≠ x j + z := by
    intro hh
    apply h i j
    rw [← sub_eq_zero]
    calc
      _ = x j + z - (x i + t) := by abel
      _ = 0 := by rw [hh, sub_self]
  simp [paired, e]

theorem reindex (x : L → G) (t z : G) (f : L → L → ℝ)
    (hx : Function.Injective x) (p : Equiv.Perm L)
    (hp : ∀ i, x (p i) = x i + (t-z)) :
    paired x t z f = ∑ i, f i (p i) := by
  classical
  have e (i j : L) : x i + t = x j + z ↔ p i = j := by
    rw [← hx.eq_iff, hp]
    constructor
    · intro h
      calc
        _ = x i + t - z := by abel
        _ = _ := by rw [h, add_sub_cancel_right]
    · intro h
      rw [← h]
      abel
  simp [paired, e]

theorem estimate (x : L → G) (t z : G) (f : L → L → ℝ)
    (hx : Function.Injective x) (p : Equiv.Perm L)
    (hp : ∀ i, x (p i) = x i + (t-z))
    (a b c : L → ℝ)
    (h : ∀ i, (f i (p i))^2 ≤ a i * b (p i))
    (hc : ∀ i, 0 ≤ c i) (hcost : ∀ i, a i * b (p i) ≤ (c i)^2) :
    |paired x t z f| ≤ ∑ i, c i := by
  rw [reindex x t z f hx p hp]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun i _ => ?_
  have g := (h i).trans (hcost i)
  nlinarith only [sq_abs (f i (p i)), g, abs_nonneg (f i (p i)), hc i]

/-- The ideal per-mask pair cost also satisfies the old inequality
which first summed each diagonal over its own masks. -/
theorem comparison (p : Equiv.Perm L) (a b : L → ℝ) :
    (∑ i, a i * b (p i))^2 ≤ (∑ i, a i ^ 2) * (∑ j, b j ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ a (fun i => b (p i))
  simpa only [Equiv.sum_comp p (fun j => b j ^ 2)] using h

/-- Separate blank density masks and the constant output, with no
duplicate contribution when two or three exceptions coincide. -/
theorem exceptional (p : Equiv.Perm L) (x : L → G) (t : G)
    (f : L → ℝ) :
    (∑ i, f i) = (∑ i, if x i + t = 0 then f i else 0) +
      (∑ i, if x i + t ≠ 0 ∧ x i = 0 then f i else 0) +
      (∑ i, if x i + t ≠ 0 ∧ x i ≠ 0 ∧ x (p i) = 0 then f i else 0) +
      (∑ i, if x i + t ≠ 0 ∧ x i ≠ 0 ∧ x (p i) ≠ 0 then f i else 0) := by
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp_all

end TruthMines.Core.MeasureTheory.GaugeTheory.CommonOutput
