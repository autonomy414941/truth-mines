module

public import TruthMines.Results.Estimation.Detection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The order bound in coordinates

Levine's conjecture allows the coefficients of each second-order
operator to be arbitrary smooth functions. The iterated commutator
criterion used in the proof follows immediately from the Leibniz rule. -/

@[expose] public noncomputable section

open scoped Classical ContDiff RealInnerProductSpace
open Finset Module LieAlgebra
namespace TruthMines.Results.Estimation

attribute [local instance high] lieRingSelfModule

variable {V : Type*} [Fintype V]

variable [DecidableEq V]

theorem Levine.orderTwo {E : Operators V} (hl : Levine E) : OrderTwo E := by
  intro A hA g h k
  obtain ⟨c, b, a, rfl⟩ := hl A hA
  rw [← lie_skew (mult g), lie_neg, lie_skew]
  simp only [differential, add_lie, sum_lie, product_lie, diff_mult, mult_commute, zero_mul,
    mul_zero, add_zero, zero_add, sum_const_zero]

end TruthMines.Results.Estimation
