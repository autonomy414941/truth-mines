module

public import TruthMines.Results.MultiplicativeComplexity.Statement
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases

/-!
# Basic Algebraic Facts and Circuit Evaluation Helpers

Elementary identities over `𝔽₂` and unfolding lemmas for `Affine.evalBelow`, `Circuit.gateVal`,
and `Circuit.outVal`.
-/

@[expose] public section

namespace TruthMines.Results.MultiplicativeComplexity

variable {I O : Type} [Fintype I]

theorem F_add_self (a : F) : a + a = 0 := by
  revert a; decide

theorem F_mul_self (a : F) : a * a = a := by
  revert a; decide

theorem F_two_eq_zero : (2 : F) = 0 := by decide

theorem F_eq_zero_or_one (a : F) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem F_add_eq_zero_iff {a b : F} : a + b = 0 ↔ a = b := by
  revert a b; decide

theorem F_add_cancel_self (a b : F) : a + (a + b) = b := by
  rw [← add_assoc, F_add_self, zero_add]

/-- For a quadratic circuit, every gate value depends only on the affine parts of its inputs. -/
theorem Circuit.gateVal_of_isQuadratic (C : Circuit I O) (hC : C.IsQuadratic)
    (x : I → F) (r : Fin C.size) :
    C.gateVal x r =
      ((C.left r).const + ∑ i, (C.left r).lin i * x i) *
      ((C.right r).const + ∑ i, (C.right r).lin i * x i) := by
  conv_lhs => unfold Circuit.gateVal
  simp only [Affine.evalBelow, (hC r _).1, (hC r _).2, zero_mul, dite_eq_ite, ite_self,
    Finset.sum_const_zero, add_zero]

/-- For a quadratic circuit, `outVal` unfolds directly without recursion. -/
theorem Circuit.outVal_of_isQuadratic (C : Circuit I O) (hC : C.IsQuadratic)
    (x : I → F) (o : O) :
    C.outVal x o =
      (C.out o).const + ∑ i, (C.out o).lin i * x i +
        ∑ r : Fin C.size, (C.out o).gat r *
          (((C.left r).const + ∑ i, (C.left r).lin i * x i) *
           ((C.right r).const + ∑ i, (C.right r).lin i * x i)) := by
  unfold Circuit.outVal Affine.evalBelow
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [r.isLt, C.gateVal_of_isQuadratic hC x r]

/-- Helper to unfold `gateVal` one step. -/
theorem Circuit.gateVal_unfold (C : Circuit I O) (x : I → F) (r : Fin C.size) :
    C.gateVal x r =
      ((C.left r).const + ∑ i, (C.left r).lin i * x i +
        ∑ j : Fin C.size, (if _ : j.val < r.val then (C.left r).gat j * C.gateVal x j else 0)) *
      ((C.right r).const + ∑ i, (C.right r).lin i * x i +
        ∑ j : Fin C.size, (if _ : j.val < r.val then (C.right r).gat j * C.gateVal x j else 0)) := by
  conv_lhs => unfold Circuit.gateVal
  rfl

/-- Helper to unfold `outVal`. -/
theorem Circuit.outVal_unfold (C : Circuit I O) (x : I → F) (o : O) :
    C.outVal x o =
      (C.out o).const + ∑ i, (C.out o).lin i * x i +
        ∑ j : Fin C.size, (C.out o).gat j * C.gateVal x j := by
  unfold Circuit.outVal Affine.evalBelow
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [j.isLt]

/-- Bit `i` of `m` as an element of `𝔽₂`. -/
def bitF (m i : ℕ) : F := if m.testBit i then 1 else 0

end TruthMines.Results.MultiplicativeComplexity
