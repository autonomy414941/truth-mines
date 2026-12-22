module

public import TruthMines.Core.Complexity.ArithmeticCircuit.BinaryAddition.Marked
import Mathlib.Algebra.BigOperators.Fin

/-!
# Physical gate budget after omitting constant-zero propagates

The reservation is indexed by the real source gate array. A group whose
word contains the first input costs at most two target operations and
every other group at most three. The source-graph closure is never
unrolled into separate output trees.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.Complexity.DivisionFree.BinaryAddition
open Prefix

variable {K : Type*} {n m : ℕ}

def gateWork (z : Fin n) (w : List (Fin n)) : ℕ := if z∈w then 2 else 3

def totalWork (z : Fin n) (D : CircuitDag K (Fin n) m) :=
  ∑ k : Fin m, gateWork z (word D (.inr (.inr k)))

theorem total_step (z : Fin n) (D : CircuitDag K (Fin n) m) (op : GateOp)
    (x y : WireRef K (Fin n) m) :
    totalWork z (.snoc D op x y)=totalWork z D+gateWork z (word D x++word D y) := by
  unfold totalWork
  rw [Fin.sum_univ_castSucc,word_last]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change gateWork z (word (.snoc D op x y) (WireRef.weaken (.inr (.inr i)))) = _
  rw [word_weaken]

theorem total_and_saved (z : Fin n) (D : CircuitDag K (Fin n) m) :
    totalWork z D + (marked D z).card=3*m := by
  classical
  have count : (marked D z).card=∑ k : Fin m, if z∈word D (.inr (.inr k)) then 1 else 0 := by
    simp [marked]
  rw [count]
  unfold totalWork
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin m, 3 := by
      apply Finset.sum_congr rfl
      intro i _
      unfold gateWork
      split <;> simp_all
    _ = 3*m := by simp [Nat.mul_comm]

end TruthMines.Core.Complexity.DivisionFree.BinaryAddition
