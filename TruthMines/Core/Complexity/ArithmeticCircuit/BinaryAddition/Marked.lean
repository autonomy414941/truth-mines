module

public import TruthMines.Core.Complexity.ArithmeticCircuit.BinaryAddition.Target
import Mathlib.Data.Fintype.Card

/-!
# Counting prefix gates containing the first digit

After the first incoming carry has been set to zero, a group containing
digit zero has constant-zero propagate, and needs no multiplication to
compute that coordinate. There are at least n−1 *distinct real gates*
of this sort, regardless of which other nodes a prefix graph contains.
We count gate indices, not duplicated occurrences in output expressions.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.BinaryAddition
open Prefix

variable {K : Type*} {n m : ℕ}

/-- Real gates whose ordered operands include the first labelled digit. -/
def marked (D : CircuitDag K (Fin n) m) (zero : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun k => zero∈word D (.inr (.inr k)))

theorem first_mem_prefix (hn : 0<n) (i : Fin n) :
    (⟨0,hn⟩ : Fin n)∈(List.finRange n).take (i.val+1) := by
  cases n with
  | zero => omega
  | succ k =>
    rw [List.finRange_succ]
    exact List.mem_cons_self ..

/-- A length-two-or-longer output is a gate. All these prefix lengths
are distinct and every word contains the first digit. -/
theorem many_marked (c : MultiCircuit K (Fin n) (Fin n)) (hn : 0<n)
    (h : ∀ i, word c.dag (c.outs i)=(List.finRange n).take (i.val+1)) :
    n-1 ≤ (marked c.dag ⟨0,hn⟩).card := by
  classical
  let idx (j : Fin (n-1)) : Fin n := ⟨j.val+1,by have := j.isLt; omega⟩
  have len (j : Fin (n-1)) : (word c.dag (c.outs (idx j))).length=j.val+2 := by
    rw [h,List.length_take,List.length_finRange]
    exact min_eq_left (by have := j.isLt; dsimp [idx]; omega)
  have ex (j : Fin (n-1)) : ∃ k : Fin c.size, c.outs (idx j)=.inr (.inr k) := by
    have l := len j
    cases he : c.outs (idx j) with
    | inl z => rw [he] at l; change 1=j.val+2 at l; omega
    | inr v =>
      cases v with
      | inl x => rw [he] at l; change 0=j.val+2 at l; omega
      | inr k => exact ⟨k,rfl⟩
  let pick (j : Fin (n-1)) := Classical.choose (ex j)
  have wire (j : Fin (n-1)) : c.outs (idx j)=.inr (.inr (pick j)) := Classical.choose_spec (ex j)
  let into (j : Fin (n-1)) : ↥(marked c.dag ⟨0,hn⟩) :=
    ⟨pick j,by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [← wire,h]
      exact first_mem_prefix hn _⟩
  have inject : Function.Injective into := by
    intro j k he
    have hk : pick j=pick k := congrArg Subtype.val he
    have eqw : c.outs (idx j)=c.outs (idx k) := (wire j).trans (hk ▸ (wire k).symm)
    have wlen := congrArg (fun w => (word c.dag w).length) eqw
    rw [len,len] at wlen
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective into inject

end TruthMines.Core.Complexity.DivisionFree.BinaryAddition
