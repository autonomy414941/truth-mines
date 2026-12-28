module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Universal.Theorem
public import Mathlib.Data.ZMod.Basic

/-! Boundary checks for the universal graph: no inputs or gates, cancellation
of a positive-degree intermediate, characteristic two, and no witnesses. -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Universal

open MvPolynomial

private def constantCircuit (c : ZMod 2) : ArithmeticCircuit (ZMod 2) (Fin 0) :=
  ⟨0, .nil, .inr (.inl c)⟩

example (c : ZMod 2) :
    ∃ a : Parameters (Fin 0) (GateSlots (Fin 0) 0) 0 → ZMod 2,
      specialize a ((circuit (ZMod 2) (Fin 0) (GateSlots (Fin 0) 0) 0
        (outputSlot (Fin 0) 0)).eval) = C c := by
  have hs : (constantCircuit c).size ≤ 0 := by rfl
  have hd : (constantCircuit c).eval.totalDegree ≤ 0 := by
    simp [constantCircuit, ArithmeticCircuit.eval]
  exact ⟨parametersOf (constantCircuit c) hs 0, specializes (constantCircuit c) hs hd⟩

private def cancellingCircuit : ArithmeticCircuit (ZMod 2) (Fin 1) :=
  let D : CircuitDag (ZMod 2) (Fin 1) 1 := .snoc .nil .mul (.inl 0) (.inl 0)
  ⟨2, .snoc D .sub (.inr (.inr 0)) (.inr (.inr 0)), .inr (.inr (Fin.last 1))⟩

private theorem cancelling_value : cancellingCircuit.eval = 0 := by
  simp [cancellingCircuit, ArithmeticCircuit.eval, GateOp.applyPoly]

example :
    ∃ a : Parameters (Fin 1) (GateSlots (Fin 1) 2) 0 → ZMod 2,
      specialize a ((circuit (ZMod 2) (Fin 1) (GateSlots (Fin 1) 2) 0
        (outputSlot (Fin 1) 2)).eval) = 0 := by
  have hs : cancellingCircuit.size ≤ 2 := by rfl
  have hd : cancellingCircuit.eval.totalDegree ≤ 0 := by rw [cancelling_value]; simp
  exact ⟨parametersOf cancellingCircuit hs 0, (specializes cancellingCircuit hs hd).trans
    cancelling_value⟩

example : Valiant.booleanSum (1 : MvPolynomial (Fin 0 ⊕ Fin 0) (ZMod 2)) = 1 := by
  letI : Unique (Fin 0 → Bool) := inferInstance
  simp [Valiant.booleanSum]

end TruthMines.Core.Complexity.DivisionFree.Universal
