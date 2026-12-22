module

public import TruthMines.Core.Complexity.ArithmeticCircuit.MatrixPolynomial.Block

/-!
# Physical Horner stages

Each stage keeps the same giant-step power port and appends at most one real
matrix product and one matrix sum to the spliced block. The Horner polynomial
proved in the grouped-coefficient module is a specification, not an
independent computation used as a gate.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.PatersonStockmeyer

variable {n k s : ℕ}

/-- Compile b+1 blocks from the highest down, using the supplied power ports
for the block terms and the same final power port in every Horner step. -/
noncomputable def appendHorner (D : CircuitDag ℝ (Inputs n) s)
    (pw : Fin (k + 1) → WireRef ℝ (Inputs n) s)
    (hpw : ∀ i : Fin (k + 1), evalWire D (pw i) = matrixX n ^ (i : ℕ)) :
    (b j : ℕ) → Added D (nested n k b j) (2 * k * (b + 1) + 2 * b) b
  | 0, j =>
    let L := appendBlock D (pw ∘ Fin.castSucc) (fun i => hpw i.castSucc) j
    { toDagExt := L.toDagExt
      out := L.out
      work_le := by simpa using L.work_le
      prod_le := L.prod_le
      value := L.value }
  | b + 1, j =>
    let H := appendHorner D pw hpw b (j + 1)
    let L := appendBlock H.toDagExt.dag
      (fun i : Fin k => H.toDagExt.lift (pw i.castSucc))
      (fun i => (H.toDagExt.lift_eval (pw i.castSucc)).trans (hpw i.castSucc)) j
    let l := L.toDagExt.lift H.out
    let r := L.toDagExt.lift (H.toDagExt.lift (pw (Fin.last k)))
    let E := L.toDagExt.snocGate .mul l r
    let F := E.snocGate .add (.inr (.inr (Fin.last L.toDagExt.size))) (WireRef.weaken L.out)
    { toDagExt :=
        { size := F.size
          dag := F.dag
          lift := F.lift ∘ H.toDagExt.lift
          lift_eval := fun w => (F.lift_eval _).trans (H.toDagExt.lift_eval w) }
      out := .inr (.inr (Fin.last E.size))
      work_le := by
        have h₁ := H.work_le
        have h₂ := L.work_le
        change L.toDagExt.size + 1 + 1 ≤ _
        rw [Nat.mul_succ (2 * k) (b + 1)]
        omega
      prod_le := by
        have h₁ := H.prod_le
        have h₂ := L.prod_le
        change matrixProducts (.snoc (.snoc L.toDagExt.dag .mul l r) .add _ _) ≤ _
        simp only [matrixProducts, reduceCtorEq, false_and, ite_false, add_zero]
        split <;> omega
      value := by
        show evalWire F.dag (Sum.inr (Sum.inr (Fin.last E.size))) = _
        simp only [F, E, DagExt.snocGate, evalWire_last, evalWire_weaken,
          GateOp.applyPoly, l, r, L.toDagExt.lift_eval, H.toDagExt.lift_eval,
          H.value, hpw, L.value, Fin.val_last]
        rfl }

end TruthMines.Core.Complexity.DivisionFree.PatersonStockmeyer
