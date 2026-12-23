module

public import TruthMines.Core.Complexity.ArithmeticCircuit.MatrixPolynomial.Statement

/-!
# Shared power ports

A single chain provides each power up to the requested width. Extending the
existing DAG only weakens the earlier references; the identity and input ports
are leaves, not extra matrix products.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.PatersonStockmeyer

variable {n : ℕ}

/-- The polynomial for the distinguished, supplied matrix input. -/
noncomputable abbrev matrixX (n : ℕ) : MvPolynomial (Inputs n) ℝ :=
  MvPolynomial.X none

/-- An existing arithmetic DAG with all ordinary powers from zero through k. -/
structure PowerPorts (n k : ℕ) extends MultiCircuit ℝ (Inputs n) (Fin (k + 1)) where
  work_eq : toMultiCircuit.size = k - 1
  product_le : matrixProducts toMultiCircuit.dag ≤ k - 1
  value : ∀ i : Fin (k + 1), toMultiCircuit.eval i = matrixX n ^ (i : ℕ)

/-- The usual supplied-power chain as a value of the existing shared DAG type. -/
def powers (n : ℕ) : (k : ℕ) → PowerPorts n k
  | 0 =>
    { toMultiCircuit := ⟨0, .nil, fun _ => .inr (.inl 1)⟩
      work_eq := rfl
      product_le := by rfl
      value := fun i => by
        have hi : i = 0 := Fin.eq_of_val_eq (by have := i.isLt; omega)
        subst i
        simp [MultiCircuit.eval] }
  | 1 =>
    { toMultiCircuit := ⟨0, .nil, Fin.cons (.inr (.inl 1)) (fun _ => .inl none)⟩
      work_eq := rfl
      product_le := by rfl
      value := fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [MultiCircuit.eval]
        · have hj : j = 0 := Fin.eq_of_val_eq (by have := j.isLt; omega)
          subst j
          simp [MultiCircuit.eval, matrixX] }
  | k + 2 =>
    let P := (powers n (k + 1))
    let C := P.toMultiCircuit
    let l := C.outs (Fin.last (k + 1))
    let r : WireRef ℝ (Inputs n) C.size := .inl none
    let D := CircuitDag.snoc C.dag .mul l r
    { toMultiCircuit :=
        ⟨C.size + 1, D,
          Fin.lastCases (.inr (.inr (Fin.last C.size))) (WireRef.weaken ∘ C.outs)⟩
      work_eq := by
        have h : C.size = k + 1 - 1 := P.work_eq
        omega
      product_le := by
        have h : matrixProducts C.dag ≤ k + 1 - 1 := P.product_le
        unfold D matrixProducts
        split <;> omega
      value := fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · have h := P.value (Fin.last (k + 1))
          change evalWire C.dag l = matrixX n ^ (k + 1) at h
          simp only [MultiCircuit.eval, D, Fin.lastCases_last, evalWire_last,
            GateOp.applyPoly, h, r, evalWire_inl, Fin.val_last]
          exact (pow_succ (matrixX n) (k + 1)).symm
        · have h := P.value j
          change evalWire C.dag (C.outs j) = _ at h
          simpa [MultiCircuit.eval, D] using h }
termination_by structural k => k

end TruthMines.Core.Complexity.DivisionFree.PatersonStockmeyer
