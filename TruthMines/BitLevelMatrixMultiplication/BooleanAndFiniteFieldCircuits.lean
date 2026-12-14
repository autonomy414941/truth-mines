import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import SixVsSeven.Defs
import TruthMines.TetrahedronCircuitExponent.Circuit
import TruthMines.BitLevelMatrixMultiplication.TriRectangularRank

/-!
# Supporting Variable Indexing and Unbounded-Fan-In `ΣΠΣ` Circuit Definitions

Supporting definitions for rectangular matrix-multiplication input variables (`MatMulVar`,
`singleVec`) and depth-3 `Σ Π^{[d]} Σ` circuits (`SigmaPiSigmaCircuit`) used by
`MultiEntryInterference.lean` and `UnrestrictedWorkspaceAndGateElimination.lean`.
-/

set_option autoImplicit false

namespace TruthMines.BitLevelMatrixMultiplication

open scoped BigOperators Classical

/-- Variable alphabet `(Fin P × Fin Q) ⊕ (Fin Q × Fin R)` for `(P × Q) × (Q × R)` matrix inputs. -/
abbrev MatMulVar (P Q R : ℕ) : Type := (Fin P × Fin Q) ⊕ (Fin Q × Fin R)

/-- Single-coordinate indicator vector `e_{idx}` over `K`. -/
def singleVec {K α : Type*} [Zero K] [One K] [DecidableEq α] (idx : α) (x : α) : K :=
  if x = idx then 1 else 0

@[simp]
theorem singleVec_self {K α : Type*} [Zero K] [One K] [DecidableEq α] (idx : α) :
    singleVec (K := K) idx idx = 1 := by
  simp [singleVec]

/-- Depth-3 `Σ Π^{[d]} Σ` circuit over `K` with `numGates` middle product gates of fan-in `d`
and affine input/output layers. -/
structure SigmaPiSigmaCircuit (K : Type*) (d : ℕ) (A B O : Type*) where
  numGates : ℕ
  const : Fin numGates → Fin d → K
  linX : Fin numGates → Fin d → A → K
  linY : Fin numGates → Fin d → B → K
  outConst : O → K
  outLinX : O → A → K
  outLinY : O → B → K
  outWeight : O → Fin numGates → K

namespace SigmaPiSigmaCircuit

section Eval

variable {K : Type*} [CommRing K] {d : ℕ} {A B O : Type*} [Fintype A] [Fintype B]

/-- Value of wire `r : Fin d` feeding middle gate `g : Fin C.numGates` on `(X, Y)`. -/
def wireVal (C : SigmaPiSigmaCircuit K d A B O) (g : Fin C.numGates) (r : Fin d)
    (X : A → K) (Y : B → K) : K :=
  C.const g r + (∑ a : A, C.linX g r a * X a) + (∑ b : B, C.linY g r b * Y b)

/-- Value of middle fan-in-`d` gate `g : Fin C.numGates` on `(X, Y)`. -/
def gateVal (C : SigmaPiSigmaCircuit K d A B O) (g : Fin C.numGates)
    (X : A → K) (Y : B → K) : K :=
  ∏ r : Fin d, C.wireVal g r X Y

/-- Value of output `o : O` on `(X, Y)`. -/
def eval (C : SigmaPiSigmaCircuit K d A B O) (X : A → K) (Y : B → K) (o : O) : K :=
  C.outConst o + (∑ a : A, C.outLinX o a * X a) + (∑ b : B, C.outLinY o b * Y b) +
    ∑ g : Fin C.numGates, C.outWeight o g * C.gateVal g X Y

end Eval

end SigmaPiSigmaCircuit

end TruthMines.BitLevelMatrixMultiplication
