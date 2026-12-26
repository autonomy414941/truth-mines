module
public import TruthMines.Results.ReverseMagic.Statement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
open Matrix TruthMines.Core
namespace TruthMines.Results.ReverseMagic
noncomputable section

set_option maxHeartbeats 1000000 in
theorem encoder_unitary : encoder ∈ Matrix.unitaryGroup Pair ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, encoder,
      siteIndex, raw, Matrix.one_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ]

/-- Real Pauli word up to scalar phase. -/
def signedShift (x z : Pair) : Matrix Pair Pair ℤ :=
  Matrix.of fun i j =>
    if j = i + x then (if z.1 * i.1 + z.2 * i.2 = 0 then 1 else -1) else 0

def intGate : Matrix Pair Pair ℤ :=
  Matrix.of fun i j => raw (siteIndex i) (siteIndex j)

def leakage (x z : Pair) : Matrix (Fin 2) (Fin 2) ℤ :=
  (intGateᵀ * signedShift x z * intGate).submatrix (fun i => (i,1)) (fun i => (i,0))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem leakage_det (x z : Pair) (hne : x ≠ 0 ∨ z ≠ 0) :
    (leakage x z).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  revert hne z x
  decide +kernel

end
end TruthMines.Results.ReverseMagic
