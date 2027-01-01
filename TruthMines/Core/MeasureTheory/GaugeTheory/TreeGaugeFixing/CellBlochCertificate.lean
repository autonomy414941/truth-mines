/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BalancedCellTree
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Exact balanced-cell Bloch coefficient certificate

The five coefficient blocks are the genuine internal-gradient incidence
after the integer path inverse: the constant term contains the source
and all internal targets, and the four monomials contain crossing
targets. Form their integer Gram coefficients, combining the diagonal
blocks at the zero Fourier exponent before taking absolute values.
The strictly positive Collatz–Wielandt vector and its rational upper
bound are checked against these exact coefficients from the tree.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

def vertexPathEntry (v : Vertex) (j : Nonroot) : ℤ :=
  if j∈treePath v then 1 else 0

@[simp] theorem vertexPathEntry_root (j : Nonroot) : vertexPathEntry 0 j=0 := by
  simp [vertexPathEntry]

/-- Five Laurent coefficient blocks of d₀^{int}(p) M_T^{-1}. -/
def blochCoefficient (a : Fin 5) (e : CellEdge) (j : Nonroot) : ℤ :=
  if a=0 then
    (if vertexBit e.1 e.2 then 0 else vertexPathEntry (cellStep e.1 e.2) j) -
      vertexPathEntry e.1 j
  else if a=e.2.succ ∧ vertexBit e.1 e.2=true then
    vertexPathEntry (cellStep e.1 e.2) j
  else 0

def gramCoefficient (a b : Fin 5) (i j : Nonroot) : ℤ :=
  ∑ e : CellEdge, blochCoefficient a e i * blochCoefficient b e j

def gramZeroCoefficient (i j : Nonroot) : ℤ :=
  ∑ a : Fin 5, gramCoefficient a a i j

/-- Absolute Fourier-coefficient majorant (zero exponent is combined
first, exactly as in the certificate). -/
def gramAbsMajorant (i j : Nonroot) : ℤ :=
  |gramZeroCoefficient i j|+
    ∑ a : Fin 5, ∑ b : Fin 5, if a=b then 0 else |gramCoefficient a b i j|

/-- Independent literal table of the 15×15 Gram majorant from the
balanced tree. The following theorem checks every entry from the
actual incidence and path definitions, not from a second table. -/
def gramAbsTable : Nonroot → Nonroot → ℤ :=
  ![![32,6,24,6,6,4,16,6,6,0,4,0,2,2,8],
    ![6,32,6,4,0,16,4,4,2,8,2,2,0,8,2],
    ![24,6,24,4,4,4,16,4,4,0,4,0,2,2,8],
    ![6,4,4,32,16,4,4,4,2,0,0,8,8,2,2],
    ![6,0,4,16,16,0,4,2,2,0,0,2,8,0,2],
    ![4,16,4,4,0,16,4,0,0,2,0,2,0,8,2],
    ![16,4,16,4,4,4,16,2,2,0,2,0,2,2,8],
    ![6,4,4,4,2,0,2,24,16,4,8,2,2,0,2],
    ![6,2,4,2,2,0,2,16,16,2,8,0,2,0,2],
    ![0,8,0,0,0,2,0,4,2,8,2,0,0,2,0],
    ![4,2,4,0,0,0,2,8,8,2,8,0,0,0,2],
    ![0,2,0,8,2,2,0,2,0,0,0,8,2,2,0],
    ![2,0,2,8,8,0,2,2,2,0,0,2,8,0,2],
    ![2,8,2,2,0,8,2,0,0,2,0,2,0,8,2],
    ![8,2,8,2,2,2,8,2,2,0,2,0,2,2,8]]

set_option maxRecDepth 2000 in
private theorem gramAbsRow0 (j : Nonroot) :
    gramAbsMajorant 0 j=gramAbsTable 0 j := by
  fin_cases j <;> decide

set_option maxRecDepth 2000 in
private theorem gramAbsRow1 (j : Nonroot) :
    gramAbsMajorant 1 j=gramAbsTable 1 j := by
  fin_cases j <;> decide

set_option maxRecDepth 2000 in
private theorem gramAbsRow2 (j : Nonroot) :
    gramAbsMajorant 2 j=gramAbsTable 2 j := by
  fin_cases j <;> decide

set_option maxRecDepth 2000 in
private theorem gramAbsRow3 (j : Nonroot) :
    gramAbsMajorant 3 j=gramAbsTable 3 j := by
  fin_cases j <;> decide

set_option maxRecDepth 2000 in
private theorem gramAbsRow4 (j : Nonroot) :
    gramAbsMajorant 4 j=gramAbsTable 4 j := by
  fin_cases j <;> decide

set_option maxRecDepth 2000 in
private theorem gramAbsRow5 (j : Nonroot) :
    gramAbsMajorant 5 j=gramAbsTable 5 j := by
  fin_cases j <;> decide

set_option maxRecDepth 2000 in
private theorem gramAbsRow6 (j : Nonroot) :
    gramAbsMajorant 6 j=gramAbsTable 6 j := by
  fin_cases j <;> decide

set_option maxRecDepth 2000 in
private theorem gramAbsRow7 (j : Nonroot) :
    gramAbsMajorant 7 j=gramAbsTable 7 j := by
  fin_cases j <;> decide

set_option maxRecDepth 2000 in
private theorem gramAbsRow8 (j : Nonroot) :
    gramAbsMajorant 8 j=gramAbsTable 8 j := by
  fin_cases j <;> decide

set_option maxRecDepth 2000 in
private theorem gramAbsRow9 (j : Nonroot) :
    gramAbsMajorant 9 j=gramAbsTable 9 j := by
  fin_cases j <;> decide

set_option maxRecDepth 2000 in
private theorem gramAbsRow10 (j : Nonroot) :
    gramAbsMajorant 10 j=gramAbsTable 10 j := by
  fin_cases j <;> decide

set_option maxRecDepth 2000 in
private theorem gramAbsRow11 (j : Nonroot) :
    gramAbsMajorant 11 j=gramAbsTable 11 j := by
  fin_cases j <;> decide

set_option maxRecDepth 2000 in
private theorem gramAbsRow12 (j : Nonroot) :
    gramAbsMajorant 12 j=gramAbsTable 12 j := by
  fin_cases j <;> decide

set_option maxRecDepth 2000 in
private theorem gramAbsRow13 (j : Nonroot) :
    gramAbsMajorant 13 j=gramAbsTable 13 j := by
  fin_cases j <;> decide

set_option maxRecDepth 2000 in
private theorem gramAbsRow14 (j : Nonroot) :
    gramAbsMajorant 14 j=gramAbsTable 14 j := by
  fin_cases j <;> decide

theorem gramAbsMajorant_eq_table (i j : Nonroot) :
    gramAbsMajorant i j=gramAbsTable i j := by
  fin_cases i
  · exact gramAbsRow0 j
  · exact gramAbsRow1 j
  · exact gramAbsRow2 j
  · exact gramAbsRow3 j
  · exact gramAbsRow4 j
  · exact gramAbsRow5 j
  · exact gramAbsRow6 j
  · exact gramAbsRow7 j
  · exact gramAbsRow8 j
  · exact gramAbsRow9 j
  · exact gramAbsRow10 j
  · exact gramAbsRow11 j
  · exact gramAbsRow12 j
  · exact gramAbsRow13 j
  · exact gramAbsRow14 j

/-- The exact positive seventh Collatz iterate from the independently
checked integer certificate. -/
def perronWitness : Nonroot → ℤ :=
  ![45496128776576,25320964735744,39194518457344,25104851036672,
    17106129908224,16359403273472,29258888827264,19690261154304,
    16293017759616,5191638505728,10447876312192,5309195422720,
    9145176140672,8938495412480,16196521369728]

theorem perronWitness_pos (i : Nonroot) : 0<perronWitness i := by
  revert i
  decide

theorem gramAbsMajorant_nonneg (i j : Nonroot) : 0≤gramAbsMajorant i j := by
  rw [gramAbsMajorant_eq_table]
  revert i j
  decide

theorem gramAbsMajorant_symm (i j : Nonroot) : gramAbsMajorant i j=gramAbsMajorant j i := by
  simp only [gramAbsMajorant_eq_table]
  revert i j
  decide

def perronUpper : ℚ := 12649957871511/153103587724

/-- Exact componentwise Collatz–Wielandt upper inequality, checked
against all fifteen rows of the genuine majorant. -/
theorem gramAbsMajorant_perron (i : Nonroot) :
    153103587724*(∑ j : Nonroot, gramAbsMajorant i j*perronWitness j) ≤
      12649957871511*perronWitness i := by
  simp only [gramAbsMajorant_eq_table]
  revert i
  decide

theorem perronUpper_exact_treeFloor :
    (16/15:ℚ)/perronUpper = 2449657403584/189749368072665 ∧
      (129/10000:ℚ) < (16/15:ℚ)/perronUpper := by norm_num [perronUpper]

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end
