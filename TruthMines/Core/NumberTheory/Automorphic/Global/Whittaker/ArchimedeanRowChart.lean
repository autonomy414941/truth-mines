/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ArchimedeanAffineBlocks
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Smooth final-pivot coordinates for the genuine mirabolic

The standard algebraic row section already used at the finite places
extends on the final-pivot chart into a real-smooth matrix section.
Only this single chart is needed to construct one common nonzero
Archimedean Whittaker test.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Matrix Set
open scoped Classical Matrix Matrix.Norms.Operator ContDiff
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {F : Type*} [NormedField F] [NormedAlgebra ℝ F] [FiniteDimensional ℝ F]
  [CompleteSpace F]

/-- The zero extension of a row to the final row of an otherwise zero matrix. -/
def lastRowLinear (m : ℕ) :
    (Fin (m+1)→F)→L[ℝ] Matrix (Fin (m+1)) (Fin (m+1)) F :=
  ({ toFun:=fun r=>Matrix.of fun i j=>Fin.lastCases (r j) (fun _=>0) i
     map_add':=by intro a b; ext i j; induction i using Fin.lastCases <;> simp
     map_smul':=by intro a b; ext i j; induction i using Fin.lastCases <;> simp } :
    (Fin (m+1)→F)→ₗ[ℝ] Matrix (Fin (m+1)) (Fin (m+1)) F).toContinuousLinearMap

/-- Use the existing row section on the open chart and a harmless unit
everywhere else. Its exterior values are multiplied by a zero cutoff
in smooth Fourier synthesis. -/
def lastPivotRowSection (m : ℕ) (r : Fin (m+1)→F) : Gn (m+1) F :=
  if h : r (Fin.last m)≠0 then lastRowSection (Fin.last m) ⟨r,h⟩ else 1

theorem lastPivotRowSection_row {m : ℕ} {r : Fin (m+1)→F}
    (hr : r (Fin.last m)≠0) : lastMatrixRow (lastPivotRowSection m r)=r := by
  rw [lastPivotRowSection,dite_eq_left hr]
  exact lastMatrixRow_lastRowSection _ _

theorem lastPivotRowSection_val {m : ℕ} {r : Fin (m+1)→F}
    (hr : r (Fin.last m)≠0) :
    (lastPivotRowSection m r).val=upperLeftLinear m (1:Matrix (Fin m) (Fin m) F)+lastRowLinear m r := by
  rw [lastPivotRowSection,dite_eq_left hr]
  ext i j
  change ((Matrix.updateRow 1 (Fin.last m) r).submatrix
    (Equiv.swap (Fin.last m) (Fin.last m)) id) i j=_
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.submatrix_apply,Matrix.updateRow_apply,Matrix.one_apply,upperLeftLinear,
      lastRowLinear,Fin.castSucc_ne_last,Ne.symm (Fin.castSucc_ne_last _)]

theorem lastPivotRowSection_identity (m : ℕ) :
    lastPivotRowSection m (lastMatrixRow (1:Gn (m+1) F))=1 := by
  have h : lastMatrixRow (1:Gn (m+1) F) (Fin.last m)=1 := by
    simp [lastMatrixRow,Matrix.one_apply]
  apply Units.ext
  rw [lastPivotRowSection_val (by rw [h]; exact one_ne_zero)]
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [lastMatrixRow,upperLeftLinear,lastRowLinear,Matrix.one_apply,
      Fin.castSucc_ne_last,Ne.symm (Fin.castSucc_ne_last _)]

theorem contDiffOn_lastPivotRowSection_val (m : ℕ) :
    ContDiffOn ℝ ∞ (fun r : Fin (m+1)→F=>(lastPivotRowSection m r).val)
      {r|r (Fin.last m)≠0} := by
  apply (contDiff_const.add (lastRowLinear (F:=F) m).contDiff).contDiffOn.congr
  intro r hr
  exact lastPivotRowSection_val hr

/-- Smooth inversion of the native matrix unit on this chart. -/
theorem contDiffOn_lastPivotRowSection_inv_val (m : ℕ) :
    ContDiffOn ℝ ∞ (fun r : Fin (m+1)→F=>((lastPivotRowSection m r)⁻¹).val)
      {r|r (Fin.last m)≠0} := by
  intro r hr
  have ho : IsOpen {r : Fin (m+1)→F|r (Fin.last m)≠0} :=
    isOpen_ne_fun (continuous_apply _) continuous_const
  have h := (contDiffOn_lastPivotRowSection_val (F:=F) m).contDiffAt (ho.mem_nhds hr)
  have hc := (contDiffAt_ringInverse ℝ (n:=∞) (lastPivotRowSection m r)).comp r h
  apply ContDiffAt.contDiffWithinAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [] with q
  exact (Ring.inverse_unit (lastPivotRowSection m q)).symm

end TruthMines.Core.NumberTheory.Automorphic.Global
end
