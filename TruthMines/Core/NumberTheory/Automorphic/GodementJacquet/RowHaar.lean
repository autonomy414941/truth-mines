/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.RowVolume
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.LocalRowJacobian
public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.IntegralMatrix
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.LinearAlgebra.Matrix.Transvection

import Mathlib.MeasureTheory.Group.LIntegral

/-! The Haar multiplier of a linear automorphism of a finite-place row. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set NumberField TopologicalSpace
open scoped ENNReal Pointwise
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v

/-- Actual right multiplication of a row by a local general-linear element. -/
def rowRightEquiv (g : Gv) : (Fin n → Fv) ≃ₗ[Fv] Fin n → Fv :=
  Matrix.toLinearEquivRight'OfInv g.inv_mul g.mul_inv

@[simp] theorem rowRightEquiv_apply (g : Gv) (r : Fin n → Fv) :
    rowRightEquiv v g r = r ᵥ* g.val := rfl

theorem rowRightEquiv_apply_mul (g h : Gv) (r : Fin n → Fv) :
    rowRightEquiv v (g * h) r = rowRightEquiv v h (rowRightEquiv v g r) := by
  simp only [rowRightEquiv_apply, Units.val_mul, Matrix.vecMul_vecMul]

instance rowMeasure_sigmaFinite (n : ℕ) : SigmaFinite (rowMeasure v n) := by
  unfold rowMeasure
  infer_instance

instance rowMeasure_isAddHaar (n : ℕ) : IsAddHaarMeasure (rowMeasure v n) := by
  unfold rowMeasure
  infer_instance

theorem rowBall_zero_mem_iff (r : Fin n → Fv) :
    r ∈ rowBall v n 0 ↔ ∀ i, r i ∈ (Place.subring (Place.fin v) : Set Fv) := by
  simp [rowBall, coordinateBall]

theorem rowRight_preserves_integer (g : Gv)
    (hg : g ∈ finitePlaceIntegralSubgroup n v) {r : Fin n → Fv}
    (hr : r ∈ rowBall v n 0) :
    rowRightEquiv v g r ∈ rowBall v n 0 := by
  apply (rowBall_zero_mem_iff v _).2
  intro j
  have h := Minuscule.hasIntegralEntries_of_integralGroup v ⟨g,hg⟩
  change (∑ i, r i * g.val i j) ∈ (Place.subring (Place.fin v) : Set Fv)
  exact (Place.subring (Place.fin v)).sum_mem
    (fun i _ => (Place.subring (Place.fin v)).mul_mem ((rowBall_zero_mem_iff v r).1 hr i) (h i j))

/-- Inverse Tate module of the determinant, read as a nonnegative measure scalar. -/
def determinantInverseModule (A : Matrix (Fin n) (Fin n) Fv) : ℝ≥0∞ :=
  ENNReal.ofReal (((Place.fin v).moduleCharacter A.det)⁻¹)

theorem determinantInverseModule_mul (A B : Matrix (Fin n) (Fin n) Fv) :
    determinantInverseModule v (A * B) =
      determinantInverseModule v A * determinantInverseModule v B := by
  unfold determinantInverseModule
  rw [Matrix.det_mul, map_mul, mul_inv,
    ENNReal.ofReal_mul (inv_nonneg.mpr ((Place.fin v).moduleCharacter_nonneg _))]

/-- The actual finite-place row change of variables, with the normalized
Tate module (rather than the underlying norm on the completion). -/
theorem map_rowMeasure_right (g : Gv) :
    (rowMeasure v n).map (rowRightEquiv v g) =
      determinantInverseModule v g.val • rowMeasure v n := by
  have h := AdelicPoisson.map_vectorHaar_toLin (Place.fin v) g.valᵀ
    (by simpa using g.det_ne_zero) (rowMeasure v n)
  change _ = determinantInverseModule v g.valᵀ • rowMeasure v n at h
  rw [determinantInverseModule, Matrix.det_transpose] at h
  have he : (Matrix.toLin' g.valᵀ : (Fin n → Fv) → (Fin n → Fv)) =
      (rowRightEquiv v g : (Fin n → Fv) → (Fin n → Fv)) := by
    funext x
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, rowRightEquiv_apply]
    exact Matrix.mulVec_transpose _ _
  rw [he] at h
  exact h

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
