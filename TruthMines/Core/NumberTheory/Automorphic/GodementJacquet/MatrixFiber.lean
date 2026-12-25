/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.SpectralWeight

/-! A fixed last-row fibre of the genuine matrix kernel. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set NumberField
open scoped ENNReal
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Rows" => Fin n → Fin (n + 1) → Fv

/-- The square matrix assembled from its independent upper rows and its
specified last row. -/
def appendLastRow (r : Fin (n + 1) → Fv) (U : Rows) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Fv :=
  Fin.snoc U r

@[simp] theorem appendLastRow_upper (r : Fin (n + 1) → Fv) (U : Rows) (i : Fin n) :
    appendLastRow v r U i.castSucc = U i := by simp [appendLastRow]

@[simp] theorem appendLastRow_bottom (r : Fin (n + 1) → Fv) (U : Rows) :
    appendLastRow v r U (Fin.last n) = r := by simp [appendLastRow]

theorem appendLastRow_mul (r : Fin (n + 1) → Fv) (U : Rows)
    (k : FinitePlaceGL (n + 1) v) :
    appendLastRow v r U * k.val =
      appendLastRow v (rowRightEquiv v k r) (fun i => rowRightEquiv v k (U i)) := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  · simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem appendLastRow_single (a : Fv) (U : Rows) :
    appendLastRow v (Pi.single (Fin.last n) a) U =
      trailingBlock (Matrix.of (fun i j : Fin n => U i j.castSucc)) (fun i => U i (Fin.last n)) a := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Fin.castSucc_ne_last]

theorem measurePreserving_appendLastRow :
    MeasurePreserving (fun p : (Fin (n + 1) → Fv) × Rows => appendLastRow v p.1 p.2)
      ((rowUnitProbability v (n + 1)).prod
        (Measure.pi (fun _ : Fin n => rowUnitProbability v (n + 1))))
      (matrixUnitProbability v (n + 1)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin (n + 1) → Fv) (Fin.last n)
  have hc : (fun p : (Fin (n + 1) → Fv) × Rows => appendLastRow v p.1 p.2) =
      (e.symm : ((Fin (n + 1) → Fv) × Rows) → Matrix (Fin (n + 1)) (Fin (n + 1)) Fv) := by
    funext p
    change Fin.snoc p.2 p.1 =
      @Fin.insertNth n (fun _ => Fin (n + 1) → Fv) (Fin.last n) p.1 p.2
    exact (Fin.insertNth_last' p.1 p.2).symm
  rw [hc]
  exact MeasurePreserving.symm e (measurePreserving_matrixUnitProbability_split v n)

/-- The true rank recursion includes singular upper-left matrices by zero
extension; there is no inverse chosen on such a matrix. -/
theorem matrixVectorKernel_trailingBlock_general (α : Fin (n + 1) → ℂˣ) (s : ℂ)
    (A : Matrix (Fin n) (Fin n) Fv) (b : Fin n → Fv) (a : Fvˣ) :
    matrixVectorKernel v α s (trailingBlock A b a) =
      matrixVectorKernel v (fun i => α i.castSucc) s A *
        (shellWeight v (n + 1) (α (Fin.last n)) s (v.ord a) : ℂ) := by
  by_cases h : A.det = 0
  · rw [matrixVectorKernel_of_det_eq_zero v α s _ (by simp [trailingBlock_det, h]),
      matrixVectorKernel_of_det_eq_zero v (fun i => α i.castSucc) s A h, zero_mul]
  · exact matrixVectorKernel_trailingBlock v α s (Matrix.GeneralLinearGroup.mkOfDetNeZero A h) b a

/-- The zero extension retains right hyperspecial invariance on all matrices. -/
theorem matrixVectorKernel_mul_right_integral (α : Fin n → ℂˣ) (s : ℂ)
    (A : Matrix (Fin n) (Fin n) Fv) (k : finitePlaceIntegralSubgroup n v) :
    matrixVectorKernel v α s (A * k.val.val) = matrixVectorKernel v α s A := by
  by_cases h : A.det = 0
  · rw [matrixVectorKernel_of_det_eq_zero v α s _ (by simp [Matrix.det_mul, h]),
      matrixVectorKernel_of_det_eq_zero v α s _ h]
  · let g : FinitePlaceGL n v := Matrix.GeneralLinearGroup.mkOfDetNeZero A h
    change matrixVectorKernel v α s (g * k.val).val = matrixVectorKernel v α s g.val
    rw [matrixVectorKernel_val_rankWeight, matrixVectorKernel_val_rankWeight]
    have hdet : v.ord (g * k.val).det = v.ord g.det := by
      rw [map_mul]
      have ho : v.ord (g.det * k.val.det) = v.ord g.det + v.ord k.val.det := map_mul v.ordHom _ _
      rw [ho, determinant_order_eq_zero_of_integral v k.val k.property, add_zero]
    have hg := sphericalValue_mul_left_right v α (normalizedSphericalVector v α)
      (1 : upperBorel (F := Fv) n) g k
    rw [hdet]
    simpa using congrArg (fun c : ℂ => c * (rankWeight v n (v.ord g.det) s : ℂ)) hg

/-- The last-row fibre with every entry zero has vanishing kernel. -/
theorem matrixVectorKernel_appendLastRow_zero (α : Fin (n + 1) → ℂˣ) (s : ℂ) (U : Rows) :
    matrixVectorKernel v α s (appendLastRow v 0 U) = 0 := by
  apply matrixVectorKernel_of_det_eq_zero
  apply Matrix.det_eq_zero_of_row_eq_zero (i := Fin.last n)
  simp

theorem measurePreserving_fiber_rotate (k : finitePlaceIntegralSubgroup (n + 1) v) :
    MeasurePreserving (fun U : Rows => fun i : Fin n => rowRightEquiv v k.val (U i))
      (Measure.pi (fun _ : Fin n => rowUnitProbability v (n + 1)))
      (Measure.pi (fun _ : Fin n => rowUnitProbability v (n + 1))) :=
  measurePreserving_pi _ _ (fun _ => measurePreserving_rowUnitProbability_right v k)

theorem measurePreserving_fiber_truncate :
    MeasurePreserving (fun U : Rows => (fun i j : Fin n => U i j.castSucc))
      (Measure.pi (fun _ : Fin n => rowUnitProbability v (n + 1))) (matrixUnitProbability v n) :=
  measurePreserving_pi _ _ (fun _ => measurePreserving_rowUnitProbability_truncate v n)

/-- For one fixed actual row, any suitable pivot gives a pointwise
lower-rank factorization after translating only its remaining rows. -/
theorem matrixVectorKernel_fixed_row (α : Fin (n + 1) → ℂˣ) (s : ℂ)
    (r : Fin (n + 1) → Fv) (U : Rows) (k : finitePlaceIntegralSubgroup (n + 1) v) (a : Fvˣ)
    (hpivot : r ᵥ* k.val.val = Pi.single (Fin.last n) (a : Fv)) :
    matrixVectorKernel v α s (appendLastRow v r U) =
      matrixVectorKernel v (fun i => α i.castSucc) s
        (Matrix.of (fun i j : Fin n => rowRightEquiv v k.val (U i) j.castSucc)) *
        (shellWeight v (n + 1) (α (Fin.last n)) s (v.ord a) : ℂ) := by
  rw [← matrixVectorKernel_mul_right_integral v α s (appendLastRow v r U) k,
    appendLastRow_mul, rowRightEquiv_apply, hpivot, appendLastRow_single]
  exact matrixVectorKernel_trailingBlock_general v α s
    (Matrix.of (fun i j : Fin n => rowRightEquiv v k.val (U i) j.castSucc))
    (fun i => rowRightEquiv v k.val (U i) (Fin.last n)) a

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
