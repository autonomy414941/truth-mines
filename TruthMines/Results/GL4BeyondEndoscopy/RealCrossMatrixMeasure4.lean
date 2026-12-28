-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RealTwoBlockUnipotent4
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Two-by-two determinant-one cross-entry changes of measure -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure
open scoped Classical Matrix
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "V2" => Fin 2→ℝ
local notation "V4" => Fin 4→ℝ

def matrixFlat2Chart4 : M2 ≃ᵐ V4 :=
  ((MeasurableEquiv.finTwoArrow (α:=V2)).trans
    ((MeasurableEquiv.finTwoArrow (α:=ℝ)).prodCongr
      (MeasurableEquiv.finTwoArrow (α:=ℝ)))).trans realPairChart4.symm

theorem matrixFlat2Chart4_preserving : MeasurePreserving matrixFlat2Chart4 (realMatrixMeasure 2) volume :=
  (measurePreserving_realPairChart4.symm).comp
    (((volume_preserving_finTwoArrow ℝ).prod (volume_preserving_finTwoArrow ℝ)).comp
      (volume_preserving_finTwoArrow V2))

theorem matrixFlat2Chart4_apply (A : M2) :
    matrixFlat2Chart4 A=![A 0 0,A 0 1,A 1 0,A 1 1] := by
  funext i
  fin_cases i <;> rfl

theorem transpose2_measurePreserving4 :
    MeasurePreserving (Matrix.transpose : M2→M2) (realMatrixMeasure 2) (realMatrixMeasure 2) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 4=>ℝ) (Equiv.swap (1:Fin 4) 2)
  have hE : MeasurePreserving e volume volume := volume_measurePreserving_piCongrLeft _ _
  have he : Matrix.transpose=(matrixFlat2Chart4.symm : V4→M2) ∘ e ∘ matrixFlat2Chart4 := by
    funext A
    apply matrixFlat2Chart4.injective
    ext i
    fin_cases i <;> rfl
  rw [he]
  exact matrixFlat2Chart4_preserving.symm.comp (hE.comp matrixFlat2Chart4_preserving)

/-- Right multiplication by an actual orthogonal two-by-two matrix is a
measure-preserving change in the four free real cross entries. -/
theorem rightOrthogonalCross_preserving4 (k : orthInGL 2) :
    MeasurePreserving (fun X : M2=>X*k.val.val) (realMatrixMeasure 2) (realMatrixMeasure 2) := by
  let Y := Fin 2→Fin 2→ℝ
  let Q := k.val.val
  let T := Matrix.toLin' Qᵀ
  let P : Y→ₗ[ℝ]Y := LinearMap.pi (fun i : Fin 2=>T.comp (LinearMap.proj i))
  have hdet : P.det=Q.det^2 := by
    unfold P
    rw [LinearMap.det_pi]
    change (∏ _ : Fin 2,(Matrix.toLin' Qᵀ).det)=_
    simp [LinearMap.det_toLin',Matrix.det_transpose]
  have hdet0 : P.det≠0 := by rw [hdet]; exact pow_ne_zero _ k.val.det_ne_zero
  have he : (fun X : M2=>X*Q)=(P : Y→Y) := by
    funext X i j
    change (X*Q) i j=T (X i) j
    simp [T,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Matrix.mul_apply,mul_comm]
  rw [he]
  let μ : Measure Y := volume
  let : IsAddHaarMeasure (volume : Measure V2) := isAddHaarMeasure_volume_pi (Fin 2)
  let : IsAddHaarMeasure μ := by
    change IsAddHaarMeasure (Measure.pi fun _ : Fin 2=>(volume : Measure V2))
    infer_instance
  refine ⟨P.continuous_of_finiteDimensional.measurable,?_⟩
  change μ.map P=μ
  rw [map_linearMap_addHaar_eq_smul_addHaar μ (f:=P) hdet0,hdet,abs_inv,abs_pow,realBlockDetAbs4 k]
  simp

theorem leftOrthogonalCross_preserving4 (k : orthInGL 2) :
    MeasurePreserving (fun X : M2=>k.val.val*X) (realMatrixMeasure 2) (realMatrixMeasure 2) := by
  have hk : k.val⁻¹∈orthInGL 2 := (orthInGL 2).inv_mem k.property
  let k' : orthInGL 2 := ⟨k.val⁻¹,hk⟩
  have ht : k'.val.val=k.val.valᵀ := by
    change (k.val⁻¹).val=k.val.valᵀ
    have h := (Matrix.mem_orthogonalGroup_iff _ _).mp ((orthInGL_iff _ _).mp k.property)
    calc _ = (k.val⁻¹).val*(k.val.val*k.val.valᵀ) := by rw [h,mul_one]
      _ = _ := by rw [←mul_assoc,←Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
  have he : (fun X : M2=>k.val.val*X)=Matrix.transpose ∘ (fun X : M2=>X*k'.val.val) ∘ Matrix.transpose := by
    funext X
    simp [Function.comp_def,ht,Matrix.transpose_mul]
  rw [he]
  exact transpose2_measurePreserving4.comp ((rightOrthogonalCross_preserving4 k').comp transpose2_measurePreserving4)

theorem blockOrthogonalCross_preserving4 (k l : orthInGL 2) :
    MeasurePreserving (fun X : M2=>k.val.val*X*(l.val⁻¹).val) (realMatrixMeasure 2) (realMatrixMeasure 2) :=
  (rightOrthogonalCross_preserving4 ⟨l.val⁻¹,(orthInGL 2).inv_mem l.property⟩).comp
    (leftOrthogonalCross_preserving4 k)

end TruthMines.Results.GL4BeyondEndoscopy
