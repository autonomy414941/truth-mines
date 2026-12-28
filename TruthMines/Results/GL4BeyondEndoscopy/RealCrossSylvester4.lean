-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RealCrossMatrixMeasure4

/-! # The actual cross Sylvester determinant and its Haar Jacobian

This is the cross-root portion of the Weyl discriminant. It is invariant
under arbitrary changes of the two internal orbital representatives.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory
open scoped Classical Matrix ENNReal
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "V4" => Fin 4→ℝ

def crossSylvesterMatrix4 (A B : M2) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![A 0 0-B 0 0,-B 1 0,A 0 1,0;
     -B 0 1,A 0 0-B 1 1,0,A 0 1;
     A 1 0,0,A 1 1-B 0 0,-B 1 0;
     0,A 1 0,-B 0 1,A 1 1-B 1 1]

def crossSylvester4 (A B : M2) (X : M2) : M2 := A*X-X*B

theorem crossSylvester_flat4 (A B X : M2) :
    matrixFlat2Chart4 (crossSylvester4 A B X) =
      (crossSylvesterMatrix4 A B).mulVec (matrixFlat2Chart4 X) := by
  rw [matrixFlat2Chart4_apply,matrixFlat2Chart4_apply]
  ext i
  fin_cases i <;> simp [crossSylvester4,crossSylvesterMatrix4,Matrix.mulVec,dotProduct,
    Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_four] <;> ring

/-- Classical quadratic resultant formula, with no eigenvalue existence
or simplicity anywhere in this algebraic identity. -/
theorem crossSylvester_det4 (A B : M2) :
    (crossSylvesterMatrix4 A B).det=
      (A.det-B.det)^2+(A.trace-B.trace)*(A.trace*B.det-B.trace*A.det) := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [Matrix.det_fin_three,Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two,
    crossSylvesterMatrix4,Matrix.submatrix,Fin.succAbove]
  ring

theorem crossSylvester_det_conj4 (A B : M2) (g h : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
    (crossSylvesterMatrix4 ((g⁻¹).val*A*g.val) ((h⁻¹).val*B*h.val)).det=
      (crossSylvesterMatrix4 A B).det := by
  rw [crossSylvester_det4,crossSylvester_det4]
  have hd (T : M2) (s : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
      ((s⁻¹).val*T*s.val).det=T.det := by
    rw [Matrix.det_mul,Matrix.det_mul]
    have he : (s⁻¹).val.det*s.val.det=1 := by
      rw [←Matrix.det_mul,←Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.det_one]
    calc _ = ((s⁻¹).val.det*s.val.det)*T.det := by ring
      _ = _ := by rw [he,one_mul]
  have ht (T : M2) (s : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
      ((s⁻¹).val*T*s.val).trace=T.trace := by
    rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,←Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]
  rw [hd,hd,ht,ht]

/-- The genuine free cross-matrix Lebesgue change of variables. -/
theorem crossSylvester_map_volume4 (A B : M2) (h : (crossSylvesterMatrix4 A B).det≠0) :
    (realMatrixMeasure 2).map (crossSylvester4 A B)=
      ENNReal.ofReal |(crossSylvesterMatrix4 A B).det⁻¹| • realMatrixMeasure 2 := by
  let e := matrixFlat2Chart4
  let T := Matrix.toLin' (crossSylvesterMatrix4 A B)
  have he : crossSylvester4 A B=(e.symm : V4→M2) ∘ T ∘ e := by
    funext X
    apply e.injective
    rw [Function.comp_apply,e.apply_symm_apply,Function.comp_apply]
    exact crossSylvester_flat4 A B X
  rw [he,←Measure.map_map e.symm.measurable (by fun_prop),←Measure.map_map (by fun_prop) e.measurable,
    matrixFlat2Chart4_preserving.map_eq,Real.map_matrix_volume_pi_eq_smul_volume_pi h,
    Measure.map_smul,matrixFlat2Chart4_preserving.symm.map_eq]
  exact e.symm.measurable.aemeasurable

end TruthMines.Results.GL4BeyondEndoscopy
