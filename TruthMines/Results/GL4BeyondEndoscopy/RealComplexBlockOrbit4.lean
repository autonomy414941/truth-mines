-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RealComplexBlockHaar4

/-! # Explicit genuine nonreal two-by-two orbit coordinates

After the left complex scalar has been integrated out, the internal
conjugation is by an orthogonal factor, one positive ratio and one
upper entry. The variables v=|Im z| t and u=v x yield the standard
matrix entries and remove the internal discriminant factor.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Classical ENNReal Matrix BigOperators
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.LinearAlgebra.GeneralLinear

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "G2" => Gn 2 ℝ

def complexMat2_4 (z : ℂ) : M2 := !![z.re,-z.im;z.im,z.re]

theorem complexMat2_4_det (z : ℂ) : (complexMat2_4 z).det=‖z‖^2 := by
  rw [Matrix.det_fin_two,Complex.sq_norm,Complex.normSq_apply]
  simp [complexMat2_4]

def complexGL2_4 (z : ℂˣ) : G2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (complexMat2_4 z.val) (by
    rw [complexMat2_4_det]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr z.ne_zero))

def rotationJ2_4 : M2 := !![0,-1;1,0]

theorem complexMat2_4_eq (z : ℂ) : complexMat2_4 z=z.re • (1:M2)+z.im • rotationJ2_4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [complexMat2_4,rotationJ2_4]

theorem orthogonal_conjJ4 (k : orthInGL 2) :
    (k.val⁻¹).val*rotationJ2_4*k.val.val=k.val.val.det • rotationJ2_4 := by
  have h := (Matrix.mem_orthogonalGroup_iff _ _).mp ((orthInGL_iff _ _).mp k.property)
  have ht : (k.val⁻¹).val=k.val.valᵀ := by
    calc _ = (k.val⁻¹).val*(k.val.val*k.val.valᵀ) := by rw [h,mul_one]
      _ = _ := by rw [←mul_assoc,←Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
  rw [ht]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationJ2_4,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two] <;> ring

theorem complexGL2_orth_conj4 (z : ℂˣ) (k : orthInGL 2) :
    (k.val⁻¹).val*(complexGL2_4 z).val*k.val.val=
      z.val.re • (1:M2)+(z.val.im*k.val.val.det) • rotationJ2_4 := by
  change (k.val⁻¹).val*complexMat2_4 z.val*k.val.val=_
  rw [complexMat2_4_eq,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    ←Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.mul_smul,Matrix.smul_mul,orthogonal_conjJ4,
    smul_smul]

def blockRatioGL2_4 (t : ℝ) (ht : 0<t) : G2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![t,0;0,1] (by simp [Matrix.det_fin_two,ht.ne'])

theorem blockRatioGL2_inv4 (t : ℝ) (ht : 0<t) :
    (blockRatioGL2_4 t ht).inv=!![t⁻¹,0;0,1] := by
  have h : (blockRatioGL2_4 t ht).val*!![t⁻¹,0;0,1]=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blockRatioGL2_4,Matrix.mul_apply,Fin.sum_univ_two,ht.ne']
  calc _ = (blockRatioGL2_4 t ht).inv*((blockRatioGL2_4 t ht).val*!![t⁻¹,0;0,1]) := by rw [h,mul_one]
    _ = _ := by rw [←mul_assoc,(blockRatioGL2_4 t ht).inv_val,one_mul]

def complexBlockConj4 (z : ℂˣ) (k : orthInGL 2) (t : ℝ) (ht : 0<t) (x : ℝ) : G2 :=
  let g := k.val*blockRatioGL2_4 t ht*realUpper2 x
  g⁻¹*complexGL2_4 z*g

/-- Actual matrix entries in the ratio and upper position before the
change to (u,v). -/
theorem complexBlockConj4_entries (z : ℂˣ) (k : orthInGL 2) (t : ℝ) (ht : 0<t) (x : ℝ) :
    let a := z.val.re
    let b := z.val.im*k.val.val.det
    (complexBlockConj4 z k t ht x).val=
      !![a-b*t*x,-b/t-b*t*x^2;
          b*t,a+b*t*x] := by
  dsimp only [complexBlockConj4]
  simp only [_root_.mul_inv_rev,Units.val_mul]
  rw [show (realUpper2 x)⁻¹=realUpper2 (-x) from realUpper2_inv x]
  rw [show (blockRatioGL2_4 t ht)⁻¹.val=!![t⁻¹,0;0,1] from blockRatioGL2_inv4 t ht]
  have h := complexGL2_orth_conj4 z k
  rw [show (realUpper2 (-x)).val*(!![t⁻¹,0;0,1]*(k.val⁻¹).val)*(complexGL2_4 z).val*
      (k.val.val*(blockRatioGL2_4 t ht).val*(realUpper2 x).val)=
        (realUpper2 (-x)).val*!![t⁻¹,0;0,1]*
          ((k.val⁻¹).val*(complexGL2_4 z).val*k.val.val)*
          (blockRatioGL2_4 t ht).val*(realUpper2 x).val by simp only [mul_assoc],h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [realUpper2,blockRatioGL2_4,rotationJ2_4,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.one_apply,
    Fin.sum_univ_two,smul_eq_mul,div_eq_mul_inv] <;> field_simp [ht.ne'] <;> ring

/-- Lower positive magnitude v and diagonal displacement u are the two
free noncompact internal variables. This is a coordinate identity for
the actual conjugation, including orientation reversal in O(2). -/
theorem complexBlockConj4_uv (z : ℂˣ) (k : orthInGL 2) (t : ℝ) (ht : 0<t) (x : ℝ)
    (hb : z.val.im≠0) :
    let a := z.val.re
    let y := z.val.im
    let v := |y| * t
    let u := v*x
    let s := y/|y| * k.val.val.det
    (complexBlockConj4 z k t ht x).val=!![a-s*u,-s*(y^2+u^2)/v;s*v,a+s*u] := by
  dsimp only
  rw [complexBlockConj4_entries]
  ext i j
  have hy := abs_pos.mpr hb
  have hsq := sq_abs z.val.im
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hy.ne',ht.ne'] <;> ring_nf
  rw [hsq]

end TruthMines.Results.GL4BeyondEndoscopy
