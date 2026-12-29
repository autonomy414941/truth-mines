-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.ComplexCartanFreeQuotient4
public import TruthMines.Results.GL4BeyondEndoscopy.RealCrossSylvester4
public import TruthMines.Results.GL4BeyondEndoscopy.FullQuarticRootCoverage4

/-! # Actual cross conjugation and its exact relation to the real quartic discriminant -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Classical ENNReal Matrix BigOperators
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "G2" => Gn 2 ℝ
local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ

def splitGL2_4 (a b : ℝˣ) : G2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![a.val,b.val]) (by
    rw [Matrix.det_diagonal,Fin.prod_univ_two]
    exact mul_ne_zero a.ne_zero b.ne_zero)

theorem mixedTorusHom4_block (a b : ℝˣ) (z : ℂˣ) :
    mixedTorusHom4 (a,b,z)=realBlockDiag4 (splitGL2_4 a b) (complexGL2_4 z) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem ellipticTorusHom4_block (z w : ℂˣ) :
    ellipticTorusHom4 (z,w)=realBlockDiag4 (complexGL2_4 z) (complexGL2_4 w) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem realCrossUnipotent4_conj_block (A B : G2) (X : M2) :
    (realCrossUnipotent4 X)⁻¹*realBlockDiag4 A B*realCrossUnipotent4 X=
      realPairBlockGL4 A B (crossSylvester4 A.val B.val X) := by
  rw [realCrossUnipotent4_inv]
  apply Units.ext
  change realPairBlockMat4 (1:M2) 1 (-X)*realPairBlockMat4 A.val B.val 0*
    realPairBlockMat4 1 1 X=_
  rw [realPairBlockMat4_mul,realPairBlockMat4_mul]
  simp [crossSylvester4,sub_eq_add_neg]
  rfl

theorem blockOrbitConj4 (A B g h : G2) (X : M2) (k : orthInGL 4) :
    (realBlockDiag4 g h*realCrossUnipotent4 X*k.val)⁻¹*realBlockDiag4 A B*
      (realBlockDiag4 g h*realCrossUnipotent4 X*k.val)=
      k.val⁻¹*realPairBlockGL4 (g⁻¹*A*g) (h⁻¹*B*h)
        (crossSylvester4 (g⁻¹*A*g).val (h⁻¹*B*h).val X)*k.val := by
  have he : (realBlockDiag4 g h)⁻¹*realBlockDiag4 A B*realBlockDiag4 g h=
      realBlockDiag4 (g⁻¹*A*g) (h⁻¹*B*h) := by
    simp only [realBlockDiag4_inv,realBlockDiag4_mul]
  calc
    _ = k.val⁻¹*((realCrossUnipotent4 X)⁻¹*
        ((realBlockDiag4 g h)⁻¹*realBlockDiag4 A B*realBlockDiag4 g h)*
          realCrossUnipotent4 X)*k.val := by group
    _ = _ := by rw [he,realCrossUnipotent4_conj_block]

theorem crossSylvester_mixed_det4 (a b : ℝˣ) (z : ℂˣ) :
    (crossSylvesterMatrix4 (splitGL2_4 a b).val (complexGL2_4 z).val).det=
      ((a.val-z.val.re)^2+z.val.im^2)*((b.val-z.val.re)^2+z.val.im^2) := by
  rw [crossSylvester_det4]
  simp [splitGL2_4,complexGL2_4,complexMat2_4,Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two]
  ring

theorem crossSylvester_elliptic_det4 (z w : ℂˣ) :
    (crossSylvesterMatrix4 (complexGL2_4 z).val (complexGL2_4 w).val).det=
      ((z.val.re-w.val.re)^2+(z.val.im-w.val.im)^2)*
        ((z.val.re-w.val.re)^2+(z.val.im+w.val.im)^2) := by
  rw [crossSylvester_det4]
  simp [complexGL2_4,complexMat2_4,Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two]
  ring

/-- All three internal and cross gaps are genuine factors of the square
root of the discriminant, not coefficient-dependent estimates. -/
theorem mixedDisc_sqrt_cross4 (a b : ℝˣ) (z : ℂˣ) (u : Fin 3→ℝ) (c : ℝ)
    (h : (mixedTorusHom4 (a,b,z)).val.charpoly=steinbergCharPoly 4 u c) :
    Real.sqrt |quarticDiscPoly u c| =
      2*|a.val-b.val| *|z.val.im| *
      |(crossSylvesterMatrix4 (splitGL2_4 a b).val (complexGL2_4 z).val).det| := by
  have hp : fullQuarticPolynomial4 (fullQuarticVieta4 false true ![a.val,b.val,z.val.re,|z.val.im|])=
      fullQuarticPolynomial4 (fun i : Fin 4=>if hi : i.val<3 then u ⟨i.val,hi⟩ else c) := by
    rw [fullQuarticVieta_mixed_poly4]
    change _=steinbergCharPoly 4 (fun i : Fin 3=>if hi : i.castSucc.val<3 then u ⟨i.castSucc.val,hi⟩ else c) (if hi : (3:Fin 4).val<3 then u ⟨(3:Fin 4).val,hi⟩ else c)
    simp [h] <;> exact h
  have he := fullQuarticPolynomial4_injective hp
  have hD := fullQuarticDisc_mixed4 a.val b.val z.val.re |z.val.im|
  rw [he] at hD
  simp [fullDisc4,sq_abs] at hD
  rw [hD,abs_neg,abs_of_nonneg (sq_nonneg _),Real.sqrt_sq_eq_abs,crossSylvester_mixed_det4]
  simp [abs_mul,abs_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2),sq_abs]
  ring

theorem ellipticDisc_sqrt_cross4 (z w : ℂˣ) (u : Fin 3→ℝ) (c : ℝ)
    (h : (ellipticTorusHom4 (z,w)).val.charpoly=steinbergCharPoly 4 u c) :
    Real.sqrt |quarticDiscPoly u c| =
      4*|z.val.im| *|w.val.im| *
      |(crossSylvesterMatrix4 (complexGL2_4 z).val (complexGL2_4 w).val).det| := by
  have hp : fullQuarticPolynomial4 (fullQuarticVieta4 true true ![z.val.re,|z.val.im|,w.val.re,|w.val.im|])=
      fullQuarticPolynomial4 (fun i : Fin 4=>if hi : i.val<3 then u ⟨i.val,hi⟩ else c) := by
    rw [fullQuarticVieta_elliptic_poly4]
    change _=steinbergCharPoly 4 (fun i : Fin 3=>if hi : i.castSucc.val<3 then u ⟨i.castSucc.val,hi⟩ else c) (if hi : (3:Fin 4).val<3 then u ⟨(3:Fin 4).val,hi⟩ else c)
    simp [h] <;> exact h
  have he := fullQuarticPolynomial4_injective hp
  have hD := fullQuarticDisc_elliptic4 z.val.re |z.val.im| w.val.re |w.val.im|
  rw [he] at hD
  simp [fullDisc4] at hD
  rw [hD,abs_of_nonneg (sq_nonneg _),Real.sqrt_sq_eq_abs,crossSylvester_elliptic_det4]
  have heq : ((z.val.re-w.val.re)^2+(|z.val.im|-|w.val.im|)^2)*
      ((z.val.re-w.val.re)^2+(|z.val.im|+|w.val.im|)^2)=
      ((z.val.re-w.val.re)^2+(z.val.im-w.val.im)^2)*
      ((z.val.re-w.val.re)^2+(z.val.im+w.val.im)^2) := by
    calc
      _ = ((z.val.re-w.val.re)^2+|z.val.im|^2+|w.val.im|^2)^2-4*|z.val.im|^2*|w.val.im|^2 := by ring
      _ = _ := by rw [sq_abs,sq_abs]; ring
  rw [show 4*|z.val.im| *|w.val.im| *((z.val.re-w.val.re)^2+(|z.val.im|-|w.val.im|)^2)*
      ((z.val.re-w.val.re)^2+(|z.val.im|+|w.val.im|)^2)=
      4*|z.val.im| *|w.val.im| *(((z.val.re-w.val.re)^2+(|z.val.im|-|w.val.im|)^2)*
      ((z.val.re-w.val.re)^2+(|z.val.im|+|w.val.im|)^2)) by ring,heq,abs_mul]
  rw [abs_of_nonneg (by positivity : 0≤4*|z.val.im| *|w.val.im|)]

end TruthMines.Results.GL4BeyondEndoscopy
