-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticRootGapBounds4
public import TruthMines.Results.GL4BeyondEndoscopy.RealCrossSylvester4

/-! # The unrestricted real Vieta Jacobian on all quartic signatures

Pair the four roots into two real quadratics. Their coefficient-product
map has determinant equal to the quadratic resultant; each pair-root
map contributes either one real-root difference or four times the
positive imaginary part. This is the exact unrestricted all-signature
Vieta Jacobian, not a constrained split-only calculation.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix
open scoped Classical Matrix BigOperators

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V4" => Fin 4→ℝ

def quadraticProductCoeff4 (q : V4) : V4 :=
  ![q 0+q 2,q 1+q 0*q 2+q 3,q 0*q 3+q 2*q 1,q 1*q 3]

def quadraticProductDiffMat4 (q : V4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,1,0;q 2,1,q 0,1;q 3,q 2,q 1,q 0;0,q 3,0,q 1]

def quadraticProductDiff4 (q : V4) : V4→L[ℝ]V4 :=
  (Matrix.toLin' (quadraticProductDiffMat4 q)).toContinuousLinearMap

private def projVieta4 (i : Fin 4) : V4→L[ℝ]ℝ := ContinuousLinearMap.proj i

theorem quadraticProduct_hasFDerivAt4 (q : V4) :
    HasFDerivAt quadraticProductCoeff4 (quadraticProductDiff4 q) q := by
  have h0 := (projVieta4 0).hasFDerivAt (x:=q)
  have h1 := (projVieta4 1).hasFDerivAt (x:=q)
  have h2 := (projVieta4 2).hasFDerivAt (x:=q)
  have h3 := (projVieta4 3).hasFDerivAt (x:=q)
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · exact (h0.add h2).congr_fderiv (by
      ext v
      simp [projVieta4,quadraticProductDiff4,quadraticProductDiffMat4,Matrix.toLin'_apply,
        Matrix.mulVec,dotProduct,Fin.sum_univ_four])
  · exact ((h1.add (h0.mul h2)).add h3).congr_fderiv (by
      ext v
      simp [projVieta4,quadraticProductDiff4,quadraticProductDiffMat4,Matrix.toLin'_apply,
        Matrix.mulVec,dotProduct,Fin.sum_univ_four,ContinuousLinearMap.toSpanSingleton_apply]
      ring)
  · exact ((h0.mul h3).add (h2.mul h1)).congr_fderiv (by
      ext v
      simp [projVieta4,quadraticProductDiff4,quadraticProductDiffMat4,Matrix.toLin'_apply,
        Matrix.mulVec,dotProduct,Fin.sum_univ_four,ContinuousLinearMap.toSpanSingleton_apply]
      ring)
  · exact (h1.mul h3).congr_fderiv (by
      ext v
      simp [projVieta4,quadraticProductDiff4,quadraticProductDiffMat4,Matrix.toLin'_apply,
        Matrix.mulVec,dotProduct,Fin.sum_univ_four,ContinuousLinearMap.toSpanSingleton_apply]
      ring)

theorem quadraticProductDiff_det4 (q : V4) :
    (quadraticProductDiff4 q).det=(q 1-q 3)^2+(q 0-q 2)*(q 0*q 3-q 2*q 1) := by
  change (Matrix.toLin' (quadraticProductDiffMat4 q)).det=_
  rw [LinearMap.det_toLin',Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [quadraticProductDiffMat4,Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove]
  ring

/-- False indicates a pair of real roots; true indicates a nonreal
conjugate pair encoded by real and imaginary parts. -/
def quadraticRootPair4 (τ : Bool) (a b : ℝ) : ℝ×ℝ :=
  if τ then (2*a,a^2+b^2) else (a+b,a*b)

def quarticPairCoeff4 (τ₁ τ₂ : Bool) (x : V4) : V4 :=
  let p := quadraticRootPair4 τ₁ (x 0) (x 1)
  let q := quadraticRootPair4 τ₂ (x 2) (x 3)
  ![p.1,p.2,q.1,q.2]

def quarticPairDiffMat4 (τ₁ τ₂ : Bool) (x : V4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![if τ₁ then 2 else 1,if τ₁ then 0 else 1,0,0;
      if τ₁ then 2*x 0 else x 1,if τ₁ then 2*x 1 else x 0,0,0;
      0,0,if τ₂ then 2 else 1,if τ₂ then 0 else 1;
      0,0,if τ₂ then 2*x 2 else x 3,if τ₂ then 2*x 3 else x 2]

def quarticPairDiff4 (τ₁ τ₂ : Bool) (x : V4) : V4→L[ℝ]V4 :=
  (Matrix.toLin' (quarticPairDiffMat4 τ₁ τ₂ x)).toContinuousLinearMap

theorem quarticPair_hasFDerivAt4 (τ₁ τ₂ : Bool) (x : V4) :
    HasFDerivAt (quarticPairCoeff4 τ₁ τ₂) (quarticPairDiff4 τ₁ τ₂ x) x := by
  have h0 := (projVieta4 0).hasFDerivAt (x:=x)
  have h1 := (projVieta4 1).hasFDerivAt (x:=x)
  have h2 := (projVieta4 2).hasFDerivAt (x:=x)
  have h3 := (projVieta4 3).hasFDerivAt (x:=x)
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · cases τ₁
    · apply (h0.add h1).congr_fderiv
      ext v
      cases τ₂ <;> simp [projVieta4,quarticPairDiff4,quarticPairDiffMat4,Matrix.toLin'_apply,
        Matrix.mulVec,dotProduct,Fin.sum_univ_four]
    · apply (h0.const_mul 2).congr_fderiv
      ext v
      cases τ₂ <;> simp [projVieta4,quarticPairDiff4,quarticPairDiffMat4,Matrix.toLin'_apply,
        Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  · cases τ₁
    · apply (h0.mul h1).congr_fderiv
      ext v
      cases τ₂ <;> simp [projVieta4,quarticPairDiff4,quarticPairDiffMat4,Matrix.toLin'_apply,
        Matrix.mulVec,dotProduct,Fin.sum_univ_four,ContinuousLinearMap.toSpanSingleton_apply] <;> ring
    · apply ((h0.pow 2).add (h1.pow 2)).congr_fderiv
      ext v
      cases τ₂ <;> simp [projVieta4,quarticPairDiff4,quarticPairDiffMat4,Matrix.toLin'_apply,
        Matrix.mulVec,dotProduct,Fin.sum_univ_four,ContinuousLinearMap.toSpanSingleton_apply] <;> ring
  · cases τ₂
    · apply (h2.add h3).congr_fderiv
      ext v
      cases τ₁ <;> simp [projVieta4,quarticPairDiff4,quarticPairDiffMat4,Matrix.toLin'_apply,
        Matrix.mulVec,dotProduct,Fin.sum_univ_four]
    · apply (h2.const_mul 2).congr_fderiv
      ext v
      cases τ₁ <;> simp [projVieta4,quarticPairDiff4,quarticPairDiffMat4,Matrix.toLin'_apply,
        Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  · cases τ₂
    · apply (h2.mul h3).congr_fderiv
      ext v
      cases τ₁ <;> simp [projVieta4,quarticPairDiff4,quarticPairDiffMat4,Matrix.toLin'_apply,
        Matrix.mulVec,dotProduct,Fin.sum_univ_four,ContinuousLinearMap.toSpanSingleton_apply] <;> ring
    · apply ((h2.pow 2).add (h3.pow 2)).congr_fderiv
      ext v
      cases τ₁ <;> simp [projVieta4,quarticPairDiff4,quarticPairDiffMat4,Matrix.toLin'_apply,
        Matrix.mulVec,dotProduct,Fin.sum_univ_four,ContinuousLinearMap.toSpanSingleton_apply] <;> ring

theorem quarticPairDiff_det4 (τ₁ τ₂ : Bool) (x : V4) :
    (quarticPairDiff4 τ₁ τ₂ x).det=
      (if τ₁ then 4*x 1 else x 0-x 1)*(if τ₂ then 4*x 3 else x 2-x 3) := by
  change (Matrix.toLin' (quarticPairDiffMat4 τ₁ τ₂ x)).det=_
  rw [LinearMap.det_toLin',Matrix.det_succ_row_zero,Fin.sum_univ_four]
  cases τ₁ <;> cases τ₂ <;> norm_num [quarticPairDiffMat4,Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove] <;> ring

def fullQuarticVieta4 (τ₁ τ₂ : Bool) (x : V4) : V4 :=
  quadraticProductCoeff4 (quarticPairCoeff4 τ₁ τ₂ x)

def fullQuarticVietaDiff4 (τ₁ τ₂ : Bool) (x : V4) : V4→L[ℝ]V4 :=
  (quadraticProductDiff4 (quarticPairCoeff4 τ₁ τ₂ x)).comp (quarticPairDiff4 τ₁ τ₂ x)

theorem fullQuarticVieta_hasFDerivAt4 (τ₁ τ₂ : Bool) (x : V4) :
    HasFDerivAt (fullQuarticVieta4 τ₁ τ₂) (fullQuarticVietaDiff4 τ₁ τ₂ x) x :=
  (quadraticProduct_hasFDerivAt4 _).comp x (quarticPair_hasFDerivAt4 τ₁ τ₂ x)

theorem fullQuarticVietaDiff_det4 (τ₁ τ₂ : Bool) (x : V4) :
    let q := quarticPairCoeff4 τ₁ τ₂ x
    (fullQuarticVietaDiff4 τ₁ τ₂ x).det=
      ((q 1-q 3)^2+(q 0-q 2)*(q 0*q 3-q 2*q 1))*
        ((if τ₁ then 4*x 1 else x 0-x 1)*(if τ₂ then 4*x 3 else x 2-x 3)) := by
  dsimp only
  change ((quadraticProductDiff4 _).toLinearMap.comp (quarticPairDiff4 τ₁ τ₂ x).toLinearMap).det=_
  rw [LinearMap.det_comp]
  change (quadraticProductDiff4 _).det*(quarticPairDiff4 τ₁ τ₂ x).det=_
  rw [quadraticProductDiff_det4,quarticPairDiff_det4]

/-- Exact mixed signature determinant with real roots a,b and
complex pair r ± i y. -/
theorem fullQuarticVietaDiff_mixed4 (a b r y : ℝ) :
    (fullQuarticVietaDiff4 false true ![a,b,r,y]).det=
      4*y*(a-b)*((a-r)^2+y^2)*((b-r)^2+y^2) := by
  rw [fullQuarticVietaDiff_det4]
  simp [quarticPairCoeff4,quadraticRootPair4]
  ring

/-- Exact elliptic signature determinant for two complex pairs. -/
theorem fullQuarticVietaDiff_elliptic4 (a y b v : ℝ) :
    (fullQuarticVietaDiff4 true true ![a,y,b,v]).det=
      16*y*v*((a-b)^2+(y-v)^2)*((a-b)^2+(y+v)^2) := by
  rw [fullQuarticVietaDiff_det4]
  simp [quarticPairCoeff4,quadraticRootPair4]
  ring

theorem fullQuarticVietaDiff_split4 (a b c d : ℝ) :
    (fullQuarticVietaDiff4 false false ![a,b,c,d]).det=
      splitVandermonde4 ![a,b,c,d] := by
  rw [fullQuarticVietaDiff_det4]
  simp [quarticPairCoeff4,quadraticRootPair4,splitVandermonde4]
  ring

end TruthMines.Results.GL4BeyondEndoscopy
