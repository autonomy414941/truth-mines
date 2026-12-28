-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticSignature4
public import TruthMines.Results.GL4BeyondEndoscopy.RealCyclicChart4

/-! # The determinant-one split Vieta chart

The determinant Jacobian of the actual three real root parameters is
the quartic Vandermonde divided by the product of the three independent
roots.  The signed fourth root is not an independent variable. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix ENNReal Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V3" => Fin 3 → ℝ
local notation "V4" => Fin 4 → ℝ

def splitRootProduct4 (u : V3) : ℝ := u 0*u 1*u 2

def splitFourthRoot4 (ε : ℝ) (u : V3) : ℝ := ε*(splitRootProduct4 u)⁻¹

def splitRoots4 (ε : ℝ) (u : V3) : V4 := ![u 0,u 1,u 2,splitFourthRoot4 ε u]

def splitVieta4 (ε : ℝ) (u : V3) : V3 :=
  vietaQuarticB (u 0) (u 1) (u 2) (splitFourthRoot4 ε u)

def splitVandermonde4 (x : V4) : ℝ :=
  (x 0-x 1)*(x 0-x 2)*(x 0-x 3)*(x 1-x 2)*(x 1-x 3)*(x 2-x 3)

def splitVietaDerivativeMatrix4 (ε : ℝ) (u : V3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d := splitFourthRoot4 ε u
  let q0 := 1-d/u 0
  let q1 := 1-d/u 1
  let q2 := 1-d/u 2
  !![q0,q1,q2;
    q0*(u 1+u 2),q1*(u 0+u 2),q2*(u 0+u 1);
    q0*(u 1*u 2),q1*(u 0*u 2),q2*(u 0*u 1)]

def splitVietaDerivative4 (ε : ℝ) (u : V3) : V3 →L[ℝ] V3 :=
  (Matrix.toLin' (splitVietaDerivativeMatrix4 ε u)).toContinuousLinearMap

private def splitProj4 (i : Fin 3) : V3 →L[ℝ] ℝ := ContinuousLinearMap.proj i

private theorem splitFourthRoot4_hasFDerivAt (ε : ℝ) (u : V3)
    (hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0) :
    HasFDerivAt (splitFourthRoot4 ε)
      ((-(splitFourthRoot4 ε u/u 0)) • splitProj4 0 +
        (-(splitFourthRoot4 ε u/u 1)) • splitProj4 1 +
        (-(splitFourthRoot4 ε u/u 2)) • splitProj4 2) u := by
  have h0 := (splitProj4 0).hasFDerivAt (x := u)
  have h1 := (splitProj4 1).hasFDerivAt (x := u)
  have h2 := (splitProj4 2).hasFDerivAt (x := u)
  have hp := (h0.mul h1).mul h2
  have hp' : splitRootProduct4 u ≠ 0 := mul_ne_zero (mul_ne_zero hu.1 hu.2.1) hu.2.2
  have h := ((hasFDerivAt_inv (𝕜 := ℝ) hp').comp u hp).const_mul ε
  change HasFDerivAt (splitFourthRoot4 ε) _ u at h
  apply h.congr_fderiv
  ext v
  simp only [_root_.add_apply,_root_.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
    splitProj4,ContinuousLinearMap.proj_apply,smul_eq_mul,splitFourthRoot4,splitRootProduct4,
    Pi.mul_apply]
  field_simp [hu.1,hu.2.1,hu.2.2]
  ring

private theorem splitVietaDerivative4_apply (ε : ℝ) (u v : V3) (i : Fin 3) :
    splitVietaDerivative4 ε u v i =
      splitVietaDerivativeMatrix4 ε u i 0*v 0 +
      splitVietaDerivativeMatrix4 ε u i 1*v 1 +
      splitVietaDerivativeMatrix4 ε u i 2*v 2 := by
  change (splitVietaDerivativeMatrix4 ε u *ᵥ v) i = _
  rw [Matrix.mulVec, dotProduct,Fin.sum_univ_three]

/-- The actual derivative of the rational fixed-determinant Vieta map. -/
theorem splitVieta4_hasFDerivAt (ε : ℝ) (u : V3)
    (hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0) :
    HasFDerivAt (splitVieta4 ε) (splitVietaDerivative4 ε u) u := by
  have h0 := (splitProj4 0).hasFDerivAt (x := u)
  have h1 := (splitProj4 1).hasFDerivAt (x := u)
  have h2 := (splitProj4 2).hasFDerivAt (x := u)
  have h3 := splitFourthRoot4_hasFDerivAt ε u hu
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · have h := ((h0.add h1).add h2).add h3
    apply h.congr_fderiv
    ext v
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,splitVietaDerivative4_apply]
    simp only [_root_.add_apply,_root_.smul_apply,
      splitProj4,ContinuousLinearMap.proj_apply,smul_eq_mul]
    change v 0+v 1+v 2+(-(splitFourthRoot4 ε u/u 0)*v 0 +
      -(splitFourthRoot4 ε u/u 1)*v 1 + -(splitFourthRoot4 ε u/u 2)*v 2) =
      (1-splitFourthRoot4 ε u/u 0)*v 0 + (1-splitFourthRoot4 ε u/u 1)*v 1 +
        (1-splitFourthRoot4 ε u/u 2)*v 2
    ring
  · have h := (((((h0.mul h1).add (h0.mul h2)).add (h0.mul h3)).add
        (h1.mul h2)).add (h1.mul h3)).add (h2.mul h3)
    apply h.congr_fderiv
    ext v
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,splitVietaDerivative4_apply]
    simp only [_root_.add_apply,_root_.smul_apply,
      splitProj4,ContinuousLinearMap.proj_apply,smul_eq_mul]
    simp [splitVietaDerivativeMatrix4]
    field_simp [hu.1,hu.2.1,hu.2.2]
    ring
  · have h := ((((h0.mul h1).mul h2).add ((h0.mul h1).mul h3)).add
        ((h0.mul h2).mul h3)).add ((h1.mul h2).mul h3)
    apply h.congr_fderiv
    ext v
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,splitVietaDerivative4_apply]
    simp only [_root_.add_apply,_root_.smul_apply,
      splitProj4,ContinuousLinearMap.proj_apply,smul_eq_mul,Pi.mul_apply]
    simp [splitVietaDerivativeMatrix4]
    field_simp [hu.1,hu.2.1,hu.2.2]
    ring

/-- The actual determinant, with the constrained fourth root. -/
theorem splitVietaDerivative4_det (ε : ℝ) (u : V3)
    (hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0) :
    (splitVietaDerivative4 ε u).det = splitVandermonde4 (splitRoots4 ε u) / splitRootProduct4 u := by
  change (Matrix.toLin' (splitVietaDerivativeMatrix4 ε u)).det = _
  rw [LinearMap.det_toLin',Matrix.det_fin_three]
  simp [splitVietaDerivativeMatrix4,splitVandermonde4,splitRoots4,splitRootProduct4]
  field_simp [hu.1,hu.2.1,hu.2.2]
  ring

theorem splitVieta4_discriminant (ε : ℝ) (u : V3)
    (hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0) :
    quarticDiscPoly (splitVieta4 ε u) ε = splitVandermonde4 (splitRoots4 ε u)^2 := by
  have h : splitRootProduct4 u*splitFourthRoot4 ε u = ε := by
    unfold splitFourthRoot4
    rw [mul_left_comm,mul_inv_cancel₀ (show splitRootProduct4 u ≠ 0 from
      mul_ne_zero (mul_ne_zero hu.1 hu.2.1) hu.2.2),mul_one]
  change quarticDiscPoly (vietaQuarticB (u 0) (u 1) (u 2) (splitFourthRoot4 ε u)) ε = _
  have hh := quarticDiscPoly_vieta (u 0) (u 1) (u 2) (splitFourthRoot4 ε u)
  change quarticDiscPoly (vietaQuarticB (u 0) (u 1) (u 2) (splitFourthRoot4 ε u))
    (splitRootProduct4 u*splitFourthRoot4 ε u) = splitVandermonde4 (splitRoots4 ε u)^2 at hh
  rwa [h] at hh

end TruthMines.Results.GL4BeyondEndoscopy
