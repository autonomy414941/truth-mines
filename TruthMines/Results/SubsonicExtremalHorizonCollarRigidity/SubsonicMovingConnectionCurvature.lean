/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicDivergenceCommutator
public import TruthMines.Core.Analysis.MatrixSmoothness.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Actual connection curvature in a moving basis

Differentiate the exact matrix equality defining a moving connection,
then use commutation of coordinate derivatives. This avoids a
separate inverse-derivative calculation. The resulting curvature
identity holds for every invertible smooth basis, with the actual
Levi-Civita coordinate connection as a special case.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

def matrixPartial (i:I) (A:MetricField) (z:E) : Matrix I I ℝ :=
  fun a b=>D i (fun y=>A y a b) z

lemma matrixPartial_congr {U:Set E} (hU:IsOpen U) {A B:MetricField}
    (h:∀ y∈U,A y=B y) {z:E} (hz:z∈U) (i:I) :
    matrixPartial i A z=matrixPartial i B z := by
  ext a b
  apply D_congr_nhds _ i
  filter_upwards [hU.mem_nhds hz] with y hy
  rw [h y hy]

lemma matrixPartial_mul {U:Set E} (hU:IsOpen U) {A B:MetricField}
    (hA:∀ a b,ContDiffOn ℝ ∞ (fun y=>A y a b) U)
    (hB:∀ a b,ContDiffOn ℝ ∞ (fun y=>B y a b) U)
    {z:E} (hz:z∈U) (i:I) :
    matrixPartial i (fun y=>A y*B y) z =
      matrixPartial i A z*B z + A z*matrixPartial i B z := by
  ext a b
  change D i (fun y=>∑ k:I,A y a k*B y k b) z=
    (∑ k:I,D i (fun y=>A y a k) z*B z k b)+(∑ k:I,A z a k*D i (fun y=>B y k b) z)
  have ha (k:I) := ((hA a k).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hb (k:I) := ((hB k b).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hd : D i (fun y=>∑ k:I,A y a k*B y k b) z =
      ∑ k:I,D i (fun y=>A y a k*B y k b) z :=
    Coordinate.partialAlong_sum e univ (fun k _=>(ha k).mul (hb k)) i
  rw [hd]
  have he (k:I) : D i (fun y=>A y a k*B y k b) z =
      D i (fun y=>A y a k) z*B z k b+A z a k*D i (fun y=>B y k b) z :=
    Coordinate.partialAlong_mul e (ha k) (hb k) i
  simp_rw [he,Finset.sum_add_distrib]

lemma matrixPartial_add {U:Set E} (hU:IsOpen U) {A B:MetricField}
    (hA:∀ a b,ContDiffOn ℝ ∞ (fun y=>A y a b) U)
    (hB:∀ a b,ContDiffOn ℝ ∞ (fun y=>B y a b) U)
    {z:E} (hz:z∈U) (i:I) :
    matrixPartial i (fun y=>A y+B y) z=matrixPartial i A z+matrixPartial i B z := by
  ext a b
  unfold matrixPartial
  simp only [Matrix.add_apply]
  exact Coordinate.partialAlong_add e
    (((hA a b).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
    (((hB a b).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) i

lemma matrixPartial_commute {U:Set E} (hU:IsOpen U) {A:MetricField}
    (hA:∀ a b,ContDiffOn ℝ ∞ (fun y=>A y a b) U) {z:E} (hz:z∈U) (i j:I) :
    matrixPartial i (matrixPartial j A) z=matrixPartial j (matrixPartial i A) z := by
  ext a b
  exact D_commute hU (hA a b) hz i j

def coordinateMovingConnection (Γ:I→MetricField) (F:MetricField) (i:I) (z:E) :
    Matrix I I ℝ := (F z)⁻¹*(matrixPartial i F z+Γ i z*F z)

lemma coordinateMovingConnection_eq (Γ:I→MetricField) (F:MetricField) (i:I) (z:E)
    (hF:(F z).det≠0) :
    F z*coordinateMovingConnection Γ F i z=matrixPartial i F z+Γ i z*F z := by
  unfold coordinateMovingConnection
  rw [←mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF),one_mul]

lemma coordinateMovingConnection_smooth {U:Set E} (hU:IsOpen U)
    {Γ:I→MetricField} (hΓ:∀ i a b,ContDiffOn ℝ ∞ (fun y=>Γ i y a b) U)
    {F:MetricField} (hF:∀ a b,ContDiffOn ℝ ∞ (fun y=>F y a b) U)
    (hdF:∀ y∈U,(F y).det≠0) (i a b:I) :
    ContDiffOn ℝ ∞ (fun y=>coordinateMovingConnection Γ F i y a b) U := by
  have hinv (a k:I) : ContDiffOn ℝ ∞ (fun y=>(F y)⁻¹ a k) U := by
    intro y hy
    exact (TruthMines.Core.Analysis.MatrixSmoothness.contDiffAt_inv_entry
      (fun i j=>(hF i j).contDiffAt (hU.mem_nhds hy)) (hdF y hy) a k).contDiffWithinAt
  unfold coordinateMovingConnection
  simp only [Matrix.mul_apply,Matrix.add_apply]
  exact ContDiffOn.sum fun k _=>(hinv a k).mul
    ((D_smooth hU (hF k b) i).add (ContDiffOn.sum fun l _=>(hΓ i k l).mul (hF l b)))

def connectionMatrixCurvature (Γ:I→MetricField) (i j:I) (z:E) : Matrix I I ℝ :=
  matrixPartial i (Γ j) z-matrixPartial j (Γ i) z+
    Γ i z*Γ j z-Γ j z*Γ i z

/-- The true curvature transformation, with no derivative terms
discarded in the source. -/
theorem coordinateMovingConnection_curvature {U:Set E} (hU:IsOpen U)
    {Γ:I→MetricField} (hΓ:∀ i a b,ContDiffOn ℝ ∞ (fun y=>Γ i y a b) U)
    {F:MetricField} (hF:∀ a b,ContDiffOn ℝ ∞ (fun y=>F y a b) U)
    (hdF:∀ y∈U,(F y).det≠0) {z:E} (hz:z∈U) (i j:I) :
    connectionMatrixCurvature (coordinateMovingConnection Γ F) i j z=
      (F z)⁻¹*connectionMatrixCurvature Γ i j z*F z := by
  let C:=coordinateMovingConnection Γ F
  have hC (i a b:I) := coordinateMovingConnection_smooth hU hΓ hF hdF i a b
  have hEq (i j:I) :
      matrixPartial i F z*C j z+F z*matrixPartial i (C j) z=
        matrixPartial i (matrixPartial j F) z+
        (matrixPartial i (Γ j) z*F z+Γ j z*matrixPartial i F z) := by
    have h:=matrixPartial_congr hU (fun y hy=>coordinateMovingConnection_eq Γ F j y (hdF y hy)) hz i
    have hprod (a b:I) : ContDiffOn ℝ ∞ (fun y=>(Γ j y*F y) a b) U := by
      simp only [Matrix.mul_apply]
      exact ContDiffOn.sum fun k _=>(hΓ j a k).mul (hF k b)
    have hpartial (a b:I) : ContDiffOn ℝ ∞ (fun y=>matrixPartial j F y a b) U :=
      D_smooth hU (hF a b) j
    have hadd:=matrixPartial_add (A:=matrixPartial j F) (B:=fun y=>Γ j y*F y) hU hpartial hprod hz i
    rw [matrixPartial_mul hU hF (hC j) hz,hadd,matrixPartial_mul hU (hΓ j) hF hz] at h
    exact h
  have hi: matrixPartial i F z=F z*C i z-Γ i z*F z := by
    rw [coordinateMovingConnection_eq Γ F i z (hdF z hz)]
    abel
  have hj: matrixPartial j F z=F z*C j z-Γ j z*F z := by
    rw [coordinateMovingConnection_eq Γ F j z (hdF z hz)]
    abel
  have h1:=hEq i j
  have h2:=hEq j i
  rw [matrixPartial_commute hU hF hz j i] at h2
  rw [hi] at h1
  rw [hj] at h2
  have hsub:=congrArg₂ (fun A B:Matrix I I ℝ=>A-B) h1 h2
  have h := calc
    F z*connectionMatrixCurvature C i j z-
        connectionMatrixCurvature Γ i j z*F z =
      ((F z*C i z-Γ i z*F z)*C j z+F z*matrixPartial i (C j) z -
        ((F z*C j z-Γ j z*F z)*C i z+F z*matrixPartial j (C i) z)) -
      ((matrixPartial i (matrixPartial j F) z+
          (matrixPartial i (Γ j) z*F z+Γ j z*(F z*C i z-Γ i z*F z))) -
        (matrixPartial i (matrixPartial j F) z+
          (matrixPartial j (Γ i) z*F z+Γ i z*(F z*C j z-Γ j z*F z)))) := by
          unfold connectionMatrixCurvature
          noncomm_ring
    _=0 := sub_eq_zero.mpr hsub
  have he:=sub_eq_zero.mp h
  have hh:=congrArg (fun A:Matrix I I ℝ=>(F z)⁻¹*A) he
  simp only [←mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdF z hz)),one_mul] at hh
  exact hh

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
