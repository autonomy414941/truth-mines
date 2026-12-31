/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicMovingConnectionCurvature

/-!
# Exact frame curvature in non-coordinate directions

The bracket term is essential: the scaled generator vector and radial
vector do not commute. Expanding the genuine connection one-form on
an arbitrary pair of vector fields recovers all bracket and curvature
terms, with each actual mixed component in its correct slot.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

def matrixDirection (X:E→E) (A:MetricField) (z:E) : Matrix I I ℝ :=
  fun a b=>cylDirection X (fun y=>A y a b) z

def connectionAlong (C:I→MetricField) (X:E→E) (z:E) : Matrix I I ℝ :=
  fun a b=>∑ i:I,X z i*C i z a b

lemma cylDirection_sum {U:Set E} (hU:IsOpen U) {ι:Type*} [Fintype ι]
    {X:E→E} {f:ι→E→ℝ} (hf:∀ j,ContDiffOn ℝ ∞ (f j) U)
    {z:E} (hz:z∈U) :
    cylDirection X (fun y=>∑ j,f j y) z=∑ j,cylDirection X (f j) z := by
  unfold cylDirection
  have hD (i:I):D i (fun y=>∑ j,f j y) z=∑ j,D i (f j) z :=
    Coordinate.partialAlong_sum e univ (fun j _=>
      ((hf j).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) i
  simp_rw [hD,Finset.mul_sum]
  exact Finset.sum_comm

lemma connectionAlong_direction {U:Set E} (hU:IsOpen U)
    {C:I→MetricField} (hC:∀ i a b,ContDiffOn ℝ ∞ (fun y=>C i y a b) U)
    {X Y:E→E} (hY:∀ i,ContDiffOn ℝ ∞ (fun y=>Y y i) U)
    {z:E} (hz:z∈U) (a b:I) :
    matrixDirection X (connectionAlong C Y) z a b =
      (∑ j:I,cylDirection X (fun y=>Y y j) z*C j z a b)+
      ∑ i:I,∑ j:I,X z i*Y z j*matrixPartial i (C j) z a b := by
  unfold matrixDirection connectionAlong
  rw [cylDirection_sum hU (fun j=>(hY j).mul (hC j a b)) hz]
  simp_rw [cylDirection_mul hU (hY _) (hC _ _ _) hz,Finset.sum_add_distrib]
  congr 1
  unfold cylDirection matrixPartial
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring

lemma connectionAlong_mul (C:I→MetricField) (X Y:E→E) (z:E) (a b:I) :
    (connectionAlong C X z*connectionAlong C Y z) a b=
      ∑ i:I,∑ j:I,X z i*Y z j*(C i z*C j z) a b := by
  change (∑ l:I,(∑ i:I,X z i*C i z a l)*(∑ j:I,Y z j*C j z l b))=
      ∑ i:I,∑ j:I,X z i*Y z j*(∑ l:I,C i z a l*C j z l b)
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun l _=>by ring

theorem connectionAlong_curvature {U:Set E} (hU:IsOpen U)
    {C:I→MetricField} (hC:∀ i a b,ContDiffOn ℝ ∞ (fun y=>C i y a b) U)
    {X Y:E→E} (hX:∀ i,ContDiffOn ℝ ∞ (fun y=>X y i) U)
    (hY:∀ i,ContDiffOn ℝ ∞ (fun y=>Y y i) U)
    {z:E} (hz:z∈U) :
    matrixDirection X (connectionAlong C Y) z-matrixDirection Y (connectionAlong C X) z+
      connectionAlong C X z*connectionAlong C Y z-connectionAlong C Y z*connectionAlong C X z-
      connectionAlong C (cylBracket X Y) z =
      ∑ i:I,∑ j:I,(X z i*Y z j) • connectionMatrixCurvature C i j z := by
  ext a b
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    connectionAlong_direction hU hC hY hz,connectionAlong_direction hU hC hX hz,
    connectionAlong_mul,connectionMatrixCurvature,connectionAlong,cylBracket]
  have hswap (A:I→I→ℝ) :
      (∑ i:I,∑ j:I,Y z i*X z j*A i j)=∑ i:I,∑ j:I,X z i*Y z j*A j i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
  rw [hswap (fun i j=>matrixPartial i (C j) z a b),
    hswap (fun i j=>(C i z*C j z) a b)]
  simp only [Matrix.add_apply,Matrix.sub_apply,sub_mul,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

/-- The exact radial curvature equation when the frame connection
along the radial direction is constant, retaining the bracket with
each scaled coordinate vector. -/
theorem radialFrameConnection_transport {U:Set E} (hU:IsOpen U)
    {Γ:I→MetricField} (hΓ:∀ i a b,ContDiffOn ℝ ∞ (fun y=>Γ i y a b) U)
    {F:MetricField} (hF:∀ a b,ContDiffOn ℝ ∞ (fun y=>F y a b) U)
    (hdF:∀ y∈U,(F y).det≠0)
    {X Y:E→E} (hX:∀ i,ContDiffOn ℝ ∞ (fun y=>X y i) U)
    (hY:∀ i,ContDiffOn ℝ ∞ (fun y=>Y y i) U)
    (J:Matrix I I ℝ)
    (hRadial:∀ y∈U,connectionAlong (coordinateMovingConnection Γ F) X y=J)
    {z:E} (hz:z∈U) :
    let C:=coordinateMovingConnection Γ F
    let A:=connectionAlong C Y
    matrixDirection X A z+J*A z-A z*J-connectionAlong C (cylBracket X Y) z =
      ∑ i:I,∑ j:I,(X z i*Y z j) •
        ((F z)⁻¹*connectionMatrixCurvature Γ i j z*F z) := by
  intro C A
  have hC (i a b:I):ContDiffOn ℝ ∞ (fun y=>C i y a b) U :=
    coordinateMovingConnection_smooth hU hΓ hF hdF i a b
  have h:=connectionAlong_curvature hU hC hX hY hz
  have hzero : matrixDirection Y (connectionAlong C X) z=0 := by
    ext a b
    unfold matrixDirection cylDirection
    have he (i:I): D i (fun y=>connectionAlong C X y a b) z=0 :=
      D_const_on_open hU (fun y hy=>congrFun (congrFun (hRadial y hy) a) b) hz i
    simp [he]
  rw [hzero,hRadial z hz,sub_zero] at h
  simpa only [C,A,coordinateMovingConnection_curvature hU hΓ hF hdF hz] using h

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
