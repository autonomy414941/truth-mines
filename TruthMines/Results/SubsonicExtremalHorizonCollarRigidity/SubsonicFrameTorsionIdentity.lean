/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicFrameTransportIdentity

/-!
# Exact radial transport of the scaled-coordinate frame coefficients

Levi-Civita torsion freeness supplies the other first-order system.
The derivative of the frame change is computed from its literal
inverse relation, rather than by assuming an independent coefficient
field or omitting derivatives of the inverse.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

def vectorDirection (X Y:E→E) (z:E) : E :=
  fun i=>cylDirection X (fun y=>Y y i) z

def frameComponents (F:MetricField) (X:E→E) (z:E) : E := (F z)⁻¹ *ᵥ X z

lemma frameComponents_eq {F:MetricField} (X:E→E) {z:E} (hF:(F z).det≠0) :
    F z *ᵥ frameComponents F X z=X z := by
  unfold frameComponents
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF),Matrix.one_mulVec]

lemma frameComponents_smooth {U:Set E} (hU:IsOpen U)
    {F:MetricField} (hF:∀ a b,ContDiffOn ℝ ∞ (fun y=>F y a b) U)
    (hdF:∀ z∈U,(F z).det≠0) {X:E→E}
    (hX:∀ i,ContDiffOn ℝ ∞ (fun y=>X y i) U) (i:I) :
    ContDiffOn ℝ ∞ (fun y=>frameComponents F X y i) U := by
  have hinv (i j:I) : ContDiffOn ℝ ∞ (fun y=>(F y)⁻¹ i j) U := by
    intro y hy
    exact (TruthMines.Core.Analysis.MatrixSmoothness.contDiffAt_inv_entry
      (fun a b=>(hF a b).contDiffAt (hU.mem_nhds hy)) (hdF y hy) i j).contDiffWithinAt
  unfold frameComponents Matrix.mulVec dotProduct
  exact ContDiffOn.sum fun j _=>(hinv i j).mul (hX j)

lemma vectorDirection_congr {U:Set E} (hU:IsOpen U) {X Y Z:E→E}
    (h:∀ y∈U,Y y=Z y) {z:E} (hz:z∈U) :
    vectorDirection X Y z=vectorDirection X Z z := by
  funext i
  unfold vectorDirection cylDirection
  refine Finset.sum_congr rfl fun j _=>?_
  congr 1
  apply D_congr_nhds _ j
  filter_upwards [hU.mem_nhds hz] with y hy
  rw [h y hy]

lemma vectorDirection_mulVec {U:Set E} (hU:IsOpen U)
    {F:MetricField} (hF:∀ i j,ContDiffOn ℝ ∞ (fun y=>F y i j) U)
    {X Y:E→E} (hY:∀ i,ContDiffOn ℝ ∞ (fun y=>Y y i) U)
    {z:E} (hz:z∈U) :
    vectorDirection X (fun y=>F y *ᵥ Y y) z=
      matrixDirection X F z *ᵥ Y z+F z *ᵥ vectorDirection X Y z := by
  funext i
  unfold vectorDirection matrixDirection Matrix.mulVec dotProduct
  rw [cylDirection_sum hU (fun j=>(hF i j).mul (hY j)) hz]
  simp_rw [cylDirection_mul hU (hF _ _) (hY _) hz,Finset.sum_add_distrib]
  rfl

lemma connectionAlong_gauge {Γ:I→MetricField} {F:MetricField} {X:E→E}
    {z:E} (hdF:(F z).det≠0) :
    F z*connectionAlong (coordinateMovingConnection Γ F) X z=
      matrixDirection X F z+connectionAlong Γ X z*F z := by
  have h (i:I):F z*coordinateMovingConnection Γ F i z=
      matrixPartial i F z+Γ i z*F z := coordinateMovingConnection_eq Γ F i z hdF
  ext a b
  simp only [Matrix.mul_apply,Matrix.add_apply,connectionAlong,matrixDirection,cylDirection,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  have he (i:I): (∑ k:I,F z a k*(X z i*coordinateMovingConnection Γ F i z k b))=
      X z i*(matrixPartial i F z a b+(Γ i z*F z) a b) := by
    have hh:=congrFun (congrFun (h i) a) b
    change (∑ k:I,F z a k*coordinateMovingConnection Γ F i z k b)=
      matrixPartial i F z a b+(Γ i z*F z) a b at hh
    rw [←hh,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _=>by ring
  simp_rw [he,Matrix.mul_apply,mul_add,Finset.sum_add_distrib,Finset.mul_sum,matrixPartial]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>by ring

theorem frameComponents_covariant {U:Set E} (hU:IsOpen U)
    {Γ:I→MetricField} {F:MetricField}
    (hF:∀ a b,ContDiffOn ℝ ∞ (fun y=>F y a b) U)
    (hdF:∀ y∈U,(F y).det≠0)
    {X Y:E→E} (hY:∀ i,ContDiffOn ℝ ∞ (fun y=>Y y i) U)
    {z:E} (hz:z∈U) :
    vectorDirection X (frameComponents F Y) z+
      connectionAlong (coordinateMovingConnection Γ F) X z *ᵥ frameComponents F Y z =
      (F z)⁻¹ *ᵥ (vectorDirection X Y z+connectionAlong Γ X z *ᵥ Y z) := by
  let L:=frameComponents F Y
  let C:=connectionAlong (coordinateMovingConnection Γ F) X z
  have hL (i:I):ContDiffOn ℝ ∞ (fun y=>L y i) U :=
    frameComponents_smooth hU hF hdF hY i
  have he:=vectorDirection_congr hU (X:=X)
    (fun y hy=>frameComponents_eq Y (hdF y hy)) hz
  rw [vectorDirection_mulVec hU hF hL hz] at he
  have hFC:=connectionAlong_gauge (Γ:=Γ) (X:=X) (hdF z hz)
  have h' : F z *ᵥ (vectorDirection X L z+C *ᵥ L z)=
      vectorDirection X Y z+connectionAlong Γ X z *ᵥ Y z := by
    rw [Matrix.mulVec_add,Matrix.mulVec_mulVec]
    change _+((F z)*connectionAlong (coordinateMovingConnection Γ F) X z) *ᵥ L z=_
    rw [hFC,Matrix.add_mulVec,←Matrix.mulVec_mulVec,frameComponents_eq Y (hdF z hz)]
    rw [←he]
    abel
  have hh:=congrArg (fun w:E=>(F z)⁻¹ *ᵥ w) h'
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdF z hz)),
    Matrix.one_mulVec] at hh
  exact hh

/-- The literal torsion-free frame equations, with the actual
commutator of the differentiating directions. -/
theorem frameComponents_torsion {U:Set E} (hU:IsOpen U)
    {Γ:I→MetricField} (hs:∀ z∈U,∀ i a j,Γ i z a j=Γ j z a i)
    {F:MetricField}
    (hF:∀ a b,ContDiffOn ℝ ∞ (fun y=>F y a b) U)
    (hdF:∀ y∈U,(F y).det≠0)
    {X Y:E→E} (hX:∀ i,ContDiffOn ℝ ∞ (fun y=>X y i) U)
    (hY:∀ i,ContDiffOn ℝ ∞ (fun y=>Y y i) U)
    {z:E} (hz:z∈U) :
    let C:=coordinateMovingConnection Γ F
    vectorDirection X (frameComponents F Y) z+
      connectionAlong C X z *ᵥ frameComponents F Y z-
      (vectorDirection Y (frameComponents F X) z+
      connectionAlong C Y z *ᵥ frameComponents F X z) =
      frameComponents F (cylBracket X Y) z := by
  intro C
  rw [frameComponents_covariant hU hF hdF hY hz,
    frameComponents_covariant hU hF hdF hX hz,←Matrix.mulVec_sub]
  congr 1
  have hsym:connectionAlong Γ X z *ᵥ Y z=connectionAlong Γ Y z *ᵥ X z := by
    funext a
    unfold Matrix.mulVec dotProduct connectionAlong
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by
      rw [hs z hz i a j]
      ring
  rw [hsym]
  change _=vectorDirection X Y z-vectorDirection Y X z
  abel

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
