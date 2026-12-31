/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicFrameTorsionIdentity
import Mathlib.Tactic.NoncommRing

/-!
# True Koszul connection in a moving frame

Metric compatibility and torsion are transported from the already
proved coordinate Levi-Civita identities. Thus all connection
coefficients can be evaluated from the frame Gram, its directional
derivatives and the actual bracket structure coefficients. This is
the regular expression used for the cylindrical frame, not an
extra connection field with assumed coefficient bounds.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

def coordinateLCMatrix (g:MetricField) (i:I) (z:E) : Matrix I I ℝ :=
  fun a b=>Coordinate.christoffel D g z a i b

def movingGram (g F:MetricField) (z:E) : Matrix I I ℝ := (F z)ᵀ*g z*F z

def frameColumn (F:MetricField) (i:I) (z:E) : E := fun a=>F z a i

def directionalMovingConnection (g F:MetricField) (i:I) : MetricField :=
  connectionAlong (coordinateMovingConnection (coordinateLCMatrix g) F) (frameColumn F i)

lemma matrixDirection_mul {U:Set E} (hU:IsOpen U) {X:E→E} {A B:MetricField}
    (hA:∀ i j,ContDiffOn ℝ ∞ (fun y=>A y i j) U)
    (hB:∀ i j,ContDiffOn ℝ ∞ (fun y=>B y i j) U)
    {z:E} (hz:z∈U) :
    matrixDirection X (fun y=>A y*B y) z=
      matrixDirection X A z*B z+A z*matrixDirection X B z := by
  ext i j
  change cylDirection X (fun y=>∑ k:I,A y i k*B y k j) z=
    ∑ k:I,cylDirection X (fun y=>A y i k) z*B z k j+
      ∑ k:I,A z i k*cylDirection X (fun y=>B y k j) z
  rw [cylDirection_sum hU (fun k=>(hA i k).mul (hB k j)) hz]
  simp_rw [cylDirection_mul hU (hA _ _) (hB _ _) hz,Finset.sum_add_distrib]

lemma matrixDirection_transpose {X:E→E} {F:MetricField} (z:E) :
    matrixDirection X (fun y=>(F y)ᵀ) z=(matrixDirection X F z)ᵀ := rfl

lemma coordinateLC_metricDirection {U:Set E} (hU:IsOpen U)
    {g:MetricField} (hs:∀ z∈U,(g z).IsSymm) (hdg:∀ z∈U,(g z).det≠0)
    {X:E→E} {z:E} (hz:z∈U) :
    matrixDirection X g z=(connectionAlong (coordinateLCMatrix g) X z)ᵀ*g z+
      g z*connectionAlong (coordinateLCMatrix g) X z := by
  ext a b
  change (∑ i:I,X z i*D i (fun y=>g y a b) z)=
      (∑ j:I,(∑ i:I,X z i*coordinateLCMatrix g i z j a)*g z j b)+
      ∑ j:I,g z a j*(∑ i:I,X z i*coordinateLCMatrix g i z j b)
  have hmetric (i:I):D i (fun y=>g y a b) z=
      (∑ j:I,g z b j*coordinateLCMatrix g i z j a)+
        ∑ j:I,g z a j*coordinateLCMatrix g i z j b :=
    Coordinate.metric_compatible e hU hs hz (hdg z hz) i a b
  simp_rw [hmetric,mul_add,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun i _=>by
      rw [show g z b j=g z j b from congrFun (congrFun (hs z hz) j) b]
      ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun i _=>by ring

/-- Full metric compatibility of the actual moving-frame connection. -/
theorem movingGram_metricDirection {U:Set E} (hU:IsOpen U)
    {g F:MetricField} (hg:∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) U)
    (hs:∀ z∈U,(g z).IsSymm) (hdg:∀ z∈U,(g z).det≠0)
    (hF:∀ i j,ContDiffOn ℝ ∞ (fun y=>F y i j) U)
    (hdF:∀ z∈U,(F z).det≠0)
    {X:E→E} {z:E} (hz:z∈U) :
    let C:=connectionAlong (coordinateMovingConnection (coordinateLCMatrix g) F) X z
    matrixDirection X (movingGram g F) z=Cᵀ*movingGram g F z+movingGram g F z*C := by
  intro C
  let J:=connectionAlong (coordinateLCMatrix g) X z
  have hFtg (a b:I):ContDiffOn ℝ ∞ (fun y=>((F y)ᵀ*g y) a b) U := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact ContDiffOn.sum fun k _=>(hF k a).mul (hg k b)
  have he:matrixDirection X g z=Jᵀ*g z+g z*J :=
    coordinateLC_metricDirection hU hs hdg hz
  have hC: F z*C=matrixDirection X F z+J*F z :=
    connectionAlong_gauge (Γ:=coordinateLCMatrix g) (X:=X) (hdF z hz)
  have hD:matrixDirection X F z=F z*C-J*F z := by rw [hC];abel
  unfold movingGram
  have hFt : ∀ i j:I,ContDiffOn ℝ ∞ (fun y=>(F y)ᵀ i j) U := fun i j=>hF j i
  rw [matrixDirection_mul hU hFtg hF hz,
    matrixDirection_mul hU hFt hg hz,matrixDirection_transpose,he,hD,
    Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul]
  noncomm_ring

lemma frameComponents_frameColumn {F:MetricField} {z:E} (hF:(F z).det≠0) (i:I) :
    frameComponents F (frameColumn F i) z=e i := by
  have h:(frameColumn F i z)=F z*ᵥe i := by
    funext a
    simp [frameColumn,Matrix.mulVec,dotProduct,e,Pi.single_apply]
  unfold frameComponents
  rw [h,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hF),Matrix.one_mulVec]

lemma frameColumn_smooth {U:Set E} {F:MetricField}
    (hF:∀ i j,ContDiffOn ℝ ∞ (fun y=>F y i j) U) (i a:I) :
    ContDiffOn ℝ ∞ (fun y=>frameColumn F i y a) U := hF a i

/-- Actual frame torsion in its bracket-component form. -/
theorem directionalMovingConnection_torsion {U:Set E} (hU:IsOpen U)
    {g F:MetricField} (hGsym:∀ z∈U,(g z).IsSymm)
    (hF:∀ i j,ContDiffOn ℝ ∞ (fun y=>F y i j) U)
    (hdF:∀ z∈U,(F z).det≠0) {z:E} (hz:z∈U) (i j a:I) :
    directionalMovingConnection g F i z a j-directionalMovingConnection g F j z a i=
      frameComponents F (cylBracket (frameColumn F i) (frameColumn F j)) z a := by
  let Γ:=coordinateLCMatrix g
  have hs:∀ z∈U,∀ i a j:I,Γ i z a j=Γ j z a i := by
    intro z hz i a j
    unfold Γ coordinateLCMatrix Coordinate.christoffel
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have he : D k (fun y=>g y i j) z=D k (fun y=>g y j i) z := by
      apply D_congr_nhds _ k
      filter_upwards [hU.mem_nhds hz] with y hy
      exact congrFun (congrFun (hGsym y hy) j) i
    rw [he]
    ring
  have h:=frameComponents_torsion hU hs hF hdF
    (frameColumn_smooth hF i) (frameColumn_smooth hF j) hz
  dsimp only at h
  have hD (i j:I):vectorDirection (frameColumn F i) (frameComponents F (frameColumn F j)) z=0 := by
    rw [vectorDirection_congr hU (Y:=frameComponents F (frameColumn F j))
      (Z:=fun _=>e j) (fun y hy=>frameComponents_frameColumn (hdF y hy) j) hz]
    funext b
    simp [vectorDirection,cylDirection,D,Coordinate.partialAlong_const]
  rw [hD,hD,frameComponents_frameColumn (hdF z hz),frameComponents_frameColumn (hdF z hz),
    zero_add,zero_add] at h
  have he:=congrFun h a
  change (directionalMovingConnection g F i z*ᵥe j) a-
    (directionalMovingConnection g F j z*ᵥe i) a=_ at he
  simpa [Matrix.mulVec,dotProduct,e,Pi.single_apply] using he

/-- Koszul's lower connection coefficients with the actual (possibly
non-coordinate) frame brackets. -/
def frameKoszulLower (G:MetricField) (Eder : I→MetricField)
    (br:I→I→E→E) (i:I) (z:E) : Matrix I I ℝ :=
  fun a j=>(1/2:ℝ)*(Eder i z j a+Eder j z i a-Eder a z i j+
    ∑ k:I,(G z a k*br i j z k-G z i k*br j a z k+G z j k*br a i z k))

theorem directionalMovingConnection_koszul {U:Set E} (hU:IsOpen U)
    {g F:MetricField} (hg:∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) U)
    (hs:∀ z∈U,(g z).IsSymm) (hdg:∀ z∈U,(g z).det≠0)
    (hF:∀ i j,ContDiffOn ℝ ∞ (fun y=>F y i j) U)
    (hdF:∀ z∈U,(F z).det≠0) {z:E} (hz:z∈U) (i:I) :
    directionalMovingConnection g F i z=
      (movingGram g F z)⁻¹*frameKoszulLower (movingGram g F)
        (fun i=>matrixDirection (frameColumn F i) (movingGram g F))
        (fun i j=>frameComponents F (cylBracket (frameColumn F i) (frameColumn F j))) i z := by
  let G:=movingGram g F
  let C:=directionalMovingConnection g F
  let Eder:=fun i=>matrixDirection (frameColumn F i) G
  let br:=fun i j=>frameComponents F (cylBracket (frameColumn F i) (frameColumn F j))
  have hdet:(G z).det≠0 := by
    unfold G movingGram
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero (hdF z hz) (hdg z hz)) (hdF z hz)
  have hsym:(G z).IsSymm := by
    unfold G movingGram
    change ((F z)ᵀ*g z*F z)ᵀ=_
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hs z hz]
    noncomm_ring
  have hG (a b:I):G z a b=G z b a := congrFun (congrFun hsym b) a
  have hC (i a j:I):Eder i z a j=
      (∑ k:I,C i z k a*G z k j)+∑ k:I,G z a k*C i z k j := by
    have h:=congrFun (congrFun (movingGram_metricDirection hU hg hs hdg hF hdF
      (X:=frameColumn F i) hz) a) j
    exact h
  have ht (i j a:I):br i j z a=C i z a j-C j z a i :=
    (directionalMovingConnection_torsion hU hs hF hdF hz i j a).symm
  have hLower:G z*C i z=frameKoszulLower G Eder br i z := by
    ext a j
    unfold frameKoszulLower
    rw [hC i j a,hC j i a,hC a i j]
    simp_rw [ht,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    have hComm (l m n:I):(∑ k:I,C l z k m*G z k n)=∑ k:I,G z n k*C l z k m :=
      Finset.sum_congr rfl fun k _=>by rw [hG k n,mul_comm]
    simp_rw [hComm]
    change (∑ k:I,G z a k*C i z k j)=_
    ring
  calc
    C i z=(G z)⁻¹*(G z*C i z) := by
      rw [←mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),one_mul]
    _=_ := by rw [hLower]

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
