/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicRegularScaledConnection

/-!
# Regular boosted-frame connection and inverse basis

The actual affine parallel frame, with its diagonal boost, is a
product of the calibrated scaled basis and the regular matrix P.
Its connection along each scaled direction is the genuine gauge
transform by P, using the already established smooth scaled
connection. Consequently the matrices A and L=P⁻¹ are regular
across the horizon and retain the all-order generator jet property,
which is needed for both transport and wave source bounds.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

lemma matrixDirection_congr {U:Set E} (hU:IsOpen U) {X:E→E} {M N:MetricField}
    (h:∀ y∈U,M y=N y) {z:E} (hz:z∈U) :
    matrixDirection X M z=matrixDirection X N z := by
  ext a b
  unfold matrixDirection cylDirection
  apply Finset.sum_congr rfl
  intro i _
  have he:(fun y=>M y a b)=ᶠ[𝓝 z] (fun y=>N y a b):=by
    filter_upwards [hU.mem_nhds hz] with y hy
    rw [h y hy]
  rw [D_congr_nhds he]

/-- A matrix gauge transformation along an actual moving vector. -/
theorem connectionAlong_factor {U:Set E} (hU:IsOpen U)
    {G:I→MetricField} {B F P:MetricField} {X:E→E}
    (hF:∀ i j,ContDiffOn ℝ ∞ (fun y=>F y i j) U)
    (hP:∀ i j,ContDiffOn ℝ ∞ (fun y=>P y i j) U)
    (hfactor:∀ y∈U,B y=F y*P y)
    {z:E} (hz:z∈U) (hdF:(F z).det≠0) (hdP:(P z).det≠0) :
    connectionAlong (coordinateMovingConnection G B) X z =
      (P z)⁻¹ * (matrixDirection X P z+
        connectionAlong (coordinateMovingConnection G F) X z*P z) := by
  have hdB:(B z).det≠0:=by rw [hfactor z hz,Matrix.det_mul];exact mul_ne_zero hdF hdP
  let C:=connectionAlong (coordinateMovingConnection G B) X z
  let K:=connectionAlong (coordinateMovingConnection G F) X z
  let H:=connectionAlong G X z
  have hB:B z*C=matrixDirection X B z+H*B z :=
    connectionAlong_gauge hdB
  have hFa:F z*K=matrixDirection X F z+H*F z :=
    connectionAlong_gauge hdF
  rw [matrixDirection_congr hU hfactor hz,matrixDirection_mul hU hF hP hz,hfactor z hz] at hB
  have he:F z*(P z*C)=F z*(matrixDirection X P z+K*P z) := by
    calc
      _=(F z*P z)*C:=by noncomm_ring
      _=matrixDirection X F z*P z+F z*matrixDirection X P z+H*(F z*P z):=hB
      _=F z*matrixDirection X P z+(matrixDirection X F z+H*F z)*P z:=by noncomm_ring
      _=_:=by rw [←hFa];noncomm_ring
  have he':P z*C=matrixDirection X P z+K*P z := by
    have h:=congrArg (fun A:Matrix I I ℝ=>(F z)⁻¹*A) he
    change (F z)⁻¹*(F z*(P z*C))=(F z)⁻¹*(F z*(matrixDirection X P z+K*P z)) at h
    simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hdF)] using h
  change C=(P z)⁻¹*(matrixDirection X P z+K*P z)
  rw [←he',←mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdP),one_mul]

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

def regularInverseBasis (Γ:E4→ℝ) (F:E→FrameColumns) (z:E) : Matrix I I ℝ :=
  (c.regularParallelBasis Γ F z)⁻¹

def regularBoostConnection (g:MetricField) (Γ:E4→ℝ) (F:E→FrameColumns) (i:I) (z:E) :
    Matrix I I ℝ :=
  let P:=c.regularParallelBasis Γ F
  let DP:Matrix I I ℝ:=fun a b=>c.regularScaledDerivative Γ i (fun y=>P y a b) z
  (P z)⁻¹*(DP+
    c.regularScaledConnection g Γ i z*P z)

theorem regularInverseBasis_allGeneratorFlat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {F:E→FrameColumns} (hF:∀ i j,AllGeneratorFlat (radialCylinder U R) (fun z=>F z i j))
    (h0:∀ z∈radialCylinder U R,z 1=0→F z=e)
    (h1:∀ z∈radialCylinder U R,z 1=0→D 1 (fun y=>F y 0 1) z=0)
    (hdP:∀ z∈radialCylinder U R,(c.regularParallelBasis Γ F z).det≠0) (i j:I) :
    AllGeneratorFlat (radialCylinder U R) (fun z=>c.regularInverseBasis Γ F z i j) :=
  allGeneratorFlat_matrix_inverse (radialCylinder_open hU R)
    (fun a b=>c.regularParallelBasis_allGeneratorFlat hg hU hsub hF h0 h1 b a) hdP i j

theorem regularBoostConnection_allGeneratorFlat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {F:E→FrameColumns} (hF:∀ i j,AllGeneratorFlat (radialCylinder U R) (fun z=>F z i j))
    (h0:∀ z∈radialCylinder U R,z 1=0→F z=e)
    (h1:∀ z∈radialCylinder U R,z 1=0→D 1 (fun y=>F y 0 1) z=0)
    (hdP:∀ z∈radialCylinder U R,(c.regularParallelBasis Γ F z).det≠0) (i a b:I) :
    AllGeneratorFlat (radialCylinder U R) (fun z=>c.regularBoostConnection g Γ F i z a b) := by
  let W:=radialCylinder U R
  have ho:=radialCylinder_open hU R
  have hP (a b:I):AllGeneratorFlat W (fun y=>c.regularParallelBasis Γ F y a b) :=
    c.regularParallelBasis_allGeneratorFlat hg hU hsub hF h0 h1 b a
  have hI:=c.regularInverseBasis_allGeneratorFlat hg hU hsub hF h0 h1 hdP
  have hC:=c.regularScaledConnection_allGeneratorFlat hg hΩ hU hsub
  unfold regularBoostConnection
  simp only [Matrix.mul_apply,Matrix.add_apply]
  exact AllGeneratorFlat.sum ho univ (fun l _=>(hI a l).mul ho
    ((c.regularScaledDerivative_flat hg hU hsub (hP l b) i).add ho
      (AllGeneratorFlat.sum ho univ fun j _=>(hC i l j).mul ho (hP j b))))

/-- The regular boosted connection is the actual affine
connection along every calibrated scaled field. -/
theorem regularBoostConnection_eq {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {F:E→FrameColumns} (hF:∀ i j,AllGeneratorFlat (radialCylinder U R) (fun z=>F z i j))
    (h0:∀ z∈radialCylinder U R,z 1=0→F z=e)
    (h1:∀ z∈radialCylinder U R,z 1=0→D 1 (fun y=>F y 0 1) z=0)
    (hdP:∀ z∈radialCylinder U R,(c.regularParallelBasis Γ F z).det≠0)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1≠0) (i:I) :
    connectionAlong (coordinateMovingConnection (coordinateLCMatrix (c.metric g))
      (c.boostedParallelFrame Γ F)) (fun y=>c.chartScaledFrame Γ y i) z=
      c.regularBoostConnection g Γ F i z := by
  let W:=radialCylinder U R
  let V:=W∩{z:E|z 1≠0}
  let P:=c.regularParallelBasis Γ F
  let A:=c.scaledFrameMatrix Γ
  let B:=c.boostedParallelFrame Γ F
  have ho:=radialCylinder_open hU R
  have hv:IsOpen V:=ho.inter (isOpen_ne.preimage
    (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).continuous)
  have hzv:z∈V:=⟨hz,hr⟩
  have hA:=c.scaledFrameMatrix_smooth hg hsub hU
  have hPf(a b:I):AllGeneratorFlat W (fun y=>P y a b) :=
    c.regularParallelBasis_allGeneratorFlat hg hU hsub hF h0 h1 b a
  have hPall(a b:I):ContDiffOn ℝ ∞ (fun y=>P y a b) W:=
    ((allGeneratorFlat_iff ho).mp (hPf a b)).1
  have hPV(a b:I):ContDiffOn ℝ ∞ (fun y=>P y a b) V:=(hPall a b).mono inter_subset_left
  have hFs:ContDiffOn ℝ ∞ F W:=
    contDiffOn_pi.mpr fun i=>contDiffOn_pi.mpr fun j=>((allGeneratorFlat_iff ho).mp (hF i j)).1
  have he:=connectionAlong_factor (G:=coordinateLCMatrix (c.metric g))
    (X:=fun y=>c.chartScaledFrame Γ y i) hv hA hPV
    (B:=B) (fun y hy=>c.boostedParallelFrame_factor hg hU hsub hFs h0 h1 hy.1 hy.2)
    hzv (c.scaledFrameMatrix_det_ne_zero hr (c.chartCalibration_pos hg hsub hz).ne') (hdP z hz)
  change connectionAlong (coordinateMovingConnection (coordinateLCMatrix (c.metric g)) B)
    (fun y=>c.chartScaledFrame Γ y i) z=(P z)⁻¹*(matrixDirection
      (fun y=>c.chartScaledFrame Γ y i) P z+directionalMovingConnection (c.metric g) A i z*P z) at he
  rw [c.regularScaledConnection_eq hg hΩ hU hsub hz hr i] at he
  have hD:matrixDirection (fun y=>c.chartScaledFrame Γ y i) P z=
      (fun a b=>c.regularScaledDerivative Γ i (fun y=>P y a b) z : Matrix I I ℝ) := by
    ext a b
    exact (c.regularScaledDerivative_eq hU (hPf a b) hz hr i).symm
  rw [hD] at he
  simpa only [regularBoostConnection,P,B] using he

theorem boostedFrame_scaled_components {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {F:E→FrameColumns} (hF:ContDiffOn ℝ ∞ F (radialCylinder U R))
    (h0:∀ z∈radialCylinder U R,z 1=0→F z=e)
    (h1:∀ z∈radialCylinder U R,z 1=0→D 1 (fun y=>F y 0 1) z=0)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1≠0)
    (hdP:(c.regularParallelBasis Γ F z).det≠0) (i:I) :
    frameComponents (c.boostedParallelFrame Γ F) (fun y=>c.chartScaledFrame Γ y i) z=
      c.regularInverseBasis Γ F z *ᵥ e i := by
  have hdA:=c.scaledFrameMatrix_det_ne_zero hr (c.chartCalibration_pos hg hsub hz).ne'
  unfold frameComponents regularInverseBasis
  rw [c.boostedParallelFrame_factor hg hU hsub hF h0 h1 hz hr,Matrix.mul_inv_rev,
    ←Matrix.mulVec_mulVec]
  congr 1
  exact frameComponents_frameColumn hdA i

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

