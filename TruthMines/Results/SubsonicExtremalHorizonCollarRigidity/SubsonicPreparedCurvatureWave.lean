/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedWaveJet
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicAffineVacuumWave
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicAffineScalarFrame

/-!
# Exact finite-polynomial wave source for the actual frame

The genuine vacuum curvature components satisfy the scalar wave
identity. All first-order connection terms are transferred to the
regular scaled fields by the actual matrix P and product rule.
After the scalar Hessian subtraction is restored, the second
scaled directional derivatives are exactly the principal matrix
contracted against the already verified finite polynomial source.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

lemma cylDirection_frame_factor {A B:MetricField} {M:Matrix I I ℝ} {z:E}
    (h:B z=A z*M) (f:E→ℝ) (i:I) :
    cylDirection (frameColumn B i) f z=∑ a:I,M a i*cylDirection (frameColumn A a) f z := by
  have he (a:I):B z a i=∑ b:I,A z a b*M b i:=congrFun (congrFun h a) i
  unfold cylDirection frameColumn
  simp only [he,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>by ring

lemma connectionAlong_frame_factor (C:I→MetricField) {A B:MetricField} {M:Matrix I I ℝ} {z:E}
    (h:B z=A z*M) (i:I) :
    connectionAlong C (frameColumn B i) z=∑ a:I,M a i • connectionAlong C (frameColumn A a) z := by
  have he (a:I):B z a i=∑ b:I,A z a b*M b i:=congrFun (congrFun h a) i
  ext k j
  change (∑ a:I,B z a i*C a z k j)=∑ b:I,M b i*(∑ a:I,A z a b*C a z k j)
  simp only [he,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>by ring

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c:NormalChart4 S} {g:MetricField} (P:PreparedRadialFrame c g)

lemma jet_boostConnection {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) {z:E} (hz:z∈P.V) (a:I) :
    directionalMovingConnection (c.metric g) (P.boost Γ) a z=(P.jet Γ z).C a := by
  unfold directionalMovingConnection
  rw [connectionAlong_frame_factor _ (P.boost_factor hg z hz) a]
  ext i j
  change (∑ l:I,P.basis Γ z l a*
    connectionAlong (coordinateMovingConnection (coordinateLCMatrix (c.metric g)) (P.boost Γ))
      (fun y=>c.chartScaledFrame Γ y l) z i j)=_
  simp_rw [P.conn_eq hg hΩ z hz]
  rfl

lemma jet_boostDerivative {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {f:E→ℝ}
    (hf:AllGeneratorFlat P.W f) {z:E} (hz:z∈P.V) (a:I) :
    cylDirection (frameColumn (P.boost Γ) a) f z=
      ∑ l:I,P.basis Γ z l a*c.regularScaledDerivative Γ l f z := by
  rw [cylDirection_frame_factor (P.boost_factor hg z hz) f a]
  apply Finset.sum_congr rfl
  intro l _
  rw [c.regularScaledDerivative_eq P.open_U hf hz.1 hz.2]
  rfl

lemma jet_curvDerivative {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) {z:E} (hz:z∈P.V)
    (a i:I) (j:Fin 3→I) :
    cylDirection (frameColumn (P.boost Γ) a) (fun y=>P.curv Γ y i j) z=(P.jet Γ z).dT a i j := by
  rw [P.jet_boostDerivative hg (P.curv_flat hg hΩ i j) hz a]
  rfl

lemma jet_connDerivative {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) {z:E} (hz:z∈P.V)
    (a b:I) :
    matrixDirection (frameColumn (P.boost Γ) a) (directionalMovingConnection (c.metric g) (P.boost Γ) b) z=
      (P.jet Γ z).dC a b := by
  rw [matrixDirection_congr P.V_open
    (fun y hy=>P.jet_boostConnection hg hΩ hy b) hz]
  ext i j
  unfold matrixDirection
  let f:E→ℝ:=fun y=>∑ q:I,P.basis Γ y q b*P.conn Γ q y i j
  have hflat:AllGeneratorFlat P.W f:=AllGeneratorFlat.sum P.W_open univ fun q _=>
    (P.basis_flat hg hΩ q b).mul P.W_open (P.conn_flat hg hΩ q i j)
  change cylDirection (frameColumn (P.boost Γ) a) f z=_
  rw [P.jet_boostDerivative hg hflat hz a]
  unfold SubsonicWaveJet.dC
  apply Finset.sum_congr rfl
  intro l _
  rw [c.regularScaledDerivative_eq P.open_U hflat hz.1 hz.2 l]
  have hB(q:I):ContDiffOn ℝ ∞ (fun y=>P.basis Γ y q b) P.W:=P.basis_smooth hg hΩ q b
  have hA(q:I):ContDiffOn ℝ ∞ (fun y=>P.conn Γ q y i j) P.W:=
    ((allGeneratorFlat_iff P.W_open).mp (P.conn_flat hg hΩ q i j)).1
  unfold f
  rw [cylDirection_sum P.W_open (fun q=>(hB q).mul (hA q)) hz.1]
  simp_rw [cylDirection_mul P.W_open (hB _) (hA _) hz.1]
  change _=P.basis Γ z l a*∑ q:I,
    (c.regularScaledDerivative Γ l (fun y=>P.basis Γ y q b) z*P.conn Γ q z i j+
      P.basis Γ z q b*c.regularScaledDerivative Γ l (fun y=>P.conn Γ q y i j) z)
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  rw [c.regularScaledDerivative_eq P.open_U (P.basis_flat hg hΩ q b) hz.1 hz.2 l,
    c.regularScaledDerivative_eq P.open_U (P.conn_flat hg hΩ q i j) hz.1 hz.2 l]

lemma jet_scaledConnection {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) {z:E} (hz:z∈P.V)
    (a:I) :
    (P.jet Γ z).scaledConn a=directionalMovingConnection (c.metric g) (c.scaledFrameMatrix Γ) a z := by
  let J:=P.jet Γ z
  let B:=P.basis Γ z
  let L:=P.invBasis Γ z
  let Dm:Matrix I I ℝ:=fun i j=>c.regularScaledDerivative Γ a (fun y=>P.basis Γ y i j) z
  let C:=c.regularScaledConnection g Γ a z
  have hB:B*L=1:=Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (P.basis_det hg z hz.1))
  change (B*P.conn Γ a z-Dm)*L=_
  rw [c.regularScaledConnection_eq hg hΩ P.open_U P.W_sub hz.1 hz.2]
  have hA:P.conn Γ a z=L*(Dm+C*B):=rfl
  rw [hA,←mul_assoc B L,hB,one_mul]
  change (Dm+C*B-Dm)*L=C
  rw [add_sub_cancel_left,Matrix.mul_assoc,hB,mul_one]

lemma jet_curvatureError {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) {z:E} (hz:z∈P.V)
    (a b i:I) (j:Fin 3→I) :
    affineTensorWaveError (c.metric g) (P.boost Γ) (P.curv Γ) z a b i j=
      (P.jet Γ z).error a b i j := by
  unfold affineTensorWaveError SubsonicWaveJet.error
  simp only [P.jet_connDerivative hg hΩ hz,P.jet_boostConnection hg hΩ hz,
    P.jet_curvDerivative hg hΩ hz]
  rfl

theorem preparedCurvature_wave {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) {z:E} (hz:z∈P.V)
    (i:I) (j:Fin 3→I) :
    (∑ a:I,∑ b:I,(P.jet Γ z).Q a b*
      cylDirection (fun y=>c.chartScaledFrame Γ y a)
        (cylDirection (fun y=>c.chartScaledFrame Γ y b) (fun y=>P.curv Γ y i j)) z)=
      (P.jet Γ z).waveRhs i j := by
  let J:=P.jet Γ z
  let t:=fun y=>P.curv Γ y i j
  have hsub:P.V⊆c.spacetimeDomain:=fun _ hy=>P.W_sub hy.1
  have ht (a:I)(l:Fin 3→I):ContDiffOn ℝ ∞ (fun y=>P.curv Γ y a l) P.V:=
    (((allGeneratorFlat_iff P.W_open).mp (P.curv_flat hg hΩ a l)).1).mono inter_subset_left
  have hW:=c.affineFrameRiemann_scalar_wave hg.toGaussianNullVacuumData4 P.V_open hsub
    (P.boost_smooth hg hΩ) (P.boost_det hg) ht (fun y hy=>P.curv_eq hg hΩ y hy) hz i j
  rw [P.gram_eq hg z hz] at hW
  simp_rw [P.jet_curvatureError hg hΩ hz] at hW
  change coordinateScalarWave (c.metric g) t z=
    frameVacuumPenrose J.N J.T i j-∑ a:I,∑ b:I,J.N a b*J.error a b i j at hW
  have hS:=coordinateScalarWave_frame P.V_open (c.metric g)
    (c.scaledFrameMatrix_smooth hg P.W_sub P.open_U)
    (fun y hy=>c.metric_det_ne_zero hg.toGaussianNullVacuumData4 (hsub hy))
    (fun y hy=>c.scaledFrameMatrix_det_ne_zero hy.2 (c.chartCalibration_pos hg P.W_sub hy.1).ne')
    (ht i j) hz
  rw [show movingGram (c.metric g) (c.scaledFrameMatrix Γ) z=c.chartScaledBlock g Γ z from
    c.scaledFrameMatrix_gram hg P.open_U P.W_sub hz.1 hz.2,←P.jet_principal hg hz] at hS
  have hE (s:I):cylDirection (frameColumn (c.scaledFrameMatrix Γ) s) t z=J.ET s i j :=
    (c.regularScaledDerivative_eq P.open_U (P.curv_flat hg hΩ i j) hz.1 hz.2 s).symm
  have hSC:coordinateScalarWave (c.metric g) t z=∑ a:I,∑ b:I,J.Q a b*
      (cylDirection (fun y=>c.chartScaledFrame Γ y a)
        (cylDirection (fun y=>c.chartScaledFrame Γ y b) t) z-
        ∑ s:I,J.scaledConn a s b*J.ET s i j) :=by
    rw [hS]
    refine Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>?_
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun s _=>?_
    rw [←P.jet_scaledConnection hg hΩ hz a,hE s]
  unfold SubsonicWaveJet.waveRhs
  simp only [mul_sub,Finset.sum_sub_distrib] at hSC
  linarith only [hW,hSC]

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
