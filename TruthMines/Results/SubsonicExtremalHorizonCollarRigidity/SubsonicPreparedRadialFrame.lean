/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicRegularCurvature
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPeriodicCurvatureFlatnessActual
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicWavePolynomial

/-!
# The actual regular data of a radial parallel solution

This packages the ordinary solution of the affine parallel
transport initial-value problem (already constructed on each
compact periodic strip), not an independent collection of
coefficients. All regularity, inverses, boosted Gram and curvature
identities are derived from that solution and the frozen vacuum
geometry. It supplies a compact interface for the coupled PDE
identities.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open NormalChart4

structure PreparedRadialFrame {S:HorizonShell4} (c:NormalChart4 S) (g:MetricField) where
  U : Set E
  R : ℝ
  open_U : IsOpen U
  pos_R : 0<R
  F : ℝ→E→FrameColumns
  smooth_F : ContDiffOn ℝ ∞ (fun p:ℝ×E=>F p.1 p.2) (Ioo (-R) R×ˢ U)
  init_F : ∀ y∈U,F 0 y=e
  domain_F : ∀ r∈Ioo (-R) R,∀ y∈U,y+r • e 1∈c.spacetimeDomain
  ode_F : ∀ r∈Ioo (-R) R,∀ y∈U,∀ i a:I,
    HasDerivAt (fun s=>F s y i a) (-∑ b:I,c.Γc g (y+r • e 1) a 1 b*F r y i b) r

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c:NormalChart4 S} {g:MetricField} (P:PreparedRadialFrame c g)

def W : Set E := radialCylinder P.U P.R
def V : Set E := P.W∩{z:E|z 1≠0}
def frame : E→FrameColumns := liftedRadialFrame P.F

lemma W_open : IsOpen P.W := radialCylinder_open P.open_U P.R
lemma V_open : IsOpen P.V := P.W_open.inter (isOpen_ne.preimage
  (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).continuous)

lemma W_sub : P.W⊆c.spacetimeDomain := by
  intro z hz
  have h:=P.domain_F (z 1) (abs_lt.mp hz.2) (radialScale 0 z) hz.1
  rwa [NormalChart4.radialScale_add_self] at h

lemma frame_smooth : ContDiffOn ℝ ∞ P.frame P.W :=
  liftedRadialFrame_smooth P.smooth_F

lemma frame_init (z:E) (hz:z∈P.W) (hr:z 1=0) : P.frame z=e :=
  liftedRadialFrame_horizon P.init_F hz hr

lemma frame_radial_derivative {Ω:ℝ} (z:E) (hz:z∈P.W) (i a:I) :
    D 1 (fun y=>P.frame y i a) z= -∑ b:I,c.Γc g z a 1 b*P.frame z i b :=
  c.liftedRadialFrame_deriv (Ω:=Ω) P.open_U P.smooth_F P.ode_F hz i a

lemma frame_init_deriv {Ω:ℝ} (hg:GaussianNullVacuumData4 S Ω g) (z:E) (hz:z∈P.W) (hr:z 1=0) :
    D 1 (fun y=>P.frame y 0 1) z=0 :=
  c.liftedRadialFrame_time_radial_zero hg P.open_U P.W_sub P.smooth_F P.init_F P.ode_F hz hr

lemma frame_allGeneratorFlat {Ω:ℝ} (hg:GaussianNullVacuumData4 S Ω g) (hΩ:Ω≠0) (i a:I) :
    AllGeneratorFlat P.W (fun y=>P.frame y i a) :=
  c.liftedPeriodicFrame_allGeneratorFlat P.open_U P.smooth_F P.init_F P.ode_F
    (fun a b=> (c.chartConnection_allGeneratorFlat hg hΩ a 1 b).mono
      c.spacetimeDomain_open P.W_open P.W_sub) i a

def basis (Γ:E4→ℝ) : MetricField := c.regularParallelBasis Γ P.frame
def invBasis (Γ:E4→ℝ) : MetricField := c.regularInverseBasis Γ P.frame
def boost (Γ:E4→ℝ) : MetricField := c.boostedParallelFrame Γ P.frame
def conn (Γ:E4→ℝ) (i:I) : MetricField := c.regularBoostConnection g Γ P.frame i
def curv (Γ:E4→ℝ) (z:E) : IKTensor5 3 := c.regularBoostedCurvature g Γ P.frame z
def refGram (_P:PreparedRadialFrame c g) (Γ:E4→ℝ) : MetricField := c.regularReferenceGram g Γ
def refInv (Γ:E4→ℝ) : MetricField := fun z=>(P.refGram Γ z)⁻¹

lemma basis_det {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (z:E) (hz:z∈P.W) :
    (P.basis Γ z).det≠0 :=
  c.actualRegularParallelBasis_det hg P.pos_R P.open_U P.W_sub P.smooth_F
    P.init_F P.domain_F P.ode_F hz

lemma boost_factor {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (z:E) (hz:z∈P.V) :
    P.boost Γ z=c.scaledFrameMatrix Γ z*P.basis Γ z :=
  c.boostedParallelFrame_factor hg P.open_U P.W_sub P.frame_smooth P.frame_init
    (P.frame_init_deriv hg.toGaussianNullVacuumData4) hz.1 hz.2

lemma boost_det {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (z:E) (hz:z∈P.V) :
    (P.boost Γ z).det≠0 := by
  rw [P.boost_factor hg z hz,Matrix.det_mul]
  exact mul_ne_zero (c.scaledFrameMatrix_det_ne_zero hz.2
    (c.chartCalibration_pos hg P.W_sub hz.1).ne') (P.basis_det hg z hz.1)

lemma basis_flat {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (a b:I) :
    AllGeneratorFlat P.W (fun z=>P.basis Γ z a b) :=
  c.regularParallelBasis_allGeneratorFlat hg P.open_U P.W_sub
    (P.frame_allGeneratorFlat hg.toGaussianNullVacuumData4 hΩ) P.frame_init
    (P.frame_init_deriv hg.toGaussianNullVacuumData4) b a

lemma basis_smooth {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (a b:I) :
    ContDiffOn ℝ ∞ (fun z=>P.basis Γ z a b) P.W :=
  ((allGeneratorFlat_iff P.W_open).mp (P.basis_flat hg hΩ a b)).1

lemma boost_smooth {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (a b:I) :
    ContDiffOn ℝ ∞ (fun z=>P.boost Γ z a b) P.V := by
  refine (show ContDiffOn ℝ ∞ (fun y=>∑ l:I,c.scaledFrameMatrix Γ y a l*P.basis Γ y l b) P.V
    from ContDiffOn.sum fun l _=>(c.scaledFrameMatrix_smooth hg P.W_sub P.open_U a l).mul
      ((P.basis_smooth hg hΩ l b).mono inter_subset_left)).congr ?_
  intro y hy
  rw [P.boost_factor hg y hy]
  rfl

lemma invBasis_flat {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (i j:I) :
    AllGeneratorFlat P.W (fun z=>P.invBasis Γ z i j) :=
  c.regularInverseBasis_allGeneratorFlat hg P.open_U P.W_sub
    (P.frame_allGeneratorFlat hg.toGaussianNullVacuumData4 hΩ) P.frame_init
    (P.frame_init_deriv hg.toGaussianNullVacuumData4) (P.basis_det hg) i j

lemma conn_flat {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (i a b:I) :
    AllGeneratorFlat P.W (fun z=>P.conn Γ i z a b) :=
  c.regularBoostConnection_allGeneratorFlat hg hΩ P.open_U P.W_sub
    (P.frame_allGeneratorFlat hg.toGaussianNullVacuumData4 hΩ) P.frame_init
    (P.frame_init_deriv hg.toGaussianNullVacuumData4) (P.basis_det hg) i a b

lemma conn_eq {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (z:E) (hz:z∈P.V) (i:I) :
    connectionAlong (coordinateMovingConnection (coordinateLCMatrix (c.metric g))
      (P.boost Γ)) (fun y=>c.chartScaledFrame Γ y i) z=P.conn Γ i z :=
  c.regularBoostConnection_eq hg hΩ P.open_U P.W_sub
    (P.frame_allGeneratorFlat hg.toGaussianNullVacuumData4 hΩ) P.frame_init
    (P.frame_init_deriv hg.toGaussianNullVacuumData4) (P.basis_det hg) hz.1 hz.2 i

lemma curv_flat {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (i:I) (j:Fin 3→I) :
    AllGeneratorFlat P.W (fun y=>P.curv Γ y i j) :=
  c.regularBoostedCurvature_allGeneratorFlat hg hΩ P.open_U P.W_sub
    (P.frame_allGeneratorFlat hg.toGaussianNullVacuumData4 hΩ) P.frame_init
    (P.frame_init_deriv hg.toGaussianNullVacuumData4) (P.basis_det hg) i j

lemma curv_eq {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (z:E) (hz:z∈P.V) :
    P.curv Γ z=c.affineFrameRiemann g (P.boost Γ z) z := by
  funext i j
  exact c.regularBoostedCurvature_eq hg hΩ P.open_U P.W_sub
    (P.frame_allGeneratorFlat hg.toGaussianNullVacuumData4 hΩ) P.frame_init
    (P.frame_init_deriv hg.toGaussianNullVacuumData4) (P.basis_det hg) hz.1 hz.2 i j

lemma gram_eq {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (z:E) (hz:z∈P.V) :
    movingGram (c.metric g) (P.boost Γ) z=P.refGram Γ z :=
  c.boostedParallelFrame_gram hg P.pos_R P.W_sub P.init_F P.domain_F P.ode_F hz.1 hz.2

lemma radial_geom {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (z:E) (hz:z∈P.V) :
    P.conn Γ 1 z=radialBoostConnection ∧ P.invBasis Γ z*ᵥ e 1= -(e 1) := by
  have h1:=c.boostedParallelFrame_radial_connection P.V_open
    (P.frame_smooth.mono inter_subset_left)
    ((c.chartCalibration_smooth hg.smooth_Γ P.W_sub).mono inter_subset_left)
    (fun _ hy=>hy.2) (P.boost_det hg)
    (fun y hy i a=>P.frame_radial_derivative (Ω:=Ω) y hy.1 i a)
    hz
  change connectionAlong (coordinateMovingConnection (coordinateLCMatrix (c.metric g))
    (P.boost Γ)) (fun y=>c.chartScaledFrame Γ y 1) z=radialBoostConnection at h1
  rw [P.conn_eq hg hΩ z hz 1] at h1
  refine ⟨h1,?_⟩
  have hrow: P.frame z 1=e 1 :=
    c.radialParallel_radial_vector hg.toGaussianNullVacuumData4 P.pos_R
      (fun r hr=>P.domain_F r hr (radialScale 0 z) hz.1.1)
      (P.init_F _ hz.1.1) (fun r hr=>P.ode_F r hr _ hz.1.1) (abs_lt.mp hz.1.2)
  have hB: P.boost Γ z*ᵥ e 1= z 1 • e 1 := by
    funext a
    unfold boost boostedParallelFrame Matrix.mulVec dotProduct
    simp [e,Pi.single_apply,parallelScale,hrow,Pi.smul_apply,smul_eq_mul]
  have hcomp:=c.boostedFrame_scaled_components hg P.open_U P.W_sub P.frame_smooth P.frame_init
    (P.frame_init_deriv hg.toGaussianNullVacuumData4) hz.1 hz.2 (P.basis_det hg z hz.1) 1
  change (P.boost Γ z)⁻¹ *ᵥ (c.chartScaledFrame Γ z 1)=P.invBasis Γ z*ᵥ e 1 at hcomp
  rw [←hcomp,show c.chartScaledFrame Γ z 1= -(z 1 • e 1) by simp [chartScaledFrame,neg_smul],
    ←hB,Matrix.mulVec_neg,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (P.boost_det hg z hz)),Matrix.one_mulVec]

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
