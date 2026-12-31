/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedRadialFrame

/-!
# The exact radial transport equations for the regular frame

The inverse basis and connection are actual geometric fields. Their
radial derivatives follow from the torsion and curvature equations
of the true boosted frame. The radial column of the inverse basis
and the radial connection are constant by the verified affine
parallel solution. Thus the right hand side is a finite polynomial
in the inverse basis, connection, and actual curvature: no
derivatives are hidden in an input assumption.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c:NormalChart4 S} {g:MetricField} (P:PreparedRadialFrame c g)

def inverseColumn (Γ:E4→ℝ) (i:I) (z:E) : E := P.invBasis Γ z *ᵥ e i

lemma inverseColumn_entry (Γ:E4→ℝ) (i a:I) (z:E) :
    P.inverseColumn Γ i z a=P.invBasis Γ z a i := by
  unfold inverseColumn Matrix.mulVec dotProduct
  simp [e,Pi.single_apply]

lemma inverseColumn_eq {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (z:E) (hz:z∈P.V) (i:I) :
    frameComponents (P.boost Γ) (fun y=>c.chartScaledFrame Γ y i) z=P.inverseColumn Γ i z :=
  c.boostedFrame_scaled_components hg P.open_U P.W_sub P.frame_smooth P.frame_init
    (P.frame_init_deriv hg.toGaussianNullVacuumData4) hz.1 hz.2 (P.basis_det hg z hz.1) i

lemma inverseColumn_radial_eq {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (z:E) (hz:z∈P.V) :
    P.inverseColumn Γ 1 z= -e 1 :=(P.radial_geom hg hΩ z hz).2

lemma inverseColumn_transport {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (z:E) (hz:z∈P.V) (i:I) :
    vectorDirection (fun y=>c.chartScaledFrame Γ y 1) (P.inverseColumn Γ i) z =
      -(radialBoostConnection *ᵥ P.inverseColumn Γ i z)+P.conn Γ i z *ᵥ (-e 1)+
        ∑ l:I,scaledStructure 1 i l • P.inverseColumn Γ l z := by
  let C:=coordinateMovingConnection (coordinateLCMatrix (c.metric g)) (P.boost Γ)
  let X:=fun y=>c.chartScaledFrame Γ y 1
  let Y:=fun y=>c.chartScaledFrame Γ y i
  let E0:=fun i y=>c.chartScaledFrame Γ y i
  have hT:=frameComponents_torsion P.V_open
    (Γ:=coordinateLCMatrix (c.metric g))
    (fun y hy i a j=>c.connection_symm_lower hg.toGaussianNullVacuumData4 (P.W_sub hy.1) a i j)
    (P.boost_smooth hg hΩ) (P.boost_det hg)
    (X:=X) (Y:=Y)
    (fun a=>c.scaledFrameMatrix_smooth hg P.W_sub P.open_U a 1)
    (fun a=>c.scaledFrameMatrix_smooth hg P.W_sub P.open_U a i) hz
  change vectorDirection X (frameComponents (P.boost Γ) Y) z+
      connectionAlong C X z *ᵥ frameComponents (P.boost Γ) Y z-
      (vectorDirection Y (frameComponents (P.boost Γ) X) z+
      connectionAlong C Y z *ᵥ frameComponents (P.boost Γ) X z)=_ at hT
  have hDY:=vectorDirection_congr P.V_open (X:=X)
    (fun y hy=>P.inverseColumn_eq hg y hy i) hz
  have hDX:vectorDirection Y (frameComponents (P.boost Γ) X) z=0 := by
    rw [vectorDirection_congr P.V_open (X:=Y) (Z:=fun _=> -e 1)
      (fun y hy=>(P.inverseColumn_eq hg y hy 1).trans (P.inverseColumn_radial_eq hg hΩ y hy)) hz]
    funext a
    change (∑ b:I,Y z b*D b (fun _ :E=>(-e 1:E) a) z)=0
    simp only [show ∀ b:I,D b (fun _ :E=>(-e 1:E) a) z=0 from
      fun b=>Coordinate.partialAlong_const e b _ z,mul_zero,Finset.sum_const_zero]
  have hbr:frameComponents (P.boost Γ) (cylBracket X Y) z=
      ∑ l:I,scaledStructure 1 i l • P.inverseColumn Γ l z := by
    unfold frameComponents
    rw [c.chartScaledFrame_bracket hg P.open_U P.W_sub hz.1 hz.2 1 i,Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Matrix.mulVec_smul]
    congr 1
    exact P.inverseColumn_eq hg z hz l
  rw [hDY,hDX,hbr,P.conn_eq hg hΩ z hz 1,P.conn_eq hg hΩ z hz i,
    P.inverseColumn_eq hg z hz i,P.inverseColumn_eq hg z hz 1,
    (P.radial_geom hg hΩ z hz).1,P.inverseColumn_radial_eq hg hΩ z hz,zero_add] at hT
  calc
    _=(vectorDirection X (P.inverseColumn Γ i) z+radialBoostConnection *ᵥ P.inverseColumn Γ i z-
        P.conn Γ i z *ᵥ (-e 1))-
      radialBoostConnection *ᵥ P.inverseColumn Γ i z+P.conn Γ i z *ᵥ (-e 1):=by abel
    _=_:=by rw [hT];abel

/-- Directional derivative of the genuine connection along the
radial field, with all brackets and all curvature indices. -/
lemma conn_transport_scaled {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (z:E) (hz:z∈P.V) (i:I) :
    matrixDirection (fun y=>c.chartScaledFrame Γ y 1) (P.conn Γ i) z =
      P.conn Γ i z*radialBoostConnection-radialBoostConnection*P.conn Γ i z+
        (∑ l:I,scaledStructure 1 i l • P.conn Γ l z)+
        c.regularScaledCurvature g Γ P.frame 1 i z := by
  have hD (a b:I):c.regularScaledDerivative Γ i (fun y=>P.conn Γ 1 y a b) z=0 := by
    rw [c.regularScaledDerivative_eq P.open_U (P.conn_flat hg hΩ 1 a b) hz.1 hz.2 i]
    unfold cylDirection
    have he (j:I):D j (fun y=>P.conn Γ 1 y a b) z=0:=
      D_const_on_open P.V_open (fun y hy=>congrFun (congrFun (P.radial_geom hg hΩ y hy).1 a) b) hz j
    simp [he]
  have hD':(fun a b=>c.regularScaledDerivative Γ i (fun y=>P.conn Γ 1 y a b) z : Matrix I I ℝ)=0:=by
    ext a b
    exact hD a b
  have hA:matrixDirection (fun y=>c.chartScaledFrame Γ y 1) (P.conn Γ i) z=
      (fun a b=>c.regularScaledDerivative Γ 1 (fun y=>P.conn Γ i y a b) z : Matrix I I ℝ) := by
    ext a b
    exact (c.regularScaledDerivative_eq P.open_U (P.conn_flat hg hΩ i a b) hz.1 hz.2 1).symm
  let DA:Matrix I I ℝ:=fun a b=>c.regularScaledDerivative Γ 1 (fun y=>P.conn Γ i y a b) z
  let DB:Matrix I I ℝ:=fun a b=>c.regularScaledDerivative Γ i (fun y=>P.conn Γ 1 y a b) z
  have hDA:matrixDirection (fun y=>c.chartScaledFrame Γ y 1) (P.conn Γ i) z=DA:=hA
  have hDB:DB=0:=hD'
  rw [hDA]
  change DA=P.conn Γ i z*radialBoostConnection-radialBoostConnection*P.conn Γ i z+
    (∑ l:I,scaledStructure 1 i l • P.conn Γ l z)+
    (DA-DB+P.conn Γ 1 z*P.conn Γ i z-P.conn Γ i z*P.conn Γ 1 z-
      ∑ l:I,scaledStructure 1 i l • P.conn Γ l z)
  rw [hDB,(P.radial_geom hg hΩ z hz).1]
  abel

/-- The contracted scaled curvature is obtained by inverse basis
contraction of the actual curvature tensor. -/
lemma scaledCurvature_from_curv {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (z:E) (hz:z∈P.W) (i j a b:I) :
    c.regularScaledCurvature g Γ P.frame i j z a b=
      ∑ l:I,∑ m:I,P.invBasis Γ z l i*P.invBasis Γ z m j*
        P.curv Γ z a ![b,l,m] := by
  let R:Matrix I I ℝ:=fun i j=>c.regularScaledCurvature g Γ P.frame i j z a b
  let B:=P.basis Γ z
  let L:=P.invBasis Γ z
  let T:Matrix I I ℝ:=fun l m=>P.curv Γ z a ![b,l,m]
  have hT:T=Bᵀ*R*B := by
    ext l m
    unfold T curv regularBoostedCurvature
    change (∑ i:I,∑ j:I,B i l*B j m*R i j)=_
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun i _=>by ring
  have hBL:B*L=1:=Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (P.basis_det hg z hz))
  have hLT:Lᵀ*Bᵀ=1:=by rw [←Matrix.transpose_mul,hBL,Matrix.transpose_one]
  have hR:Lᵀ*T*L=R := by
    rw [hT]
    calc
      _=(Lᵀ*Bᵀ)*R*(B*L):=by noncomm_ring
      _=_:=by rw [hLT,hBL,one_mul,mul_one]
  have he:=congrFun (congrFun hR i) j
  change (Lᵀ*T*L) i j=R i j at he
  change R i j=∑ l:I,∑ m:I,L l i*L m j*T l m
  rw [←he]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _=>Finset.sum_congr rfl fun m _=>by ring

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
