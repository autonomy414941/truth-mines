/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicChartScaledFrameNaturality

/-!
# Actual inverse-basis and moving-connection overlap equalities

The genuine frame and calibrated scaled basis intertwiners
determine the inverse-basis transformation. The actual
Christoffel pullback determines the inhomogeneous connection
transformation. The matrices in the two relations are precisely
the true local geometric coefficient matrices, ready to be
differentiated in the ordinary generator direction.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c d:NormalChart4 S} {g:MetricField}
    (P:PreparedRadialFrame c g) (Q:PreparedRadialFrame d g)

lemma boost_invBasis_eq_scaled {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z:E} (hz:z∈P.V):
    P.boost Γ z*P.invBasis Γ z=c.scaledFrameMatrix Γ z :=by
  rw [P.boost_factor hg z hz,Matrix.mul_assoc]
  change c.scaledFrameMatrix Γ z*(P.basis Γ z*(P.basis Γ z)⁻¹)=_
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (P.basis_det hg z hz.1)),mul_one]

lemma inverseBasis_transition {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {z w:E} (hz:z∈P.V) (hw:w∈Q.V) {J:Matrix I I ℝ}
    (hB:J*P.boost Γ z=Q.boost Γ w*J)
    (hE:J*c.scaledFrameMatrix Γ z=d.scaledFrameMatrix Γ w*J):
    J*P.invBasis Γ z=Q.invBasis Γ w*J :=by
  have hh:Q.boost Γ w*(J*P.invBasis Γ z)=Q.boost Γ w*(Q.invBasis Γ w*J):=by
    calc
      _=(J*P.boost Γ z)*P.invBasis Γ z:=by rw [hB];noncomm_ring
      _=J*(P.boost Γ z*P.invBasis Γ z):=by noncomm_ring
      _=J*c.scaledFrameMatrix Γ z:=by rw [P.boost_invBasis_eq_scaled hg hz]
      _=d.scaledFrameMatrix Γ w*J:=hE
      _=(Q.boost Γ w*Q.invBasis Γ w)*J:=by rw [Q.boost_invBasis_eq_scaled hg hw]
      _=_:=by noncomm_ring
  have he:=congrArg (fun A:Matrix I I ℝ=>(Q.boost Γ w)⁻¹*A) hh
  simpa only [Matrix.nonsing_inv_mul_cancel_left _ _
    (isUnit_iff_ne_zero.mpr (Q.boost_det hg w hw))] using he

theorem prepared_overlap_inverse_connection {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (s:ℝ)
    {U:Set E} (hU:IsOpen U) (hUP:U⊆P.V)
    (hm:MapsTo (c.helicalChartMap d Ω s) U Q.V)
    (hov:U⊆c.helicalOverlap d Ω s)
    (hframe:∀ z∈U,c.helicalJacobian d Ω s z*P.boost Γ z=
      Q.boost Γ (c.helicalChartMap d Ω s z)*c.helicalJacobian d Ω s z)
    {z:E} (hz:z∈U):
    let F:=c.helicalChartMap d Ω s
    let J:=c.helicalJacobian d Ω s
    J z*P.invBasis Γ z=Q.invBasis Γ (F z)*J z ∧
    (∀ i:I,J z*P.conn Γ i z=
      matrixDirection (fun y=>c.chartScaledFrame Γ y i) J z+
        (∑ l:I,J z l i • Q.conn Γ l (F z))*J z) :=by
  intro F J
  have hS:∀ y∈U,c.helicalStripPoint y:=fun y hy=>
    c.radialCylinder_is_helicalStrip P.pos_R P.W_sub (hUP hy).1
  have hS':∀ y∈Q.V,d.helicalStripPoint y:=fun y hy=>
    d.radialCylinder_is_helicalStrip Q.pos_R Q.W_sub hy.1
  have hE:c.helicalJacobian d Ω s z*c.scaledFrameMatrix Γ z=
      d.scaledFrameMatrix Γ (F z)*c.helicalJacobian d Ω s z:=
    c.scaledFrame_helical_cross d hg s hU Q.V_open hov hm hS hS'
      ((c.chartCalibration_smooth hg.smooth_Γ P.W_sub).mono fun _ hy=>(hUP hy).1)
      ((d.chartCalibration_smooth hg.smooth_Γ Q.W_sub).mono inter_subset_left) hz
  refine ⟨P.inverseBasis_transition Q hg (hUP hz) (hm hz) (hframe z hz) hE,?_⟩
  have hJ(a b:I):ContDiffOn ℝ ∞ (fun y=>J y a b) U:=by
    have hh:=((c.helicalChartMap_smooth d Ω s).fderiv_of_isOpen
      (c.helicalOverlap_open d Ω s) (m:=∞) (by simp)).clm_apply (contDiffOn_const (c:=e b))
    exact ((ContinuousLinearMap.proj a:E→L[ℝ]ℝ).contDiff.comp_contDiffOn hh |>.mono hov).congr
      (fun _ hy=>c.helicalJacobian_entry d Ω s (hov hy) a b)
  intro i
  let X:=fun y=>c.chartScaledFrame Γ y i
  let Y:=fun _ :E=>J z *ᵥ X z
  have hY:Y (F z)=∑ l:I,J z l i • d.chartScaledFrame Γ (F z) l:=by
    funext a
    have he:=congrFun (congrFun hE a) i
    change (∑ b:I,J z a b*c.chartScaledFrame Γ z i b)=
      ∑ b:I,d.chartScaledFrame Γ (F z) b a*J z b i at he
    unfold Y X
    rw [Matrix.mulVec,dotProduct,he]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun l _=>by ring
  have h:=c.helical_moving_connection d hg.toGaussianNullVacuumData4 s hU Q.V_open hov hm
    (fun a b=>(P.boost_smooth hg hΩ a b).mono hUP) (Q.boost_smooth hg hΩ) hJ
    (fun _ hy=>P.boost_det hg _ (hUP hy)) (Q.boost_det hg) hframe X hz
  change J z*connectionAlong (coordinateMovingConnection (coordinateLCMatrix (c.metric g))
    (P.boost Γ)) X z=matrixDirection X J z+
      connectionAlong (coordinateMovingConnection (coordinateLCMatrix (d.metric g))
        (Q.boost Γ)) Y (F z)*J z at h
  rw [P.conn_eq hg hΩ z (hUP hz) i] at h
  have hA: connectionAlong (coordinateMovingConnection (coordinateLCMatrix (d.metric g))
    (Q.boost Γ)) Y (F z)=∑ l:I,J z l i • Q.conn Γ l (F z):=by
    let C:=coordinateMovingConnection (coordinateLCMatrix (d.metric g)) (Q.boost Γ)
    have hv:connectionAlong C Y (F z)=
      connectionAlong C (fun y=>∑ l:I,J z l i • d.chartScaledFrame Γ y l) (F z):=by
      unfold connectionAlong
      rw [hY]
    rw [hv,connectionAlong_scaledSum]
    exact Finset.sum_congr rfl fun l _=>by rw [Q.conn_eq hg hΩ _ (hm hz) l]
  rw [hA] at h
  exact h

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
