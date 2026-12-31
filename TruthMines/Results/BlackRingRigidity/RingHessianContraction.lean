/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingHessianAlgebra
public import TruthMines.Results.BlackRingRigidity.ReferenceNormal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The native canonical Hessian contraction on the stationary tangent
plane, before imposing nullity.  Keeping the metric form term makes
the equality extend continuously even at the collapsing cone. -/

@[expose] public noncomputable section
open Set Matrix TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.BlackRingRigidity.RingModel
open RationalExpr

theorem exprF_deriv2 (ν : ℝ) (x : E) :
    (RationalExpr.deriv 2 (exprF ν (coord 2))).value x=lam ν := by
  simp [exprF,e,Pi.single_apply]

theorem exprF_deriv1_const (ν : ℝ) (x : E) :
    (RationalExpr.deriv 2 (exprF ν (coord 1))).value x=0 := by
  simp [exprF,e,Pi.single_apply]

theorem exprG_deriv2 (ν : ℝ) (x : E) :
    (RationalExpr.deriv 2 (exprG ν (coord 2))).value x=Gprime ν (x 2) := by
  simp [exprG,e,Pi.single_apply,Gprime]
  ring

theorem exprG_deriv1_const (ν : ℝ) (x : E) :
    (RationalExpr.deriv 2 (exprG ν (coord 1))).value x=0 := by
  simp [exprG,e,Pi.single_apply]

theorem diff_deriv2 (x : E) :
    (RationalExpr.deriv 2 difference).value x= -1 := by simp [difference,e,Pi.single_apply]

theorem dRingRing_expr {ν : ℝ} {x : E}
    (hFξ : F ν (x 1)≠0) (hFη : F ν (x 2)≠0) (hd : x 1-x 2≠0) :
    (RationalExpr.deriv 2 (exprC ν)).value x=dRingRing ν (x 1) (x 2) := by
  simp [exprC,exprF_value,exprG_value,exprF_deriv2,exprF_deriv1_const,
    exprG_deriv2,exprG_deriv1_const,diff_deriv2,difference,dRingRing,e,Pi.single_apply]
  field_simp [hFξ,hFη,hd]
  ring

theorem dLatLat_expr {ν : ℝ} {x : E} (hG : G ν (x 1)≠0) (hd : x 1-x 2≠0) :
    (RationalExpr.deriv 2 (exprX ν)).value x=2*latLat ν (x 1) (x 2)/(x 1-x 2) := by
  simp [exprX,exprF_value,exprG_value,exprF_deriv1_const,exprG_deriv1_const,
    difference,latLat,e,Pi.single_apply]
  field_simp [hG,hd]
  ring

theorem dAzAz_expr {ν : ℝ} {x : E} (hd : x 1-x 2≠0) :
    (RationalExpr.deriv 2 (exprP ν)).value x=2*azAz ν (x 1) (x 2)/(x 1-x 2) := by
  simp [exprP,exprG_value,exprG_deriv1_const,difference,azAz,e,Pi.single_apply]
  field_simp [hd]
  ring

theorem canonical_gamma_eta_of_tangent_indices {ν : ℝ} (hν : 0<ν) (hν1 : ν<1)
    {x : E} (hx : x∈belt ν) (i j : I) (hi : i≠2) (hj : j≠2) :
    Coordinate.christoffel D (metric ν) x 2 i j =
      -(1/2)*(radialRadial ν (x 1) (x 2))⁻¹*
        (RationalExpr.deriv 2 (table ν i j)).value x := by
  have hiz : table ν i 2=0 := by
    fin_cases i <;> simp_all [table,sparse]
  have hjz : table ν j 2=0 := by
    fin_cases j <;> simp_all [table,sparse]
  have ht : (exprY ν).value x=radialRadial ν (x 1) (x 2) := table_value ν x 2 2
  rw [← gamma_value hν hν1 hx]
  simp [gamma,sum5,invTable,sparse,hiz,hjz,ht]
  ring

def etaHessian (ν : ℝ) (x u : E) :=
  ∑ i,∑ j, -Coordinate.christoffel D (metric ν) x 2 i j*u i*u j

theorem etaHessian_tangent_contraction {ν : ℝ} (hν : 0<ν) (hν1 : ν<1)
    {x u : E} (hx : x∈belt ν) (hu : u 2=0) :
    etaHessian ν x u=(1/2)*(radialRadial ν (x 1) (x 2))⁻¹*
      (dTimeTime ν (x 1)*(u 0)^2+2*dTimeRing ν (x 1)*u 0*u 4+
        dRingRing ν (x 1) (x 2)*(u 4)^2+
        2*(latLat ν (x 1) (x 2)*(u 1)^2+azAz ν (x 1) (x 2)*(u 3)^2)/(x 1-x 2)) := by
  unfold etaHessian
  simp only [Fin.sum_univ_five,hu,mul_zero,zero_mul,add_zero]
  have hGξ : G ν (x 1)≠0 := hx.2.2.1
  have hGη : G ν (x 2)≠0 := hx.2.2.2.1
  have hFξ : F ν (x 1)≠0 := hx.1
  have hFη : F ν (x 2)≠0 := hx.2.1
  have hd : x 1-x 2≠0 := hx.2.2.2.2
  simp [canonical_gamma_eta_of_tangent_indices hν hν1 hx,table,sparse,
    dTimeTime_expr,dTimeRing_expr,dRingRing_expr hFξ hFη hd,dLatLat_expr hGξ hd,
    dAzAz_expr hd]
  ring

/-- Non-null version of the canonical scalar identity.  The last term is
the actual metric form, not a supplied condition. -/
theorem etaHessian_stationary_tangent {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x u : E}
    (hx : x∈belt ν) (hEta : x 2< -1) (hu : u 2=0)
    (hT : form (metric ν x) (e 0) u=0) :
    etaHessian ν x u =
      -G ν (x 2)*ergoregionCubic ν (x 2)*
        (u 0/(cross ν*(1+x 2)))^2/(2*(1+ν^2)^2) +
      (radialRadial ν (x 1) (x 2))⁻¹ * form (metric ν x) u u/(x 1-x 2) := by
  let ξ := x 1
  let η := x 2
  have hFξ : F ν ξ≠0 := hx.1
  have hFη : F ν η≠0 := hx.2.1
  have hGη : G ν η≠0 := hx.2.2.2.1
  have hd : ξ-η≠0 := hx.2.2.2.2
  have hC : cross ν≠0 := by
    intro h
    have hc := cross_sq hν
    rw [h,zero_pow two_ne_zero] at hc
    have hz : 0 < 2*ν^2*(1+ν)^3/((1-ν)^2*(1+ν^2)^2) :=
      div_pos (by positivity) (mul_pos (sq_pos_of_pos (sub_pos.mpr hν1)) (by positivity))
    exact hz.ne' hc.symm
  have hη : 1+η≠0 := by linarith
  let U := u 0/(cross ν*(1+η))
  have hu0 : u 0=cross ν*(1+η)*U := by
    unfold U
    field_simp [hC,hη]
  have hu4 : u 4=F ν η*U := by
    simp [form,metric,canonical,sparseMetric,Fin.sum_univ_five,e,Pi.single_apply,timeTime,timeRing] at hT
    change -F ν η/F ν ξ*u 0+cross ν*(1+η)/F ν ξ*u 4=0 at hT
    rw [hu0] at hT
    field_simp [hFξ] at hT
    apply (mul_right_cancel₀ (mul_ne_zero hC hη))
    linear_combination hT
  let W := latLat ν ξ η*(u 1)^2+azAz ν ξ η*(u 3)^2
  have hf :
      form (metric ν x) u u =
        W + timeTime ν ξ η*(cross ν*(1+η)*U)^2+
          2*timeRing ν ξ η*(cross ν*(1+η)*U)*(F ν η*U)+
          ringRing ν ξ η*(F ν η*U)^2 := by
    unfold W
    simp [form,metric,canonical,sparseMetric,Fin.sum_univ_five,hu,hu0,hu4]
    ring
  rw [etaHessian_tangent_contraction hν hν1 hx hu]
  change _= -G ν η*ergoregionCubic ν η*U^2/(2*(1+ν^2)^2)+_
  rw [hu0,hu4,hf]
  have hn := null_time_block hFξ hFη hd U
  have hD := null_time_block_rate hFξ hFη hd U
  have hCF : Gprime ν η*F ν η-G ν η*lam ν=
      -ergoregionCubic ν η/(1+ν^2) :=
    (eq_div_iff (by positivity : 1+ν^2≠0)).mpr (cubic_factor_in_F ν η)
  have hN' : W + timeTime ν ξ η*(cross ν*(1+η)*U)^2+
          2*timeRing ν ξ η*(cross ν*(1+η)*U)*(F ν η*U)+
          ringRing ν ξ η*(F ν η*U)^2 =
        W-(scaleSq ν*angleScaleSq ν*F ν ξ*G ν η*F ν η/(ξ-η)^2)*U^2 := by
    linear_combination hn
  have hD' : dTimeTime ν ξ*(cross ν*(1+η)*U)^2+
        2*dTimeRing ν ξ*(cross ν*(1+η)*U)*(F ν η*U)+
        dRingRing ν ξ η*(F ν η*U)^2+2*W/(ξ-η) =
      -scaleSq ν*angleScaleSq ν*F ν ξ*
        ((Gprime ν η*F ν η-G ν η*lam ν)/(ξ-η)^2+
          2*G ν η*F ν η/(ξ-η)^3)*U^2+2*W/(ξ-η) := by
    linear_combination hD
  change (1/2)*(radialRadial ν ξ η)⁻¹*
      (dTimeTime ν ξ*(cross ν*(1+η)*U)^2+
        2*dTimeRing ν ξ*(cross ν*(1+η)*U)*(F ν η*U)+
        dRingRing ν ξ η*(F ν η*U)^2+2*W/(ξ-η)) = _
  rw [hD',hN',hCF]
  have hR : scaleSq ν≠0 := (nonzero_scales hν hν1).1
  dsimp [ξ,η] at hFξ hFη hGη hd ⊢
  unfold radialRadial angleScaleSq
  field_simp [hFξ,hFη,hGη,hd,hR,show 1+ν^2≠0 by positivity]
  ring

end TruthMines.Results.BlackRingRigidity.RingModel
