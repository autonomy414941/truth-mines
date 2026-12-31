/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.ErgoregionPolynomial
public import TruthMines.Results.BlackRingRigidity.RingFactoredCoefficients
public import TruthMines.Results.BlackRingRigidity.RingConnectionTable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Scalar contraction giving the stationary-null tangent Hessian in the
canonical ring chart, with the actual angular normalization. The
horizon limit is the constant specified in the reviewed blueprint.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.BlackRingRigidity.RingModel
open RationalExpr

def Gprime (ν η : ℝ) := ν-2*η-3*ν*η^2

def dTimeTime (ν ξ : ℝ) := -lam ν/F ν ξ
def dTimeRing (ν ξ : ℝ) := cross ν/F ν ξ
def dRingRing (ν ξ η : ℝ) :=
  -(cross ν)^2/F ν ξ *
    (2*(1+η)*F ν η-(1+η)^2*lam ν)/(F ν η)^2 -
  scaleSq ν*angleScaleSq ν*F ν ξ*
    (Gprime ν η*F ν η/(ξ-η)^2+2*G ν η*F ν η/(ξ-η)^3-
      G ν η*lam ν/(ξ-η)^2)/(F ν η)^2

theorem dTimeTime_expr {ν : ℝ} (x : E) :
    (deriv 2 (exprA ν)).value x=dTimeTime ν (x 1) := by
  simp [exprA,exprF,dTimeTime,e,Pi.single_apply,F,div_eq_mul_inv]
  <;> ring

theorem dTimeRing_expr {ν : ℝ} (x : E) :
    (deriv 2 (exprB ν)).value x=dTimeRing ν (x 1) := by
  simp [exprB,exprF,dTimeRing,e,Pi.single_apply,F,div_eq_mul_inv]
  <;> ring

theorem null_time_block {ν ξ η : ℝ} (hFξ : F ν ξ≠0) (hFη : F ν η≠0)
    (hd : ξ-η≠0) (U : ℝ) :
    timeTime ν ξ η*(cross ν*(1+η)*U)^2+
      2*timeRing ν ξ η*(cross ν*(1+η)*U)*(F ν η*U)+
      ringRing ν ξ η*(F ν η*U)^2 =
      -(scaleSq ν*angleScaleSq ν*F ν ξ*G ν η*F ν η/(ξ-η)^2)*U^2 := by
  unfold timeTime timeRing ringRing
  field_simp [hFξ,hFη,hd]
  ring

theorem null_time_block_rate {ν ξ η : ℝ} (hFξ : F ν ξ≠0) (hFη : F ν η≠0)
    (hd : ξ-η≠0) (U : ℝ) :
    dTimeTime ν ξ*(cross ν*(1+η)*U)^2+
      2*dTimeRing ν ξ*(cross ν*(1+η)*U)*(F ν η*U)+
      dRingRing ν ξ η*(F ν η*U)^2 =
      -scaleSq ν*angleScaleSq ν*F ν ξ*
        ((Gprime ν η*F ν η-G ν η*lam ν)/(ξ-η)^2+
          2*G ν η*F ν η/(ξ-η)^3)*U^2 := by
  unfold dTimeTime dTimeRing dRingRing
  field_simp [hFξ,hFη,hd]
  ring

theorem cubic_factor_in_F (ν η : ℝ) :
    (Gprime ν η*F ν η-G ν η*lam ν)*(1+ν^2)= -ergoregionCubic ν η := by
  unfold Gprime F lam G ergoregionCubic
  field_simp [show 1+ν^2≠0 by positivity]
  ring

/-- Scalar Hessian factor on the stationary-null tangent plane; W is
the sum of the two orthogonal latitude contributions. Its null relation
is not a separate hypothesis about the model, but will be supplied
by the actual metric equation. -/
theorem stationary_null_hessian_scalar {ν ξ η W U : ℝ}
    (hν : 0<ν) (hν1 : ν<1) (hFξ : F ν ξ≠0) (hFη : F ν η≠0)
    (hGη : G ν η≠0) (hd : ξ-η≠0)
    (hnull : W+timeTime ν ξ η*(cross ν*(1+η)*U)^2+
      2*timeRing ν ξ η*(cross ν*(1+η)*U)*(F ν η*U)+
      ringRing ν ξ η*(F ν η*U)^2=0) :
    (1/2)*(radialRadial ν ξ η)⁻¹ *
      (2*W/(ξ-η) + dTimeTime ν ξ*(cross ν*(1+η)*U)^2+
        2*dTimeRing ν ξ*(cross ν*(1+η)*U)*(F ν η*U)+
        dRingRing ν ξ η*(F ν η*U)^2) =
      -G ν η*ergoregionCubic ν η*U^2/(2*(1+ν^2)^2) := by
  have hN := null_time_block hFξ hFη hd U
  have hD := null_time_block_rate hFξ hFη hd U
  have hw : W=(scaleSq ν*angleScaleSq ν*F ν ξ*G ν η*F ν η/(ξ-η)^2)*U^2 := by
    linear_combination hnull-hN
  rw [hw]
  have hsum :
      2*(scaleSq ν*angleScaleSq ν*F ν ξ*G ν η*F ν η/(ξ-η)^2*U^2)/(ξ-η) +
      dTimeTime ν ξ*(cross ν*(1+η)*U)^2+
        2*dTimeRing ν ξ*(cross ν*(1+η)*U)*(F ν η*U)+
        dRingRing ν ξ η*(F ν η*U)^2 =
        -scaleSq ν*angleScaleSq ν*F ν ξ*
          ((Gprime ν η*F ν η-G ν η*lam ν)/(ξ-η)^2)*U^2 := by
    linear_combination (norm := skip) hD
    field_simp [hd]
    ring
  rw [hsum]
  have hC : Gprime ν η*F ν η-G ν η*lam ν=
      -ergoregionCubic ν η/(1+ν^2) :=
    (eq_div_iff (by positivity : 1+ν^2≠0)).mpr (cubic_factor_in_F ν η)
  rw [hC]
  unfold radialRadial angleScaleSq
  have hR : scaleSq ν≠0 := div_ne_zero (by positivity) (sub_pos.mpr hν1).ne'
  field_simp [hd,hFξ,hGη,hR,show 1+ν^2≠0 by positivity]

theorem cubic_at_horizon {ν : ℝ} (hν : 0<ν) :
    ergoregionCubic ν (-1/ν)= -(1-ν^2)^2/ν := by
  unfold ergoregionCubic
  field_simp [hν.ne']
  ring

/-- The actual constant after changing η to ρ and dividing by ρ-1.
The expression on the left is regular at the horizon. -/
theorem horizon_divided_scalar {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) (T : ℝ) :
    let η := -1/ν
    (1/(ν*η^2))*(η^2-1)*ergoregionCubic ν η/(2*(1+ν^2)^2) *
        (T/(cross ν*(1+η)))^2 = -(1-ν)^3/(4*ν^2)*T^2 := by
  dsimp only
  rw [cubic_at_horizon hν]
  simp only [div_pow,mul_pow,cross_sq hν]
  have h1 : 1-ν≠0 := (sub_pos.mpr hν1).ne'
  have hp : 1+ν≠0 := by positivity
  have h2 : 1+(-1/ν)≠0 := by
    intro h
    have he := congrArg (ν*·) h
    field_simp [hν.ne'] at he
    linarith
  have hpoly : 1-ν*2+ν^2≠0 := by
    rw [show 1-ν*2+ν^2=(1-ν)^2 by ring]
    exact pow_ne_zero 2 h1
  field_simp [hν.ne',h1,hp,h2,hpoly,show 1+ν^2≠0 by positivity]
  try ring
  all_goals field_simp [hpoly]
  all_goals ring

end TruthMines.Results.BlackRingRigidity.RingModel
