/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTwistFiniteOrder
import Mathlib.Tactic

/-! # The actual centered conductivity jets at a critical twist point -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem horizonTwist3_axis_deriv (S:Space)(Q:GlobalTwist S)(right:Bool)(y:ℝ)(v:E₃):
    fderiv ℝ (horizonTwist3 S Q right) (axisVector3 y) v=
      orbD 1 Q.Y (horizonOrbit S right (0,y))*v 2:=by
  let f:=horizonTwist S Q right
  have fs:=horizonTwist_smooth S Q right
  obtain ⟨g,_,_,fac⟩:=even_normal_derivative_quotient fs (horizonTwist_even S Q right)
  have h:radialSplit (axisVector3 y)=(0,y):=by
    change (radialProj (axisVector3 y),axisVector3 y 2)=(0,y)
    rw [axisVector3_radial,axisVector3_last]
  have D:HasFDerivAt (horizonTwist3 S Q right)
      ((liftDerivative g (orbD 1 f) (0,y)).comp radialSplit) (axisVector3 y):=by
    unfold horizonTwist3
    rw [lift3_eq]
    have H:=(lift_hasFDerivAt (E:=E₂) fs fac (radialSplit (axisVector3 y))).comp
      (axisVector3 y) radialSplit.hasFDerivAt
    rw [h] at H
    exact H
  rw [D.fderiv,ContinuousLinearMap.comp_apply]
  change liftDerivative g (orbD 1 f) (0,y) (radialProj v,v 2)=_
  change g (‖(0:E₂)‖,y)*innerSL ℝ (0:E₂) (radialProj v)+orbD 1 f (‖(0:E₂)‖,y)*v 2=_
  simp only [norm_zero,innerSL_apply_apply,inner_zero_left,mul_zero,zero_add]
  have H:=horizonOrbitD S right 1 (f:=Q.Y) (p:=(0,y)) (Q.smooth.differentiable (by simp) _)
  change orbD 1 f (0,y)=_ at H
  rw [H]
  norm_num

theorem interiorTwist2_deriv (S:Space)(Q:GlobalTwist S)(z v:E₂):
    fderiv ℝ (interiorTwist2 S Q) z v=
      (v 0)*d S.μ 0 Q.Y (horizonOrbit S false (euclideanPlane z))+
      (v 1)*d S.μ 1 Q.Y (horizonOrbit S false (euclideanPlane z)):=by
  let f:=horizonTwist S Q false
  have h:=((horizonTwist_smooth S Q false).differentiable (by simp) (euclideanPlane z)).hasFDerivAt.comp
    z euclideanPlane.hasFDerivAt
  change fderiv ℝ (f∘euclideanPlane) z v=_
  rw [h.fderiv,ContinuousLinearMap.comp_apply,fderiv_plane_decomp]
  have h₀:=horizonOrbitD S false 0 (f:=Q.Y) (p:=euclideanPlane z) (Q.smooth.differentiable (by simp) _)
  have h₁:=horizonOrbitD S false 1 (f:=Q.Y) (p:=euclideanPlane z) (Q.smooth.differentiable (by simp) _)
  change orbD 0 f (euclideanPlane z)=_ at h₀
  change orbD 1 f (euclideanPlane z)=_ at h₁
  rw [h₀,h₁]
  simp only [ite_true,show (1:Fin 2)≠0 by decide,ite_false,one_mul,orbitNormalScale,Bool.false_eq_true,
    euclideanPlane_apply]
  have d0:d S.μ 0 Q.Y (horizonOrbit S false (z 0,z 1))=
      S.μ⁻¹*orbD 0 Q.Y (horizonOrbit S false (z 0,z 1)):=by
    unfold d directional orbD
    change fderiv ℝ Q.Y _ (S.μ⁻¹,0)=_
    rw [show ((S.μ⁻¹,0):OrbitPlane)=S.μ⁻¹•planarBasis 0 by ext <;> simp [planarBasis],map_smul,smul_eq_mul]
  have d1:d S.μ 1 Q.Y (horizonOrbit S false (z 0,z 1))=
      orbD 1 Q.Y (horizonOrbit S false (z 0,z 1)):=rfl
  rw [d0,d1]

theorem critical_order_ge_two {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {u:E→ℝ}{z:E}(hu:DifferentiableAt ℝ u z)
    (h:fderiv ℝ u z=0){k:ℕ}
    (hk:iteratedFDeriv ℝ k (fun w=>u w-u z) z≠0):2≤k:=by
  by_contra! H
  have K:k=0∨k=1:=by omega
  rcases K with rfl|rfl
  · apply hk
    ext m
    simp
  · apply hk
    ext m
    rw [iteratedFDeriv_one_apply,zero_apply,hu.hasFDerivAt.sub_const (u z) |>.fderiv,h]
    simp

theorem interiorTwist2_critical_order (S:Space)(Q:GlobalTwist S){z:E₂}
    (h0:d S.μ 0 Q.Y (horizonOrbit S false (euclideanPlane z))=0)
    (h1:d S.μ 1 Q.Y (horizonOrbit S false (euclideanPlane z))=0){k:ℕ}
    (hk:iteratedFDeriv ℝ k (fun w=>interiorTwist2 S Q w-interiorTwist2 S Q z) z≠0):2≤k:=by
  apply critical_order_ge_two ((interiorTwist2_smooth S Q).differentiable (by simp) z) _ hk
  ext v
  rw [interiorTwist2_deriv,h0,h1]
  simp

theorem horizonTwist3_critical_order (S:Space)(Q:GlobalTwist S)(right:Bool)(y:ℝ)
    (h:d S.μ 1 Q.Y (horizonOrbit S right (0,y))=0){k:ℕ}
    (hk:iteratedFDeriv ℝ k (fun w=>horizonTwist3 S Q right w-
      horizonTwist3 S Q right (axisVector3 y)) (axisVector3 y)≠0):2≤k:=by
  apply critical_order_ge_two ((horizonTwist3_smooth S Q right).differentiable (by simp) _) _ hk
  ext v
  rw [horizonTwist3_axis_deriv]
  change orbD 1 Q.Y (horizonOrbit S right (0,y))=0 at h
  rw [h]
  simp

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
