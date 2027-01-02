module

public import TruthMines.Results.KerrDeSitterUniqueness.NariaiDraggingNormalization
public import TruthMines.Results.KerrDeSitterUniqueness.NariaiJacobian
import Mathlib.Tactic

/-! # The genuine global rotating confluent type-D isometry -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

theorem circular_metric_change (s β r u U2 V2 drag gx gy:ℝ):
    let J:Matrix (Fin 4) (Fin 4) ℝ:=Matrix.of
      ![![s,0,0,0],![-β,1,0,0],![0,0,r,0],![0,0,0,u]]
    J.transpose*(circularMetricSqMat4 U2 V2 drag gx gy)*J=
      circularMetricSqMat4 (s^2*U2) V2 (β+s*drag) (r^2*gx) (u^2*gy):=by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;> simp [circularMetricSqMat4,Matrix.mul_apply,Fin.sum_univ_four] <;> ring

variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)
namespace ConfluentQuarticData
variable (H:ConfluentQuarticData S P Q)
namespace NormalizedModel
variable (M:NormalizedModel S P Q H)

theorem normalized_target_metric(q:Vec4):
    kerrNariaiMetric4 M.model (M.toKN S P Q H q)=circularMetricSqMat4
      ((Real.sin (radialCoordinateMap S P Q (q 2)))^2*M.sig0 S P Q H (q 3)/
        ((M.xi S P Q H)^2*(M.horizonFactor S P Q H)^2))
      (M.latitudeWeight S P Q H (q 3)*(M.horizonFactor S P Q H)^2/
        ((M.xi S P Q H)^2*M.sig0 S P Q H (q 3)))
      (M.dragCoefficient S P Q H*Real.cos (radialCoordinateMap S P Q (q 2)))
      (M.sig0 S P Q H (q 3)/M.factorB S P Q H)
      (M.sig0 S P Q H (q 3)/M.latitudeWeight S P Q H (q 3)):=by
  let t:=M.model.s_p^2
  let x:=radialCoordinateMap S P Q (q 2)
  let u:=M.latitude S P Q H (q 3)
  let r:=3*(1-t)/(M.model.Λ*(3+t))
  let D:=M.delta S P Q H (q 3)
  let B:=M.factorB S P Q H
  let ξ:=M.xi S P Q H
  let F:=M.horizonFactor S P Q H
  change circularMetricSqMat4 ((Real.sin x)^2*(r*(1+t*u^2))/(ξ^2*r^2*(1+t)^2))
    ((1-u^2)*r^2*(1+t)^2*D/(ξ^2*(r*(1+t*u^2))))
    ((2*M.model.s_p/(r*(1+t)^2*Real.sqrt B))*Real.cos x) (r*(1+t*u^2)/B)
    (r*(1+t*u^2)/((1-u^2)*D))=_
  have rr:r=M.radialFactor S P Q H:=M.radialNorm.symm
  rw [rr]
  unfold sig0 latitudeWeight horizonFactor dragCoefficient
  change _=circularMetricSqMat4 ((Real.sin x)^2*(M.radialFactor S P Q H*(1+t*u^2))/(ξ^2*(M.radialFactor S P Q H*(1+t))^2))
    (((1-u^2)*D)*(M.radialFactor S P Q H*(1+t))^2/(ξ^2*(M.radialFactor S P Q H*(1+t*u^2))))
    _ _ _
  congr 1 <;> ring

theorem actual_KN_metric_pullback (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0)
    (q:Vec4)(h:q∈exteriorRectDomain4):
    pullbackSym2_4 (M.toKN S P Q H) (kerrNariaiMetric4 M.model) q=S.metric4 q:=by
  let p:OrbitPlane:=(q 2,q 3)
  have hp':p∈Exterior:=h
  have hc:p∈closedOrbitRect2:=⟨Ioo_subset_Icc_self hp'.1,Ioo_subset_Icc_self hp'.2⟩
  obtain ⟨sinx,cosx⟩:=radialCoordinateMap_trig S P Q p.1
  have drag:rigidDragging S+M.timeScale S P Q H*(M.dragCoefficient S P Q H*
      Real.cos (radialCoordinateMap S P Q p.1))=S.drag p:=by
    rw [cosx]
    calc
      _=rigidDragging S+(M.timeScale S P Q H*M.dragCoefficient S P Q H*orientation S P Q)*Real.cos p.1:=by ring
      _=_:=by rw [M.dragging_amplitude_normalized S P Q H hD ht hp hJ hT,
        H.dragging_cosine S P Q hD ht hp hJ hT p hp']
  unfold pullbackSym2_4
  rw [M.toKN_jacobian S P Q H q,M.normalized_target_metric S P Q H q,circular_metric_change]
  change circularMetricSqMat4 ((M.timeScale S P Q H)^2*((Real.sin (radialCoordinateMap S P Q p.1))^2*
      M.sig0 S P Q H p.2/((M.xi S P Q H)^2*(M.horizonFactor S P Q H)^2)))
    (M.latitudeWeight S P Q H p.2*(M.horizonFactor S P Q H)^2/((M.xi S P Q H)^2*M.sig0 S P Q H p.2))
    (rigidDragging S+M.timeScale S P Q H*(M.dragCoefficient S P Q H*Real.cos (radialCoordinateMap S P Q p.1)))
    ((orientation S P Q)^2*(M.sig0 S P Q H p.2/M.factorB S P Q H))
    ((Q.Py S P p.2/Q.polarCoordinate S P 0)^2*(M.sig0 S P Q H p.2/M.latitudeWeight S P Q H p.2))=_
  rw [sinx,drag,orientation_sq S P Q,one_mul,←M.stationary_weight S P Q H hD ht hp hJ hT p hp',
    ←M.axial_weight S P Q H hD ht hp hJ hT p hp',
    ←M.radial_orbit_weight S P Q H hD ht hp hJ hT p hc,
    ←M.polar_orbit_weight S P Q H hD ht hp hJ hT p hp']
  rfl

theorem actual_KN_isometry (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0):
    Nonempty (IsEquivariantlyIsometricToKerrNariai4 S M.model):=
  ⟨{
    s:=M.timeScale S P Q H
    B:=rigidDragging S
    s_pos:=M.timeScale_pos S P Q H
    Υ:=M.toKN S P Q H
    Υ_inv:=M.fromKN S P Q H
    Υ_smooth:=M.toKN_smooth S P Q H
    Υ_inv_smooth:=M.fromKN_smooth S P Q H hD ht hp hJ
    Υ_maps:=M.toKN_maps S P Q H hD ht hp hJ
    Υ_inv_maps:=M.fromKN_maps S P Q H hD ht hp hJ
    Υ_left_inv:=M.fromKN_toKN S P Q H hD ht hp hJ
    Υ_right_inv:=M.toKN_fromKN S P Q H hD ht hp hJ
    axial_equivariant:=fun θ q _=>M.toKN_axial_equivariant S P Q H θ q
    stationary_equivariant:=fun τ q _=>M.toKN_time_equivariant S P Q H τ q
    metric_pullback_eq:=M.actual_KN_metric_pullback S P Q H hD ht hp hJ hT }⟩

end NormalizedModel
end ConfluentQuarticData
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
