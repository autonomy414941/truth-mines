module

public import TruthMines.Results.KerrDeSitterUniqueness.CarterEquivariantCoordinateMap
import Mathlib.Tactic

/-! # The real principal coframe is the pullback of the normalized Carter coframe -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)
namespace RotatingCarterModel
variable (H:RotatingCarterModel S P Q)

theorem spin_square:
    H.model.a^2=(H.α*Q.polarCoordinate S P 0)^2:=by
  rw [H.spin,mul_pow,Q.radialSign_sq S P,one_mul]

theorem normalized_principal_coframe (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0)
    (p:OrbitPlane)(h:p∈Exterior):
    let r:=H.radius S P Q p.1
    let u:=H.latitude S P Q p.2
    let a:=H.model.a
    let s:=H.timeScale S P Q
    let β:=frameShift S P Q
    let C:=Q.radialSign S P*H.α/(H.xi S P Q)
    Q.radialAxial S P p= C*(-a*(1-u^2)) ∧
    Q.polarAxial S P p=C*(-(r^2+a^2)/a) ∧
    Q.radialTime S P p=C*(s+a*(1-u^2)*β) ∧
    Q.polarTime S P p=C*(s+(r^2+a^2)/a*β):=by
  let r:=H.radius S P Q p.1
  let u:=H.latitude S P Q p.2
  let a:=H.model.a
  let s:=H.timeScale S P Q
  let β:=frameShift S P Q
  let η:=Q.radialSign S P
  let ξ:=H.xi S P Q
  let C:=η*H.α/ξ
  let p0:=Q.polarCoordinate S P 0
  let z:=Q.polarCoordinate S P p.2
  let x:=Q.radialCoordinate S P p.1
  have α0:H.α≠0:=H.αpos.ne'
  have a0:a≠0:=H.spin_ne
  have ξ0:ξ≠0:=(H.xi_pos S P Q).ne'
  have η2:η^2=1:=Q.radialSign_sq S P
  have ae:a=η*(H.α*p0):=H.spin
  have a2:a^2=(H.α*p0)^2:=H.spin_square S P Q
  have Ls:H.L*p0*ξ= -H.α^2:=H.axis_scale
  have LL:H.L*a*ξ= -η*H.α^3:=by
    rw [ae]
    linear_combination η*H.α*Ls
  have L:H.L= -(η*H.α^3)/(a*ξ):=by
    apply (eq_div_iff (mul_ne_zero a0 ξ0)).2
    linear_combination LL
  have ue:u=H.α*z/a:=rfl
  have re:r=H.α*x:=rfl
  have eR:Q.radialAxial S P p=C*(-a*(1-u^2)):=by
    rw [H.axial_r p h,L,ue]
    unfold C
    change -(η*H.α^3)/(a*ξ)*(p0^2-z^2)=η*H.α/ξ*(-a*(1-(H.α*z/a)^2))
    field_simp [a0,ξ0]
    linear_combination η*a2
  have eP:Q.polarAxial S P p=C*(-(r^2+a^2)/a):=by
    rw [H.axial_p p h,L,re]
    unfold C
    change -(η*H.α^3)/(a*ξ)*(p0^2+x^2)=η*H.α/ξ*(-((H.α*x)^2+a^2)/a)
    field_simp [a0,ξ0]
    linear_combination η*a2
  have absT:η*Q.cT.re=|Q.cT.re|:=Q.radialSign_mul S P hT
  have Cs:C*s=1/Q.cT.re:=by
    unfold C s timeScale
    change η*H.α/ξ*(ξ/(H.α*|Q.cT.re|))=1/Q.cT.re
    field_simp [α0,ξ0,hT,abs_ne_zero.mpr hT]
    exact absT
  obtain ⟨nr,np⟩:=Q.principal_cyclic_normalization S P ht hp p h (Q.Rx_ne S P hT h.1)
    (Q.Py_ne S P hD hJ ht hp h.2)
  have eT:Q.radialTime S P p=1/Q.cT.re+(Q.cP.re/Q.cT.re)*Q.radialAxial S P p:=by
    field_simp [hT]
    linear_combination nr
  have eS:Q.polarTime S P p=1/Q.cT.re+(Q.cP.re/Q.cT.re)*Q.polarAxial S P p:=by
    field_simp [hT]
    linear_combination np
  change Q.radialAxial S P p=C*(-a*(1-u^2))∧Q.polarAxial S P p=C*(-(r^2+a^2)/a)∧
    Q.radialTime S P p=C*(s+a*(1-u^2)*β)∧Q.polarTime S P p=C*(s+(r^2+a^2)/a*β)
  refine ⟨eR,eP,?_,?_⟩
  · rw [eT,eR,←Cs]
    unfold β frameShift
    ring
  · rw [eS,eP,←Cs]
    unfold β frameShift
    ring

end RotatingCarterModel
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
