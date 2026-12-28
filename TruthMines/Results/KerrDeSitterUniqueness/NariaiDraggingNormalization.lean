module

public import TruthMines.Results.KerrDeSitterUniqueness.NariaiPhysicalWeights
import Mathlib.Tactic

/-! # Signed canonical Nariai dragging agrees under the positive time scale -/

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
namespace ConfluentQuarticData
variable (H:ConfluentQuarticData S P Q)
namespace NormalizedModel
variable (M:NormalizedModel S P Q H)

def dragCoefficient:ℝ:=2*M.model.s_p/
  (M.radialFactor S P Q H*(1+M.model.s_p^2)^2*Real.sqrt (M.factorB S P Q H))

theorem sqrt_factorB:
    Real.sqrt (M.factorB S P Q H)=M.α/(Real.sqrt H.C*S.μ):=by
  unfold factorB
  rw [←M.factorNorm,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq M.αpos.le,
    Real.sqrt_mul H.Cpos.le,Real.sqrt_sq S.μ_pos.le]

theorem timeScale_horizon:
    M.timeScale S P Q H=Real.sqrt H.C/M.α*H.lapseAmp*M.xi S P Q H*M.horizonFactor S P Q H:=by
  unfold timeScale
  rw [M.horizonFactor_eq S P Q H]
  field_simp [M.αpos.ne']

theorem oriented_spin (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0):
    orientation S P Q*M.model.s_p=Q.polarCoordinate S P 0/Q.radialCoordinate S P 0:=by
  rw [M.spin,abs_div,abs_of_pos H.radiusPos,←M.orientation_mul_pole S P Q H hD ht hp hJ]
  calc
    _=(orientation S P Q)^2*(Q.polarCoordinate S P 0/Q.radialCoordinate S P 0):=by ring
    _=_:=by rw [orientation_sq,one_mul]

theorem dragging_amplitude_normalized (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0):
    M.timeScale S P Q H*M.dragCoefficient S P Q H*orientation S P Q=
      H.draggingAmplitude S P Q:=by
  let A:=H.lapseAmp
  let r:=Q.radialCoordinate S P 0
  let a:=Q.polarCoordinate S P 0
  let F:=M.horizonFactor S P Q H
  let ξ:=M.xi S P Q H
  let t:=M.model.s_p^2
  let η:=orientation S P Q
  let q:=Real.sqrt H.C
  have qpos:0<q:=Real.sqrt_pos_of_pos H.Cpos
  have q2:q^2=H.C:=Real.sq_sqrt H.Cpos.le
  have α0:=M.αpos.ne'
  have r0:r≠0:=H.radiusPos.ne'
  have t0:1+t≠0:=ne_of_gt (by positivity)
  have f0:F≠0:=(M.horizonFactor_pos S P Q H).ne'
  have rf:F=M.α^2*r^2*(1+t):=rfl
  have hs:η*M.model.s_p=a/r:=M.oriented_spin S P Q H hD ht hp hJ
  have ax:Q.cP.re*F=a*ξ:=M.polar_axis_normalized S P Q H hT
  rw [M.timeScale_horizon S P Q H]
  unfold dragCoefficient
  rw [M.sqrt_factorB S P Q H]
  change (q/M.α*A*ξ*F)*(2*M.model.s_p/
    (M.radialFactor S P Q H*(1+t)^2*(M.α/(q*S.μ))))*η=_
  calc
    _=(q/M.α*A*ξ*F)*(2*(η*M.model.s_p)/(F*(1+t)*(M.α/(q*S.μ)))):=by
      unfold F horizonFactor
      ring
    _=2*H.C*S.μ*A*ξ*a/(M.α^2*r*(1+t)):=by
      rw [hs]
      field_simp [α0,r0,t0,f0,qpos.ne',S.μ_pos.ne']
      rw [q2]
      ring
    _=H.draggingAmplitude S P Q:=by
      unfold draggingAmplitude
      change _=2*S.μ*r*Q.cP.re*H.C*A
      field_simp [α0,r0,t0]
      rw [rf] at ax
      linear_combination -H.C*S.μ*A*ax

end NormalizedModel
end ConfluentQuarticData
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
