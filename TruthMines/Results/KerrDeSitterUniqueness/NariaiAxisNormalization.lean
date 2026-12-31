module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentNariaiParameters
import Mathlib.Tactic

/-! # The genuine polar-axis normalization in the rotating Nariai branch -/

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

def xi:ℝ:=(3+2*M.model.s_p^2-(M.model.s_p^2)^2)/(3+M.model.s_p^2)
def radialFactor:ℝ:=M.α^2*(Q.radialCoordinate S P 0)^2
def factorB:ℝ:=(3-6*M.model.s_p^2-(M.model.s_p^2)^2)/(3+M.model.s_p^2)
def latitude (_M:NormalizedModel S P Q H)(y:ℝ):ℝ:=Q.polarCoordinate S P y/Q.polarCoordinate S P 0
def delta(y:ℝ):ℝ:=(3+M.model.s_p^2+M.model.s_p^2*(1-M.model.s_p^2)*(M.latitude S P Q H y)^2)/(3+M.model.s_p^2)

theorem spin_square_relation:
    (Q.polarCoordinate S P 0)^2=M.model.s_p^2*(Q.radialCoordinate S P 0)^2:=by
  rw [M.spin,sq_abs]
  field_simp [H.radiusPos.ne']

theorem xi_normalized:
    M.xi S P Q H=1+(S.Λ/3)*(M.α*Q.polarCoordinate S P 0)^2:=by
  let t:=M.model.s_p^2
  let r:=Q.radialCoordinate S P 0
  let a:=Q.polarCoordinate S P 0
  have e:a^2=t*r^2:=M.spin_square_relation S P Q H
  have d0:3+t≠0:=ne_of_gt (by positivity)
  have nr:=M.radialNorm
  rw [M.cosmological] at nr
  change M.α^2*r^2=3*(1-t)/(S.Λ*(3+t)) at nr
  have z:= (eq_div_iff (mul_ne_zero S.Λ_pos.ne' d0)).mp nr
  unfold xi
  change (3+2*t-t^2)/(3+t)=1+(S.Λ/3)*(M.α*a)^2
  apply (div_eq_iff d0).2
  rw [mul_pow,e]
  linear_combination -(t/3)*z

theorem xi_pos:0<M.xi S P Q H:=by
  rw [M.xi_normalized S P Q H]
  have h:=S.Λ_pos
  positivity

theorem factorB_pos:0<M.factorB S P Q H:=by
  change 0<(3-6*M.model.s_p^2-(M.model.s_p^2)^2)/(3+M.model.s_p^2)
  rw [←M.factorNorm]
  exact div_pos (sq_pos_of_pos M.αpos) (mul_pos H.Cpos (sq_pos_of_pos S.μ_pos))

theorem delta_normalized (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(y:ℝ):
    M.delta S P Q H y=1+(S.Λ/3)*(M.α*Q.polarCoordinate S P y)^2:=by
  let t:=M.model.s_p^2
  let r:=Q.radialCoordinate S P 0
  let a:=Q.polarCoordinate S P 0
  let u:=M.latitude S P Q H y
  have a0:a≠0:=by
    intro z
    have e:0<P.J*a:=(Q.polar_endpoint_orientation S P hD ht hp hJ).2
    rw [z,mul_zero] at e
    exact (lt_irrefl _) e
  have e:a^2=t*r^2:=M.spin_square_relation S P Q H
  have d0:3+t≠0:=ne_of_gt (by positivity)
  have nr:=M.radialNorm
  rw [M.cosmological] at nr
  change M.α^2*r^2=3*(1-t)/(S.Λ*(3+t)) at nr
  have z:=(eq_div_iff (mul_ne_zero S.Λ_pos.ne' d0)).mp nr
  have uy:Q.polarCoordinate S P y=u*a:=by
    change _=(Q.polarCoordinate S P y/a)*a
    exact (div_mul_cancel₀ _ a0).symm
  unfold delta
  change (3+t+t*(1-t)*u^2)/(3+t)=1+(S.Λ/3)*(M.α*Q.polarCoordinate S P y)^2
  apply (div_eq_iff d0).2
  rw [uy,show (M.α*(u*a))^2=M.α^2*u^2*a^2 by ring,e]
  linear_combination -(t*u^2/3)*z

theorem axis_scale (hT:Q.cT.re=0):
    Q.cP.re*M.α^2*((Q.radialCoordinate S P 0)^2+(Q.polarCoordinate S P 0)^2)=
      Q.polarCoordinate S P 0*M.xi S P Q H:=by
  let r:=Q.radialCoordinate S P 0
  let a:=Q.polarCoordinate S P 0
  let K:=S.Λ*H.C/3
  have z0:(0:ℝ)∈Icc 0 Real.pi:=⟨le_rfl,Real.pi_pos.le⟩
  have e:=H.polar_acc 0 z0
  have d:=Q.polar_axis_slope S P
  unfold polarSlopeCoefficient at d
  rw [H.conformal (0,0) ⟨z0,z0⟩,hT,mul_zero,add_zero] at d
  unfold sigma at d
  have eq:Q.cP.re*H.C*(r^2+a^2)=a*(-H.ε+2*K*a^2):=by
    change Q.Pyy S P 0= -2*K*a^3+H.ε*a at e
    change Q.Pyy S P 0= -Q.cP.re*(H.C*(r^2+a^2)) at d
    linear_combination d-e
  have sc:M.α^2*(-H.ε+K*a^2)=H.C:=M.scale
  rw [M.xi_normalized S P Q H]
  change Q.cP.re*M.α^2*(r^2+a^2)=a*(1+(S.Λ/3)*(M.α*a)^2)
  apply mul_left_cancel₀ H.Cpos.ne'
  unfold K at eq sc
  linear_combination M.α^2*eq+a*sc

end NormalizedModel
end ConfluentQuarticData
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
