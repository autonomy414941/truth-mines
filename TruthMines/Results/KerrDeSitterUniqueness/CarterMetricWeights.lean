module

public import TruthMines.Results.KerrDeSitterUniqueness.CarterCoframePullback
import Mathlib.Tactic

/-! # Exact positive weights of the genuine separated metric -/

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

def rho2 (p:OrbitPlane):ℝ:=(H.radius S P Q p.1)^2+H.model.a^2*(H.latitude S P Q p.2)^2
def deltaR (p:OrbitPlane):ℝ:=kdsDeltaRScalar H.model.Λ H.model.M H.model.a (H.radius S P Q p.1)
def deltaU (p:OrbitPlane):ℝ:=1+(H.model.Λ/3)*H.model.a^2*(H.latitude S P Q p.2)^2
def polDelta (p:OrbitPlane):ℝ:=H.model.a^2*(1-(H.latitude S P Q p.2)^2)*H.deltaU S P Q p
def coframeScale:ℝ:=Q.radialSign S P*H.α/H.xi S P Q

theorem rho2_separated (p:OrbitPlane):
    H.rho2 S P Q p=H.α^2*Q.sigma S P p:=by
  unfold rho2 radius latitude sigma
  field_simp [H.spin_ne]

include H in
theorem sigma_pos (p:OrbitPlane)(h:p∈closedOrbitRect2):0<Q.sigma S P p:=by
  have e:=Real.exp_pos (2*S.a p)
  rw [H.conformal p h] at e
  exact pos_of_mul_pos_right e H.Cpos.le

theorem rho2_pos (p:OrbitPlane)(h:p∈closedOrbitRect2):0<H.rho2 S P Q p:=by
  rw [H.rho2_separated S P Q]
  exact mul_pos (sq_pos_of_pos H.αpos) (H.sigma_pos S P Q p h)

theorem radial_weight (p:OrbitPlane)(h:p∈closedOrbitRect2):
    H.deltaR S P Q p=H.α^4/H.C*(Q.Rx S P p.1)^2:=(H.radial p.1 h.1).symm

theorem polar_weight (p:OrbitPlane)(h:p∈closedOrbitRect2):
    H.polDelta S P Q p=H.α^4/H.C*(Q.Py S P p.2)^2:=by
  rw [H.polar p.2 h.2]
  unfold polDelta deltaU latitude
  field_simp [H.spin_ne]

theorem normalized_metric_weights (p:OrbitPlane)(h:p∈closedOrbitRect2):
    (Q.Rx S P p.1)^2*(H.coframeScale S P Q)^2/Real.exp (2*S.a p)=
      H.deltaR S P Q p/((H.xi S P Q)^2*H.rho2 S P Q p) ∧
    (Q.Py S P p.2)^2*(H.coframeScale S P Q)^2/Real.exp (2*S.a p)=
      H.polDelta S P Q p/((H.xi S P Q)^2*H.rho2 S P Q p):=by
  have sig0:Q.sigma S P p≠0:=(H.sigma_pos S P Q p h).ne'
  have ξ0:(H.xi S P Q)≠0:=(H.xi_pos S P Q).ne'
  have α0:H.α≠0:=H.αpos.ne'
  have C0:H.C≠0:=H.Cpos.ne'
  have c:(H.coframeScale S P Q)^2=H.α^2/(H.xi S P Q)^2:=by
    unfold coframeScale
    rw [div_pow,mul_pow,Q.radialSign_sq S P,one_mul]
  rw [c,H.conformal p h,H.rho2_separated S P Q p,H.radial_weight S P Q p h,H.polar_weight S P Q p h]
  constructor <;> field_simp [sig0,ξ0,α0,C0]

end RotatingCarterModel
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
