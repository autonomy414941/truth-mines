module

public import TruthMines.Results.KerrDeSitterUniqueness.CarterActualCyclicMetric
public import TruthMines.Results.KerrDeSitterUniqueness.CarterMetricAlgebra
import Mathlib.Tactic

/-! # Recover the genuine regular Boyer–Lindquist metric block -/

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

def latFactor (p:OrbitPlane):ℝ:=1-(H.latitude S P Q p.2)^2
def radialFactor (p:OrbitPlane):ℝ:=(H.radius S P Q p.1)^2+H.model.a^2
def metricA (p:OrbitPlane):ℝ:=(H.radialFactor S P Q p)^2*H.deltaU S P Q p-
    H.model.a^2*H.latFactor S P Q p*H.deltaR S P Q p

theorem latFactor_pos (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(p:OrbitPlane)(h:p∈Exterior):
    0<H.latFactor S P Q p:=by
  have u: H.latitude S P Q p.2∈Ioo (-1) 1:=
    (H.latitude_bijOn S P Q hD ht hp hJ).mapsTo h.2
  unfold latFactor
  nlinarith [mul_pos (show 0<1-H.latitude S P Q p.2 by linarith [u.2])
    (show 0<1+H.latitude S P Q p.2 by linarith [u.1])]

theorem metricA_positive (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0)(p:OrbitPlane)(h:p∈Exterior):
    0<H.metricA S P Q p:=by
  have v:=(H.normalized_actual_cyclic S P Q hD ht hp hJ hT p h).2.2
  change S.V p^2=(-H.deltaR S P Q p*(H.model.a*H.latFactor S P Q p)^2+
    H.polDelta S P Q p*(H.radialFactor S P Q p/H.model.a)^2)/
    ((H.xi S P Q)^2*H.rho2 S P Q p) at v
  have e:S.V p^2=H.latFactor S P Q p*H.metricA S P Q p/
      ((H.xi S P Q)^2*H.rho2 S P Q p):=by
    rw [v]
    unfold metricA polDelta latFactor
    field_simp [H.spin_ne] <;> ring
  have q:0<H.latFactor S P Q p*H.metricA S P Q p/
      ((H.xi S P Q)^2*H.rho2 S P Q p):=e ▸ sq_pos_of_pos (V_pos S h)
  have d:0<(H.xi S P Q)^2*H.rho2 S P Q p:=
    mul_pos (sq_pos_of_pos (H.xi_pos S P Q)) (H.rho2_pos S P Q p ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩)
  exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right d).mp q) (H.latFactor_pos S P Q hD ht hp hJ p h).le

theorem target_cyclic_square (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0)
    (q:Vec4)(h:q∈exteriorRectDomain4):
    let p:OrbitPlane:=(q 2,q 3)
    let g:=kerrDeSitterMetric4 H.model (H.toBL S P Q q)
    let a:=H.model.a
    let b:=H.latFactor S P Q p
    let X:=H.radialFactor S P Q p
    let R:=H.deltaR S P Q p
    let W:=H.polDelta S P Q p
    let d:=(H.xi S P Q)^2*H.rho2 S P Q p
    g 0 0=(-R+W)/d ∧
    g 0 1=(R*a*b-W*X/a)/d ∧
    g 1 1=(-R*(a*b)^2+W*(X/a)^2)/d:=by
  let p:OrbitPlane:=(q 2,q 3)
  have hp':p∈Exterior:=h
  let a:=H.model.a
  let b:=H.latFactor S P Q p
  let X:=H.radialFactor S P Q p
  let R:=H.deltaR S P Q p
  let D:=H.deltaU S P Q p
  let W:=H.polDelta S P Q p
  let σ:=H.rho2 S P Q p
  let ξ:=H.xi S P Q
  let A:=H.metricA S P Q p
  let d:=ξ^2*σ
  let r:=H.radius S P Q p.1
  let u:=H.latitude S P Q p.2
  let N:=a*((H.model.Λ/3)*X*σ+2*H.model.M*r)
  have σ0:σ≠0:=(H.rho2_pos S P Q p ⟨Ioo_subset_Icc_self hp'.1,Ioo_subset_Icc_self hp'.2⟩).ne'
  have ξ0:ξ≠0:=(H.xi_pos S P Q).ne'
  have A0:A≠0:=(H.metricA_positive S P Q hD ht hp hJ hT p hp').ne'
  have hs:σ=X-a^2*b:=by unfold σ X b rho2 radialFactor latFactor a;ring
  have hA:A=X^2*D-a^2*b*R:=rfl
  have hn:N=a*(X*D-R):=by
    unfold N X σ D R r radialFactor rho2 deltaU deltaR kdsDeltaRScalar a
    ring
  obtain ⟨m0,m1,m2⟩:=carter_square_completion hs hA hn σ0 A0 ξ0
  dsimp only
  refine ⟨?_,?_,?_⟩
  · change -(R*D*σ/(ξ^2*A))+(b*A/(ξ^2*σ))*(N/A)^2=(-R+W)/d
    rw [m0]
    rfl
  · change -((b*A/(ξ^2*σ))*(N/A))=(R*a*b-W*X/a)/d
    rw [←neg_mul,m1]
    unfold W polDelta d
    change _=(R*a*b-(a^2*b*D)*X/a)/(ξ^2*σ)
    field_simp [H.spin_ne] <;> ring
  · change b*A/(ξ^2*σ)=(-R*(a*b)^2+W*(X/a)^2)/d
    rw [m2]
    unfold W polDelta d
    change _=(-R*(a*b)^2+(a^2*b*D)*(X/a)^2)/(ξ^2*σ)
    have a0:a≠0:=H.spin_ne
    field_simp [a0,ξ0,σ0] <;> ring

end RotatingCarterModel
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
