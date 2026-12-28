module

public import TruthMines.Results.KerrDeSitterUniqueness.CarterTargetMetric
import Mathlib.Tactic

/-! # The actual radial and polar metric pullbacks -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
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

theorem orbit_metric_pullback (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0)
    (p:OrbitPlane)(h:p∈Exterior):
    (H.α*S.μ*Q.Rx S P p.1)^2*(H.rho2 S P Q p/H.deltaR S P Q p)=
      Real.exp (2*S.a p)*S.μ^2 ∧
    (H.α*Q.Py S P p.2/H.model.a)^2*(H.rho2 S P Q p/(H.latFactor S P Q p*H.deltaU S P Q p))=
      Real.exp (2*S.a p):=by
  have hc:p∈closedOrbitRect2:=⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  have R0:Q.Rx S P p.1≠0:=Q.Rx_ne S P hT h.1
  have W0:Q.Py S P p.2≠0:=Q.Py_ne S P hD hJ ht hp h.2
  have α0:=H.αpos.ne'
  have C0:=H.Cpos.ne'
  have pe:H.latFactor S P Q p*H.deltaU S P Q p=H.polDelta S P Q p/H.model.a^2:=by
    unfold polDelta latFactor
    field_simp [H.spin_ne]
  rw [H.conformal p hc,H.rho2_separated S P Q, H.radial_weight S P Q p hc,pe,H.polar_weight S P Q p hc]
  constructor <;> field_simp [H.spin_ne,R0,W0,α0,C0] <;> ring

theorem target_metric_matrix (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0)
    (q:Vec4)(h:q∈exteriorRectDomain4):
    let p:OrbitPlane:=(q 2,q 3)
    let a:=H.model.a
    let b:=H.latFactor S P Q p
    let X:=H.radialFactor S P Q p
    let R:=H.deltaR S P Q p
    let W:=H.polDelta S P Q p
    let σ:=H.rho2 S P Q p
    let d:=(H.xi S P Q)^2*σ
    let m00:=(-R+W)/d
    let m01:=(R*a*b-W*X/a)/d
    let m11:=(-R*(a*b)^2+W*(X/a)^2)/d
    kerrDeSitterMetric4 H.model (H.toBL S P Q q)=Matrix.of
      ![![m00,m01,0,0],![m01,m11,0,0],![0,0,σ/R,0],![0,0,0,σ/(b*H.deltaU S P Q p)]]:=by
  obtain ⟨m0,m1,m2⟩:=H.target_cyclic_square S P Q hD ht hp hJ hT q h
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;> first | exact m0 | exact m1 | exact m2 | rfl

end RotatingCarterModel
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
