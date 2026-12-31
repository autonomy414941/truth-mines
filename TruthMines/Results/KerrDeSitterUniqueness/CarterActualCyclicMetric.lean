module

public import TruthMines.Results.KerrDeSitterUniqueness.CarterMetricWeights
import Mathlib.Tactic

/-! # Exact normalized cyclic block of the input spacetime -/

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

theorem normalized_actual_cyclic (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0)
    (p:OrbitPlane)(h:p∈Exterior):
    let a:=H.model.a
    let b:=1-(H.latitude S P Q p.2)^2
    let X:=(H.radius S P Q p.1)^2+a^2
    let s:=H.timeScale S P Q
    let β:=frameShift S P Q
    let R:=H.deltaR S P Q p
    let W:=H.polDelta S P Q p
    let d:=(H.xi S P Q)^2*H.rho2 S P Q p
    let A:=s+a*b*β
    let B:=s+X/a*β
    (-S.U p^2+S.V p^2*S.drag p^2=(-R*A^2+W*B^2)/d ∧
    -S.V p^2*S.drag p=(R*A*a*b-W*B*X/a)/d ∧
    S.V p^2=(-R*(a*b)^2+W*(X/a)^2)/d):=by
  let a:=H.model.a
  let b:=1-(H.latitude S P Q p.2)^2
  let X:=(H.radius S P Q p.1)^2+a^2
  let s:=H.timeScale S P Q
  let β:=frameShift S P Q
  let R:=H.deltaR S P Q p
  let W:=H.polDelta S P Q p
  let d:=(H.xi S P Q)^2*H.rho2 S P Q p
  let A:=s+a*b*β
  let B:=s+X/a*β
  let C:=H.coframeScale S P Q
  obtain ⟨er,ep,et,eu⟩:=H.normalized_principal_coframe S P Q hD ht hp hJ hT p h
  change Q.radialAxial S P p=C*(-a*b) at er
  change Q.polarAxial S P p=C*(-X/a) at ep
  change Q.radialTime S P p=C*A at et
  change Q.polarTime S P p=C*B at eu
  obtain ⟨m0,m1,m2⟩:=Q.actual_cyclic_metric S P p (Q.Rx_ne S P hT h.1)
    (Q.Py_ne S P hD hJ ht hp h.2)
  rw [et,eu] at m0
  rw [er,ep,et,eu] at m1
  rw [er,ep] at m2
  obtain ⟨wr,wp⟩:=H.normalized_metric_weights S P Q p ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  change (Q.Rx S P p.1)^2*C^2/Real.exp (2*S.a p)=R/d at wr
  change (Q.Py S P p.2)^2*C^2/Real.exp (2*S.a p)=W/d at wp
  change -S.U p^2+S.V p^2*S.drag p^2=(-R*A^2+W*B^2)/d ∧
    -S.V p^2*S.drag p=(R*A*a*b-W*B*X/a)/d ∧
    S.V p^2=(-R*(a*b)^2+W*(X/a)^2)/d
  refine ⟨?_,?_,?_⟩
  · rw [←m0,show (-R*A^2+W*B^2)/d= -(R/d)*A^2+(W/d)*B^2 by ring,←wr,←wp]
    ring
  · rw [←m1,show (R*A*a*b-W*B*X/a)/d=(R/d)*A*a*b-(W/d)*B*X/a by ring,←wr,←wp]
    ring
  · rw [←m2,show (-R*(a*b)^2+W*(X/a)^2)/d= -(R/d)*(a*b)^2+(W/d)*(X/a)^2 by ring,←wr,←wp]
    ring

end RotatingCarterModel
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
