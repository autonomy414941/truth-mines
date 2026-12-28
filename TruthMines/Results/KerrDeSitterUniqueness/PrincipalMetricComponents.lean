module

public import TruthMines.Results.KerrDeSitterUniqueness.PrincipalFrameSeparation
import Mathlib.Tactic

/-! # Exact cyclic metric in its two actual principal covectors -/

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

theorem actual_cyclic_metric (p:OrbitPlane)
    (hr:Q.Rx S P p.1≠0)(hs:Q.Py S P p.2≠0):
    let R:=Q.Rx S P p.1
    let W:=Q.Py S P p.2
    let A:=Q.radialTime S P p
    let B:=Q.radialAxial S P p
    let D:=Q.polarTime S P p
    let E:=Q.polarAxial S P p
    (W^2*D^2-R^2*A^2)/Real.exp (2*S.a p)= -S.U p^2+S.V p^2*S.drag p^2 ∧
    (W^2*D*E-R^2*A*B)/Real.exp (2*S.a p)= -S.V p^2*S.drag p ∧
    (W^2*E^2-R^2*B^2)/Real.exp (2*S.a p)=S.V p^2:=by
  have hpow:Real.exp (2*S.a p)=(Real.exp (S.a p))^2:=by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  dsimp only
  rw [hpow]
  unfold radialTime radialAxial polarTime polarAxial
  have e0:Real.exp (S.a p)≠0:=(Real.exp_pos _).ne'
  have e:=boost_hyperbolic_norm S P p
  refine ⟨?_,?_,?_⟩
  · field_simp [hr,hs,e0]
    linear_combination
      ((S.V p)^2*(S.drag p)^2-(S.U p)^2)*e
  · field_simp [hr,hs,e0]
    linear_combination
      (-(S.V p)^2*S.drag p)*e
  · field_simp [hr,hs,e0]
    linear_combination
      (S.V p)^2*e

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
