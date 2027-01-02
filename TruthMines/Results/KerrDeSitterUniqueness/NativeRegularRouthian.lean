/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RegularCornerAugmentation
public import TruthMines.Results.KerrDeSitterUniqueness.ScalarEinsteinEquations
import Mathlib.Tactic

/-! # The frozen spacetime as an actual regular elliptic field

No metric or twist is reconstructed from an auxiliary solution here.
The genuine normalized lapse and axial radius yield the logarithmic
variables, and the fourth-order regular profile is the one of the
actual global twist. The Routhian residuals are therefore the exact
native vacuum equations. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness

def nativeRegularFields (S:Space)(T:GlobalTwist S):RegularTrialFields where
  r:=regularRhoLog S
  a:=regularLogV S
  b:=S.a
  W:=Classical.choose T.exists_regularProfile
  r_smooth:=regularRhoLog_smooth S
  a_smooth:=regularLogV_smooth S
  b_smooth:=S.a_smooth
  W_smooth:=(Classical.choose_spec T.exists_regularProfile).1
  r_reflected:=regularRhoLog_reflected S
  a_reflected:=regularLogV_reflected S
  b_reflected:=S.a_reflected
  W_reflected:=(Classical.choose_spec T.exists_regularProfile).2.1

theorem nativeRegularFields_axial (S:Space)(T:GlobalTwist S):
    (nativeRegularFields S T).axial=S.V:=(nativeV_sineExp S).symm

theorem nativeRegularFields_lapse (S:Space)(T:GlobalTwist S):
    (nativeRegularFields S T).lapse=S.U:=by
  rw [nativeU_sineExp]
  unfold RegularTrialFields.lapse
  have E:(fun q=>(nativeRegularFields S T).r q-(nativeRegularFields S T).a q)=regularLogU S:=by
    funext p
    change regularLogU S p+regularLogV S p-regularLogV S p=regularLogU S p
    ring
  rw [E]

theorem nativeRegularFields_twist (S:Space)(T:GlobalTwist S):
    (nativeRegularFields S T).twist T.J=T.Y:=
  (funext (Classical.choose_spec T.exists_regularProfile).2.2).symm

theorem nativeRegularFields_rho (S:Space)(T:GlobalTwist S):
    (nativeRegularFields S T).rho=fun p=>S.U p*S.V p:=by
  rw [(nativeRegularFields S T).rho_eq_product,nativeRegularFields_lapse,nativeRegularFields_axial]

theorem nativeRegularFields_conformalLogField (S:Space)(T:GlobalTwist S):
    (nativeRegularFields S T).conformalLogField=fun p=>S.a p+Real.log (S.V p):=by
  funext p
  unfold RegularTrialFields.conformalLogField RegularTrialFields.logAxial
  rw [nativeRegularFields_axial]
  change Real.log (S.V p)+S.a p=_
  ring

theorem nativeRegularFields_routhianTargetLog (S:Space)(T:GlobalTwist S):
    (nativeRegularFields S T).routhianTargetLog=fun p=>2*Real.log (S.V p):=by
  unfold RegularTrialFields.routhianTargetLog RegularTrialFields.logAxial
  rw [nativeRegularFields_axial]

/-- Actual vacuum fields solve the four genuine Routhian scalar
equations; no residual hypothesis is added to the frozen spacetime. -/
theorem nativeRegularFields_scalar_eqs (S:Space)(T:GlobalTwist S)
    {p:OrbitPlane}(hp:p∈Exterior):
    let F:=nativeRegularFields S T
    routhianELk S.μ S.Λ F.rho F.conformalLogField F.routhianTargetLog p=0 ∧
    routhianELY S.μ F.rho F.routhianTargetLog (F.twist T.J) p=0 ∧
    routhianELu S.μ S.Λ F.rho F.conformalLogField F.routhianTargetLog (F.twist T.J) p=0 ∧
    routhianConstraintC S.μ S.Λ F.conformalLogField F.routhianTargetLog (F.twist T.J) p=0:=by
  dsimp only
  rw [nativeRegularFields_rho,nativeRegularFields_conformalLogField,
    nativeRegularFields_routhianTargetLog,nativeRegularFields_twist]
  have hO:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have E:=routhian_euler_lagrange_and_virasoro_equivalence (Λ:=S.Λ)
    S.μ_pos.ne' hO hp ((U_smooth S).of_le (by simp)).contDiffOn
    ((V_smooth S).of_le (by simp)).contDiffOn
    (S.a_smooth.of_le (by simp)).contDiffOn (T.smooth.of_le (by simp)).contDiffOn
    (fun q hq=>U_pos S hq) (fun q hq=>V_pos S hq)
  dsimp only at E
  rw [E.2.1,E.2.2.2.1,E.2.2.1,E.1,scalar_V S T hp,scalar_U S T hp,
    scalar_Y S T hp,scalar_A S T hp]
  simp

end TruthMines.Results.KerrDeSitterUniqueness
