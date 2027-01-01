/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAreaOpticalTensor
import Mathlib.Tactic

/-! # The corrected Bakry--Emery tensor of the actual area metric

The warped Ricci identity involves Hess(rho)/rho. Replacing this
with Hess(log rho) in the two-dimensional Bakry--Emery tensor
adds d(log rho) tensor d(log rho). This is the exact rank-one term
which accounts for the third entry in the weighted Bochner norm.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open Bochner

/-- The literal pullback components of the half-plane metric in
coordinates u=log(V²), Y. Its matrix entries use the actual first
derivatives of the native scalar fields. -/
def hyperbolicPullbackTensor (F:Fields)(p:OrbitPlane)(i j:OrbitSlot):ℝ:=
  orbitD i (Routhian.logAxial F.axial) p*orbitD j (Routhian.logAxial F.axial) p+
    Real.exp (-(2*Routhian.logAxial F.axial p))*orbitD i F.twist p*orbitD j F.twist p

theorem hyperbolicPullbackTensor_components (F:Fields){p:OrbitPlane}
    (dV:DifferentiableAt ℝ F.axial p)(v:0<F.axial p)(i j:OrbitSlot):
    hyperbolicPullbackTensor F p i j=
      4*orbitD i (logRadius F) p*orbitD j (logRadius F) p+
        rotationComponent F p i*rotationComponent F p j := by
  have dw:DifferentiableAt ℝ (logRadius F) p:=dV.log v.ne'
  have der:HasDerivAt (fun z:ℝ=>2*z) 2 (logRadius F p):=by
    simpa using (hasDerivAt_id (logRadius F p)).const_mul (2:ℝ)
  have dA (a:OrbitSlot):orbitD a (Routhian.logAxial F.axial) p=2*orbitD a (logRadius F) p:=
    dir_chain (v:=planarBasis a) dw der
  have eg:Real.exp (-(2*Routhian.logAxial F.axial p))=expWeight (-4) (logRadius F) p:=by
    unfold expWeight Routhian.logAxial logRadius
    congr 1
    ring
  unfold hyperbolicPullbackTensor rotationComponent
  rw [dA,dA,eg,square_weight F v]
  field_simp [v.ne']
  ring

/-- The genuine weighted area-base Ricci tensor, including the
density's rank-one derivative tensor, at every interior point of
the frozen spacetime. No Ricci sign or weighted-geometry hypothesis
is added to the native vacuum data. -/
theorem nativeAreaWeightedRicci (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior)
    (i j:OrbitSlot):
    let F:=nativeAreaFields S T
    horizontalRic (conformalBase S.μ F.k) p i j-
      orbitHess (conformalBase S.μ F.k) (logDensity F) i j p =
      (1/2)*hyperbolicPullbackTensor F p i j+
      (2*S.Λ/(F.axial p)^2)*conformalBase S.μ F.k p j i+
      orbitD i (logDensity F) p*orbitD j (logDensity F) p := by
  let F:=nativeAreaFields S T
  have hU:ContDiffAt ℝ 2 F.lapse p:=(U_smooth S).contDiffAt.of_le (by simp)
  have hV:ContDiffAt ℝ 2 F.axial p:=(V_smooth S).contDiffAt.of_le (by simp)
  have hρ:ContDiffAt ℝ 2 (orbitRadius F) p:=hU.mul hV
  have hn:orbitRadius F p≠0:=mul_ne_zero (U_pos S hp).ne' (V_pos S hp).ne'
  have hR:=nativeAreaHorizontalRicci S T hp i j
  change horizontalRic (conformalBase S.μ F.k) p i j-
    orbitHess (conformalBase S.μ F.k) (logDensity F) i j p=_
  rw [show logDensity F=(fun y=>Real.log (orbitRadius F y)) from rfl,
    orbitHess_log_eq hρ hn i j,
    hyperbolicPullbackTensor_components F (hV.differentiableAt (by norm_num)) (V_pos S hp) i j]
  change horizontalRic (conformalBase S.μ F.k) p i j-
      orbitHess (conformalBase S.μ F.k) (orbitRadius F) i j p/orbitRadius F p=_ at hR
  linear_combination hR

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
end
