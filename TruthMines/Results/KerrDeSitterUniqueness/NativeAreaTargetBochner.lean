/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAreaWeightedRicci
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.EF2SymmetricTargetSquares

/-! # Actual native symmetric weighted target Bochner identity

The established target Hessian identities use the concrete warped
Ricci components of the circular fields. The frozen coordinate
Einstein spacetime supplies these exact components directly,
including the density's logarithmic drift. This realizes the
symmetric covariant Hessian formulation in the native chart.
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

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

theorem nativeAreaWarpedRicciComponents (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    AreaWarpedRicciComponents S.μ S.Λ (nativeAreaFields S T) p := by
  let F:=nativeAreaFields S T
  have hU:ContDiffAt ℝ 2 F.lapse p:=(U_smooth S).contDiffAt.of_le (by simp)
  have hV:ContDiffAt ℝ 2 F.axial p:=(V_smooth S).contDiffAt.of_le (by simp)
  have hr:ContDiffAt ℝ 2 (orbitRadius F) p:=hU.mul hV
  have hn:orbitRadius F p≠0:=mul_ne_zero (U_pos S hp).ne' (V_pos S hp).ne'
  intro i j
  change WarpedChart.ricci (conformalBase S.μ F.k) (orbitRadius F) p (.inl i) (.inl j)=_
  rw [WarpedChart.ricci_horizontal hr hn]
  exact nativeAreaHorizontalRicci S T hp i j

/-- The symmetric Bochner identity for the actual frozen vacuum
fields. In the paper normalization, E is twice the existing
target energy, so the left side is half the weighted laplacian
of the full target energy. -/
theorem native_target_energy_identity_symmetric (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    let F:=nativeAreaFields S T
    let w:=logRadius F
    let E:=2*energy S.μ F p
    lap S.μ F.k (logDensity F) (energy S.μ F) p=
      4*firstTargetSq S.μ F p+secondTargetSymSq S.μ F p+
      E^2/2+4*(gradSq S.μ F.k w p*spinSq S.μ F p-(spinPair S.μ F w p)^2)+
      2*(2*S.Λ/(F.axial p)^2)*E := by
  exact target_energy_identity_symmetric_of_components S.μ_pos
    (isOpen_Ioo.prod isOpen_Ioo) (nativeAreaFields_solves S T) hp
    (nativeAreaWarpedRicciComponents S T hp)
    ((V_smooth S).contDiffAt.of_le (by simp))
    (T.smooth.contDiffAt.of_le (by simp))

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
end
