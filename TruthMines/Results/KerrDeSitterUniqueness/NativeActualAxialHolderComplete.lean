/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxialSignedHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeGlobalTwistSineCap

/-! The actual global kinetic cap discharges the sole conditional
source value in the signed Theorem E estimates. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem fixedSpin_actual_twist_cap {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃K≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀p∈closedOrbitRect2,twistEnergy S T p≤K:=by
  obtain ⟨K,hK,H⟩:=fixedSpin_global_twistEnergy_sine_bound (A:=A) hΛ hJ hδ hδπ
  refine ⟨K,hK,?_⟩
  intro S T hS hT hAl hAr p hp
  have H0:twistEnergy S T p≤K*(Real.sin p.2)^2:=(H S T hS hT hAl hAr p hp).2
  have hsin:(Real.sin p.2)^2≤1:=by
    nlinarith [Real.sin_sq_add_cos_sq p.2,sq_nonneg (Real.cos p.2)]
  exact H0.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsin hK)

theorem fixedSpin_corner_physical_signed_log_holder {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃R>0,∃HQ HV:ℝ≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀right north:Bool,
      let q:=fun z:E₂=>cornerPhysicalDensityProfile S right north (z 0,z 1)
      let v:=fun z:E₂=>cornerPhysicalVLog S right north (z 0,z 1)
      let ell:=fun z=>Real.log (q z)-v z
      HolderOnWith HQ (3/5:ℝ≥0) (fun z=>Real.log (q z)) (closedBall 0 R)∧
      HolderOnWith HV (3/5:ℝ≥0) v (closedBall 0 R)∧
      HolderOnWith (HQ+HV) (3/5:ℝ≥0) ell (closedBall 0 R):=by
  obtain ⟨K,hK,H⟩:=fixedSpin_actual_twist_cap (A:=A) hΛ hJ hδ hδπ
  exact fixedSpin_corner_physical_signed_log_holder_of_twist_cap hΛ hJ hδ hδπ hK H

theorem fixedSpin_axis_physical_signed_log_holder {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃margin>0,margin≤Rcap∧∃R>0,∃HQ HV:ℝ≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀(north:Bool)(c:ℝ),
      4*margin≤c→c+4*margin≤S.μ*Real.pi→
      let q:=fun z:E₂=>axisPhysicalDensityProfile S north c (z 0,z 1)
      let v:=fun z:E₂=>axisPhysicalVLog S north c (z 0,z 1)
      let ell:=fun z=>Real.log (q z)-v z
      HolderOnWith HQ (3/5:ℝ≥0) (fun z=>Real.log (q z)) (closedBall 0 R)∧
      HolderOnWith HV (3/5:ℝ≥0) v (closedBall 0 R)∧
      HolderOnWith (HQ+HV) (3/5:ℝ≥0) ell (closedBall 0 R):=by
  obtain ⟨K,hK,H⟩:=fixedSpin_actual_twist_cap (A:=A) hΛ hJ hδ hδπ
  exact fixedSpin_axis_physical_signed_log_holder_of_twist_cap hΛ hJ hδ hδπ hK hcap H

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
