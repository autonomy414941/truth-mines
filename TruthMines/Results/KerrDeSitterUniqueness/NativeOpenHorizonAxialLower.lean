/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonAxialL2
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonNormalizedAxial3
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMoserLogisticLowerBound3
import Mathlib.Tactic

/-! The genuine horizon three-dimensional equation, density Harnack,
and ordinary logarithmic square mass are now all available on a
common ball. The classical local Moser lower bound therefore
applies up to the actual radial origin. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.MoserLocal

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem nativeOpenHorizon_logAxial_lower_local {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(right:ℕ→Bool)(c:ℕ→ℝ)
    (hΛS:∀n,(S n).Λ=Λ)(hJT:∀n,(T n).J=J)
    (hLeft:∀n,(S n).horizonAreaLeft≤A)(hRight:∀n,(S n).horizonAreaRight≤A)
    (hc:∀n,c n∈Icc δ (Real.pi-δ)):
    ∃ r>0,∃ C≥0,∀ᶠ n in atTop,∀z∈closedBall (nativeOpenHorizonCenter3 (c n)) r,
      -C≤horizonLogAxial3 (S n) (right n) z:=by
  obtain ⟨R,hR,M,hM,H⟩:=nativeOpenHorizon_axial3_L2_uniform hΛ hJ hδ hδ'
  obtain ⟨D,hD,HD⟩:=nativeOpenHorizon_density3_harnack_local
    hΛ hJ hδ hδ' S T right c hΛS hJT hLeft hRight hc
  let r:=min (R/2) (D/2)
  have hr:0<r:=lt_min (by positivity) (by positivity)
  have hrR:2*r≤R:=by have h:=min_le_left (R/2) (D/2);dsimp [r];linarith
  have hrD:2*r≤D:=by have h:=min_le_right (R/2) (D/2);dsimp [r];linarith
  obtain ⟨C,hC,HC⟩:=weighted_superharmonic_local_lower_bound hr
    (κ:=512) (by norm_num) hM
  refine ⟨r,hr,C,hC,?_⟩
  filter_upwards [HD] with n hn
  let c₃:=nativeOpenHorizonCenter3 (c n)
  let a:=horizonNormalizedDensity3 (S n) (right n) (c n)
  let p:=horizonLogAxial3 (S n) (right n)
  obtain ⟨hi,hB⟩:=H (S n) (T n) (right n) (c n) (hΛS n) (hJT n) (hc n)
  have hsub:ball c₃ (2*r)⊆ball c₃ R:=ball_subset_ball hrR
  have hU:ball c₃ (2*r)⊆horizonCylinder3 (S n):=
    (ball_subset_ball (by linarith:2*r≤4*D)).trans hn.1
  have hcenter:c₃∈horizonCylinder3 (S n):=hU (mem_ball_self (by positivity))
  have hpi:IntegrableOn (fun z=>p z^2) (ball c₃ (2*r)):=hi.mono_set hsub
  have hpB:(∫z in ball c₃ (2*r),p z^2)≤M:=
    (setIntegral_mono_set hi (Eventually.of_forall fun z=>sq_nonneg (p z)) hsub.eventuallySubset).trans hB
  have hp(z:E₃)(hz:z∈ball c₃ (2*r)):
      1/(512:ℝ)≤a z ∧ a z≤512 ∧ conductivityDiv a p z≤0:=by
    have Hρ:=hn.2 z (ball_subset_closedBall ((ball_subset_ball hrD) hz))
    exact ⟨Hρ.1,Hρ.2,horizonNormalizedAxial3_superharmonic
      (S n) (T n) (right n) hcenter (hU hz)⟩
  exact HC c₃ a p (horizonNormalizedDensity3_smooth (S n) (right n) (c n)).contDiffOn
    ((horizonLogAxial3_smoothOn (S n) (right n)).mono hU) hpi hpB hp

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
