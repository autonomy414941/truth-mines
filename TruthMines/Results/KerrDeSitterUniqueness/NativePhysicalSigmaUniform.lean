/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualCornerFfourth
public import TruthMines.Results.KerrDeSitterUniqueness.NativeConditionalAxialFourthWindowCover
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitWindowSigmaFromFourthMoment
import Mathlib.Tactic

/-! Actual Theorems F and G. Both corner sectors and the
ordinary-axis patch bounds supply the true reflected unit-window
fourth moment. The genuine half-plane Green estimate then
bounds the original conformal field on its whole closed rectangle. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem fixedSpin_unitWindow_axial_gradient_fourth {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃RF>0,∃NF≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀(north:Bool)(c:ℝ),c∈Icc 0 (S.μ*Real.pi)→
      let D:=flatUpperHalfDisk RF
      let f:=nativeUnitWindowAxialLog S north c
      IntegrableOn (fun z=>‖fderiv ℝ f z‖^4) D∧(∫z in D,‖fderiv ℝ f z‖^4)≤NF:=by
  obtain ⟨R,hR,K,hK,H⟩:=fixedSpin_corner_physical_regular_log_gradient_fourth_bound (A:=A) hΛ hJ hδ hδπ
  exact fixedSpin_unitWindow_axial_gradient_fourth_of_corner hΛ hJ hδ hδπ hR hK H

theorem fixedSpin_physical_sigma_uniform {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀p∈closedOrbitRect2,|S.a p|≤C:=by
  obtain ⟨R,hR,N,hN,HF⟩:=fixedSpin_unitWindow_axial_gradient_fourth (A:=A) hΛ hJ hδ hδπ
  apply fixedSpin_unitWindow_sigma_bound_of_fourth_axial_moment hΛ hJ hδ hδπ hR hN
  intro S T hS hT hAl hAr north c hc
  simpa only [show (4:ℝ)=(↑(4:ℕ):ℝ) by norm_num,Real.rpow_natCast] using HF S T hS hT hAl hAr north c hc

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
