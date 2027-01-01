/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskAnnularCircleSelection
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerDifferenceDiskBound
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerDifferenceSmallBall
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerDifferenceEquations
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs

/-! # Actual inner disk bound from annular energy

The annular first-jet bound selects a genuine ordinary circle
on which the logarithmic difference is uniformly bounded.
Its superharmonic and twisted-square subharmonic equations
then propagate that sphere bound to the inner disk. The
annular moment assumption is explicit.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual difference is uniformly bounded on the inner disk,
given the specified ordinary annular first-jet bound and outer
normalized-twist bound. The resulting constant is independent of
the actual solution, chart and center. -/
theorem logCorner_interior_difference_disk_uniform_bound {R N B:ℝ}
    (hR:0<R)(hN:0≤N)(hB:0≤B):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S)(left north:Bool){r0:ℝ},0<r0→∀c:E₂,
      closedBall c (4*R)⊆logCornerDifferenceDomain S left north r0→
      (∀z∈closedBall c (4*R),|logCornerTwistPlane S T left north r0 z|≤B)→
      (∫z in ball c (2*R) \ closedBall c R,
        (logCornerDifferencePlane S T left north r0 z)^2+
          ‖planarGradient (logCornerDifferencePlane S T left north r0) z‖^2)≤N→
      ∀z∈closedBall c R,|logCornerDifferencePlane S T left north r0 z|≤C:=by
  obtain ⟨C,hC,hCircle⟩:=exists_circle_uniform_bound_of_annular_H1 hR hN
  refine ⟨C+B^2,add_nonneg hC (by rw [pow_two]; exact mul_nonneg hB hB),?_⟩
  intro S T left north r0 _hr0 c hc hb hMass
  let h:=logCornerDifferencePlane S T left north r0
  let K:=ball c (2*R) \ closedBall c R
  have hs(z:Plane)(hz:z∈closedBall c (4*R)):ContDiffAt ℝ ∞ h z:=
    (corner_difference_smooth S T left north r0 (hc hz)).comp z euclideanPlane.contDiff.contDiffAt
  have hsub3:ball c (3*R)⊆closedBall c (4*R):=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have h3:ContDiffOn ℝ ∞ h (ball c (3*R)):=
    fun z hz=>(hs z (hsub3 hz)).contDiffWithinAt
  have hcont:ContinuousOn (fun z=>h z^2+‖fderiv ℝ h z‖^2) (closedBall c (2*R)):=by
    intro z hz
    have H:=hs z (closedBall_subset_closedBall (show 2*R≤4*R by linarith) hz)
    exact ((H.continuousAt.pow 2).add
      (((H.fderiv_right (m:=∞) (by simp)).continuousAt.norm).pow 2)).continuousWithinAt
  have hInt:IntegrableOn (fun z=>h z^2+‖fderiv ℝ h z‖^2) K volume:=
    (hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      (sdiff_subset.trans ball_subset_closedBall)
  have hMass':(∫z in K,h z^2+‖fderiv ℝ h z‖^2)≤N:=by
    change (∫z in K,h z^2+‖planarGradient h z‖^2)≤N at hMass
    simpa only [planarGradient_norm_fderiv] using hMass
  obtain ⟨s,hs',hS⟩:=hCircle c h h3 hInt hMass'
  have hs0:0<s:=hR.trans hs'.1
  have hsmall:closedBall c (2*s)⊆logCornerDifferenceDomain S left north r0:=
    (closedBall_subset_closedBall (show 2*s≤4*R by linarith [hs'.2])).trans hc
  have hBdry:∀z∈sphere c s,|logCornerB S T left north r0 (euclideanPlane z)|≤B:=by
    intro z hz
    exact hb z (closedBall_subset_closedBall (show s≤4*R by linarith [hs'.2])
      (sphere_subset_closedBall hz))
  have H:=logCorner_logDifference_disk_bound S T left north r0 hs0 hsmall hS hBdry
  intro z hz
  exact H z (closedBall_subset_closedBall hs'.1.le hz)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
