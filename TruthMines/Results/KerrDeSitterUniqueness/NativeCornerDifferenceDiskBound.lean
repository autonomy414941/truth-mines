/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerDifferenceEquations
public import TruthMines.Core.Analysis.EllipticPDE.WeakMaximumPrinciple
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerDifferenceEquations
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskDriftDifferenceCutoff
import Mathlib.Tactic

/-! # Disk comparison for the actual corner logarithmic difference

The canonical elliptic weak maximum principle applies directly
to the identity principal symbol, genuine smooth gradient drift
and zero zeroth-order coefficient. A local sphere estimate for the
difference and the normalized twist then controls the difference
throughout the disk. No such sphere estimate is postulated for the
geometric family as a whole.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric
open scoped Topology ContDiff BigOperators InnerProductSpace
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.EllipticPDE
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private def diskDriftOperator (f:Plane→ℝ):SecondOrderLinearOperator Plane where
  A _:=LinearMap.id
  b:=planarGradient f
  c _:=0

private theorem diskDriftOperator_apply (f u:Plane→ℝ)(z:Plane):
    (diskDriftOperator f).apply u z=
      Laplacian.laplacian u z+⟪planarGradient f z,planarGradient u z⟫_ℝ:=by
  have hd:fderiv ℝ u z (planarGradient f z)=
      ⟪planarGradient f z,planarGradient u z⟫_ℝ:=by
    rw [directional_eq_sum,grad_inner]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  rw [←SecondOrderLinearOperator.laplacianOperator_apply,←hd]
  simp [SecondOrderLinearOperator.apply,SecondOrderLinearOperator.principalPart,
    diskDriftOperator,laplacianOperator]

private theorem diskGradient_continuousOn {U:Set Plane}(hU:IsOpen U)
    {f:Plane→ℝ}(hf:ContDiffOn ℝ ∞ f U):
    ContinuousOn (planarGradient f) U:=by
  have hp(i:Fin 2):ContDiffOn ℝ ∞ (partialDeriv i f) U:=
    ((hf.fderiv_of_isOpen hU (m:=∞) (by simp)).clm_apply contDiffOn_const)
  unfold planarGradient
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).symm.continuous.comp_continuousOn
  exact continuousOn_pi.mpr fun i=>(hp i).continuousOn

private theorem diskDrift_bound {c:Plane}{R:ℝ}(hR:0<R)
    {f:Plane→ℝ}(hf:ContDiffOn ℝ ∞ f (ball c (2*R))):
    ∃D:ℝ,∀z∈ball c R,‖(diskDriftOperator f).b z‖≤D:=by
  have sub:closedBall c R⊆ball c (2*R):=closedBall_subset_ball (by linarith)
  obtain ⟨D,hD⟩:=(isCompact_closedBall c R).exists_bound_of_continuousOn
    ((diskGradient_continuousOn isOpen_ball hf).mono sub)
  exact ⟨D,fun z hz=>hD z (ball_subset_closedBall hz)⟩

/-- Ordinary weak maximum principle for the actual Euclidean drift
Laplacian on a disk. Its drift is bounded on that fixed disk by local
smoothness, not by a uniform family hypothesis. -/
theorem drift_disk_max_le_boundary {c:Plane}{R:ℝ}(hR:0<R)
    (u f:Plane→ℝ)(hu:ContDiffOn ℝ ∞ u (ball c (2*R)))
    (hf:ContDiffOn ℝ ∞ f (ball c (2*R)))
    (hsub:∀z∈ball c R,0≤Laplacian.laplacian u z+
      ⟪planarGradient f z,planarGradient u z⟫_ℝ)
    (C:ℝ)(hboundary:∀z∈sphere c R,u z≤C):
    ∀z∈closedBall c R,u z≤C:=by
  have sub:closedBall c R⊆ball c (2*R):=closedBall_subset_ball (by linarith)
  obtain ⟨D,hD⟩:=diskDrift_bound hR hf
  have hcont:ContinuousOn u (closure (ball c R)):=by
    rw [closure_ball c hR.ne']
    exact hu.continuousOn.mono sub
  have hdiff:ContDiffOn ℝ 2 u (ball c R):=
    (hu.of_le (by simp)).mono (ball_subset_closedBall.trans sub)
  have hell:(diskDriftOperator f).IsUniformlyEllipticOn (ball c R) 1:=
    SecondOrderLinearOperator.laplacianOperator_isUniformlyEllipticOn _
  have hzero:∀z∈ball c R,(diskDriftOperator f).c z=0:=fun _ _=>rfl
  have hL:∀z∈ball c R,0≤(diskDriftOperator f).apply u z:=by
    intro z hz
    rw [diskDriftOperator_apply]
    exact hsub z hz
  have hb:∀z∈frontier (ball c R),u z≤C:=by
    rw [frontier_ball c hR.ne']
    exact hboundary
  have H:=weak_maximum_principle_zero (diskDriftOperator f) isOpen_ball
    isBounded_ball hcont hdiff hell hD hzero hL hb
  rw [closure_ball c hR.ne'] at H
  exact H

/-- The corresponding minimum principle with the same genuine drift. -/
theorem drift_disk_min_ge_boundary {c:Plane}{R:ℝ}(hR:0<R)
    (u f:Plane→ℝ)(hu:ContDiffOn ℝ ∞ u (ball c (2*R)))
    (hf:ContDiffOn ℝ ∞ f (ball c (2*R)))
    (hsub:∀z∈ball c R,Laplacian.laplacian u z+
      ⟪planarGradient f z,planarGradient u z⟫_ℝ≤0)
    (C:ℝ)(hboundary:∀z∈sphere c R,C≤u z):
    ∀z∈closedBall c R,C≤u z:=by
  have sub:closedBall c R⊆ball c (2*R):=closedBall_subset_ball (by linarith)
  obtain ⟨D,hD⟩:=diskDrift_bound hR hf
  have hcont:ContinuousOn u (closure (ball c R)):=by
    rw [closure_ball c hR.ne']
    exact hu.continuousOn.mono sub
  have hdiff:ContDiffOn ℝ 2 u (ball c R):=
    (hu.of_le (by simp)).mono (ball_subset_closedBall.trans sub)
  have hell:(diskDriftOperator f).IsUniformlyEllipticOn (ball c R) 1:=
    SecondOrderLinearOperator.laplacianOperator_isUniformlyEllipticOn _
  have hzero:∀z∈ball c R,(diskDriftOperator f).c z=0:=fun _ _=>rfl
  have hL:∀z∈ball c R,(diskDriftOperator f).apply u z≤0:=by
    intro z hz
    rw [diskDriftOperator_apply]
    exact hsub z hz
  have hb:∀z∈frontier (ball c R),C≤u z:=by
    rw [frontier_ball c hR.ne']
    exact hboundary
  have H:=weak_minimum_principle_zero (diskDriftOperator f) isOpen_ball
    isBounded_ball hcont hdiff hell hD hzero hL hb
  rw [closure_ball c hR.ne'] at H
  exact H

/-- A superharmonic difference and its subharmonic square correction
are controlled by the given sphere values. The square bound only on
the sphere is sufficient. -/
theorem drift_difference_disk_bound {c:Plane}{R:ℝ}(hR:0<R)
    (h f b:Plane→ℝ)(hh:ContDiffOn ℝ ∞ h (ball c (2*R)))
    (hf:ContDiffOn ℝ ∞ f (ball c (2*R)))(hb:ContDiffOn ℝ ∞ b (ball c (2*R)))
    (hminus:∀z∈ball c R,Laplacian.laplacian h z+⟪planarGradient f z,planarGradient h z⟫_ℝ≤0)
    (hplus:∀z∈ball c R,0≤Laplacian.laplacian (fun w=>h w+(b w)^2) z+
      ⟪planarGradient f z,planarGradient (fun w=>h w+(b w)^2) z⟫_ℝ)
    {B C:ℝ}
    (hbound:∀z∈sphere c R,|h z|≤C)(bbound:∀z∈sphere c R,|b z|≤B):
    ∀z∈closedBall c R,|h z|≤C+B^2:=by
  have lo:=drift_disk_min_ge_boundary hR h f hh hf hminus (-C)
    (fun z hz=>(abs_le.mp (hbound z hz)).1)
  have hi:=drift_disk_max_le_boundary hR (fun w=>h w+(b w)^2) f
    (hh.add (hb.pow 2)) hf hplus (C+B^2) (by
      intro z hz
      have h₁: h z≤C:=(abs_le.mp (hbound z hz)).2
      have h₂: (b z)^2≤B^2:=by
        rw [←sq_abs (b z)]
        exact pow_le_pow_left₀ (abs_nonneg _) (bbound z hz) _
      linarith only [h₁,h₂])
  intro z hz
  have L:=lo z hz
  have H:=hi z hz
  exact abs_le.mpr ⟨by linarith only [L,sq_nonneg B],
    by linarith only [H,sq_nonneg (b z)]⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

open LocalDisk

/-- The native corner difference in (4.6) obeys the disk comparison
with its genuine twisted square. Both boundary bounds remain explicit
inputs, rather than conclusions about the geometric family. -/
theorem logCorner_logDifference_disk_bound (S:Space)(T:GlobalTwist S)
    (left north:Bool)(r0:ℝ){c:E₂}{R:ℝ}(hR:0<R)
    (hsub:closedBall c (2*R)⊆logCornerDifferenceDomain S left north r0)
    {B C:ℝ}
    (hbound:∀z∈sphere c R,|logCornerDifference S T left north r0 (euclideanPlane z)|≤C)
    (bbound:∀z∈sphere c R,|logCornerB S T left north r0 (euclideanPlane z)|≤B):
    ∀z∈closedBall c R,|logCornerDifference S T left north r0 (euclideanPlane z)|≤C+B^2:=by
  let h:=logCornerDifference S T left north r0∘euclideanPlane
  let f:=(fun w=>Real.log (logCornerR S T left north r0 w))∘euclideanPlane
  let b:=logCornerB S T left north r0∘euclideanPlane
  have loc:ball c (2*R)⊆logCornerDifferenceDomain S left north r0:=
    ball_subset_closedBall.trans hsub
  have hh:ContDiffOn ℝ ∞ h (ball c (2*R)):=by
    intro z hz
    exact ((corner_difference_smooth S T left north r0 (loc hz)).comp z
      euclideanPlane.contDiff.contDiffAt).contDiffWithinAt
  have hf:ContDiffOn ℝ ∞ f (ball c (2*R)):=by
    intro z hz
    exact (((logCornerR_smooth S T left north r0).contDiffAt.log
      (logCornerR_pos S T left north r0 (loc hz)).ne').comp z
      euclideanPlane.contDiff.contDiffAt).contDiffWithinAt
  have hb:ContDiffOn ℝ ∞ b (ball c (2*R)):=by
    intro z hz
    exact ((corner_b_smooth S T left north r0 (loc hz)).comp z
      euclideanPlane.contDiff.contDiffAt).contDiffWithinAt
  have loc':ball c R⊆logCornerDifferenceDomain S left north r0:=
    (ball_subset_ball (by linarith)).trans loc
  apply drift_difference_disk_bound hR h f b hh hf hb _ _ hbound bbound
  · intro z hz
    rw [(logCorner_logDifference_equations S T left north r0 (loc' hz)).1]
    have H:=logCornerTwistSource_nonneg S T left north r0 (euclideanPlane z)
    linarith only [H]
  · intro z hz
    exact (logCorner_logDifference_equations S T left north r0 (loc' hz)).2

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
