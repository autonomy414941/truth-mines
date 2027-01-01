/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedMeasure
import Mathlib.Tactic

/-! # Exact changes of the reference radius in corner charts

Increasing the reference radius by a positive factor translates
the logarithmic time by its logarithm. The actual radius, map,
density, conformal field and both potentials are unchanged.
In particular their normalized Euclidean pullbacks are identical,
not just asymptotic, on the reparameterized chart.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem logCornerRadius_mul_timeShift {k:ℝ}(hk:0<k)(r0:ℝ)(z:OrbitPlane):
    logCornerRadius (k*r0) (z.1+Real.log k,z.2)=logCornerRadius r0 z:=by
  unfold logCornerRadius
  rw [neg_add,Real.exp_add,Real.exp_neg (Real.log k),Real.exp_log hk]
  field_simp [hk.ne'] <;> ring

theorem logCornerMap_mul_timeShift {k:ℝ}(hk:0<k)(μ r0:ℝ)(left north:Bool)(z:OrbitPlane):
    logCornerMap μ left north (k*r0) (z.1+Real.log k,z.2)=logCornerMap μ left north r0 z:=by
  unfold logCornerMap logCornerX logCornerY
  rw [logCornerRadius_mul_timeShift hk]

theorem logCornerFields_mul_timeShift {k:ℝ}(hk:0<k)
    (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 η:ℝ)(z:OrbitPlane):
    logCornerSigma S left north (k*r0) (z.1+Real.log k,z.2)=logCornerSigma S left north r0 z ∧
    logCornerW S T left north (k*r0) η (z.1+Real.log k,z.2)=logCornerW S T left north r0 η z ∧
    logCornerw S T left north (k*r0) (z.1+Real.log k,z.2)=logCornerw S T left north r0 z ∧
    logCornerR S T left north (k*r0) (z.1+Real.log k,z.2)=logCornerR S T left north r0 z:=by
  simp only [logCornerSigma,logCornerW,logCornerw,logCornerR,
    logCornerMap_mul_timeShift hk,logCornerRadius_mul_timeShift hk, and_self]

theorem cornerNormalizedPull_mul_radius_timeShift {k:ℝ}(hk:0<k)
    (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 η M t:ℝ):
    cornerNormalizedPull M (t+Real.log k) (logCornerSigma S left north (k*r0))=
      cornerNormalizedPull M t (logCornerSigma S left north r0) ∧
    cornerNormalizedPull M (t+Real.log k) (logCornerW S T left north (k*r0) η)=
      cornerNormalizedPull M t (logCornerW S T left north r0 η) ∧
    cornerNormalizedPull M (t+Real.log k) (logCornerw S T left north (k*r0))=
      cornerNormalizedPull M t (logCornerw S T left north r0):=by
  have E(z:E₂):cornerShiftEquiv (t+Real.log k) z=
    ((cornerShiftEquiv t z).1+Real.log k,(cornerShiftEquiv t z).2):=by
    rw [cornerShiftEquiv_apply,cornerShiftEquiv_apply]
    congr 1
    ring
  refine ⟨funext fun z=>?_,funext fun z=>?_,funext fun z=>?_⟩
  · unfold cornerNormalizedPull
    rw [E,(logCornerFields_mul_timeShift hk S T left north r0 η (cornerShiftEquiv t z)).1]
  · unfold cornerNormalizedPull
    rw [E,(logCornerFields_mul_timeShift hk S T left north r0 η (cornerShiftEquiv t z)).2.1]
  · unfold cornerNormalizedPull
    rw [E,(logCornerFields_mul_timeShift hk S T left north r0 η (cornerShiftEquiv t z)).2.2.1]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
