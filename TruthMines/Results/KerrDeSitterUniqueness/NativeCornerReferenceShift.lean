/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedReferenceGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerRawRectangleAnchor
import Mathlib.Tactic

/-! # Transfer of the same reference mean to the translated chart -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def nativeCornerRelativeReferenceDisk:Set E₂:=
  closedBall (microscopicEuclidean (0,Real.pi/8)) (Real.pi/512)

theorem nativeCornerReferenceDisk_shift_preimage (t:ℝ):
    cornerShiftEquiv t ⁻¹' nativeCornerReferenceDisk t=nativeCornerRelativeReferenceDisk:=by
  ext z
  change microscopicMeasureEquiv (cornerShiftEquiv t z)∈closedBall (microscopicEuclidean (t,Real.pi/8)) (Real.pi/512)↔
    z∈closedBall (microscopicEuclidean (0,Real.pi/8)) (Real.pi/512)
  rw [cornerShiftEquiv_apply,microscopicMeasureEquiv_apply,mem_closedBall,mem_closedBall,dist_eq_norm,dist_eq_norm]
  have H:microscopicEuclidean (t+z 0,z 1)-microscopicEuclidean (t,Real.pi/8)=
      z-microscopicEuclidean (0,Real.pi/8):=by
    ext i
    fin_cases i
    · change t+z 0-t=z 0-0
      ring
    · rfl
  rw [H]

theorem nativeCornerReferenceDisk_integral_shift (t:ℝ)(f:OrbitPlane→ℝ):
    (∫z in nativeCornerRelativeReferenceDisk,cornerNormalizedPull 1 t f z)=
      ∫z in nativeCornerReferenceDisk t,f z:=by
  rw [←nativeCornerReferenceDisk_shift_preimage t]
  simpa only [cornerNormalizedPull,div_one] using cornerShift_integral t f (nativeCornerReferenceDisk t)

theorem nativeCornerReferenceDisk_volume_shift (t:ℝ):
    volume.real nativeCornerRelativeReferenceDisk=volume.real (nativeCornerReferenceDisk t):=by
  have hm:volume nativeCornerRelativeReferenceDisk=volume (nativeCornerReferenceDisk t):=by
    rw [←nativeCornerReferenceDisk_shift_preimage t]
    apply (cornerShiftEquiv_preserving t).measure_preimage
    exact (nativeCornerReferenceDisk_compact t).measurableSet.nullMeasurableSet
  exact congrArg ENNReal.toReal hm

theorem nativeCornerReferenceDisk_mean_shift (t:ℝ)(f:OrbitPlane→ℝ):
    NativeStrip.referenceMean (nativeCornerReferenceDisk t) f=
      (∫z in nativeCornerRelativeReferenceDisk,cornerNormalizedPull 1 t f z)/
        volume.real nativeCornerRelativeReferenceDisk:=by
  unfold NativeStrip.referenceMean
  rw [nativeCornerReferenceDisk_integral_shift,nativeCornerReferenceDisk_volume_shift]

theorem nativeCornerRelativeReferenceDisk_volume_pos:0<volume.real nativeCornerRelativeReferenceDisk:=by
  rw [nativeCornerReferenceDisk_volume_shift 0,nativeCornerReferenceDisk_volume]
  positivity

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
