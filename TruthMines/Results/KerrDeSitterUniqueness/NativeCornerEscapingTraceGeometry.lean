/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingBandGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarProductGeometry
import Mathlib.Tactic

/-! # The actual boundary values of the normalized potentials

Both edge traces are the same logarithm of the magnitude of the
normal derivative of the density. The middle density mean is exactly
the constant already used in the retained-band theorem. The common
normalized conformal field has the two true even symmetries.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def nativeCornerRetainedReference (S:Space)(T:GlobalTwist S)(left north:Bool)
    (r0 t:ℝ):ℝ:=
  whitneyMean (logCornerLogDensityPlane S T left north r0) t ((Real.pi/2)/4)

theorem nativeCornerRetainedNormalizedTrace_eq_pull
    (S:Space)(T:GlobalTwist S)(left north upper:Bool){r0 B M t s:ℝ}
    (hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)(ht:0≤t+s):
    cornerRetainedNormalizedTrace S T left north upper r0 t M s =
      cornerNormalizedPull M t (cornerRetainedOrbitW S T left north upper r0 B)
        (microscopicEuclidean (s,cornerNormalOffset upper)) -
        nativeCornerRetainedReference S T left north r0 t/M:=by
  have hP:cornerShiftEquiv t (microscopicEuclidean (s,cornerNormalOffset upper))=
    (t+s,cornerNormalOffset upper):=by rw [cornerShiftEquiv_apply];rfl
  unfold cornerRetainedNormalizedTrace cornerNormalizedPull nativeCornerRetainedReference
  rw [hP]
  cases upper
  · have H:=logCorner_axis_trace S T left north hr hrx (axisSquareEta B) ht
    simp only [cornerNormalOffset,Bool.false_eq_true,ite_false,cornerRetainedOrbitW,abs_of_pos H.2.2.1]
    rw [←H.2.2.2]
    ring
  · have H:=logCorner_horizon_trace S T left north hr hry ht
    simp only [cornerNormalOffset,ite_true,cornerRetainedOrbitW,abs_of_neg H.2.2.1]
    rw [←H.2.2.2]
    ring

theorem cornerNormalizedPull_even (M t e:ℝ)(f:OrbitPlane→ℝ)
    (hf:f∘cornerThetaReflect e=f)(z:E₂):
    cornerNormalizedPull M t f (microscopicEuclidean (z 0,2*e-z 1))=
      cornerNormalizedPull M t f z:=by
  unfold cornerNormalizedPull
  rw [cornerShiftEquiv_apply,cornerShiftEquiv_apply]
  have H:=congrFun hf (t+z 0,z 1)
  change f (t+z 0,2*e-z 1)=f (t+z 0,z 1) at H
  change f (t+z 0,2*e-z 1)/M=f (t+z 0,z 1)/M
  rw [H]

theorem nativeCornerNormalizedSigmaFamily_even
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north:Bool)(r0 δ B d:ℝ)
    (t:ℕ→ℝ)(n:ℕ)(z:E₂):
    let f:=nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t n
    f (microscopicEuclidean (z 0,2*0-z 1))=f z ∧
      f (microscopicEuclidean (z 0,2*(Real.pi/2)-z 1))=f z:=by
  exact ⟨cornerNormalizedPull_even _ _ 0 _ (logCornerSigma_reflect_axis _ _ _ _) z,
    cornerNormalizedPull_even _ _ (Real.pi/2) _ (logCornerSigma_reflect_horizon _ _ _ _) z⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
