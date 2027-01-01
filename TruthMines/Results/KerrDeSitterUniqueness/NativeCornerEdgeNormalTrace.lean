/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerAnnularSubcritical
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedDensityGradient
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedDensity
import Mathlib.Tactic

/-! # Actual exponential edge trace and inward normal derivative

Both reflected edge potentials have an exact logarithmic trace.
The derivative is taken in the real inward normal coordinate and
uses the identical retained logarithmic matching reference.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem normalDensity_partial_at_edge (S:Space)(T:GlobalTwist S)
    (left north upper:Bool)(r0 s:ℝ):
    partialDeriv 0 (cornerNormalDensity S T left north upper r0)
      (microscopicEuclidean (0,s))=
      cornerNormalSign upper*orbD 1 (logCornerR S T left north r0)
        (s,cornerNormalOffset upper):=by
  let f:=cornerNormalDensity S T left north upper r0
  let R:=logCornerR S T left north r0
  have fs:ContDiff ℝ ∞ f:=cornerNormalDensity_smooth S T left north upper r0
  have Rs:ContDiff ℝ ∞ R:=logCornerR_smooth S T left north r0
  have H:=retainedPacked_orbD_at (fs.differentiable (by simp) (microscopicEuclidean (0,s))) 0
  rw [show f∘microscopicEuclidean=R∘cornerNormalOrbit upper from
    cornerNormal_packed_eq S T left north upper r0,
    cornerNormal_partial upper (Rs.differentiable (by simp) _) 0,
    cornerNormalOrbit_apply] at H
  simpa [cornerNormalCoefficient,cornerNormalSlot,R,f] using H.symm

/-- The literal exponential of the matched real edge trace equals the
actual inward normal derivative divided by the common positive scale.
The sign at the horizon is reversed by the genuine inward chart. -/
theorem nativeCornerMatchedEdgeQ_trace_normal_derivative (S:Space)(T:GlobalTwist S)
    (left north upper:Bool){r0:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)
    (B t x:ℝ)(ht:0≤t+x):
    Real.exp (nativeCornerMatchedEdgeQ S T left north upper r0 B t (x•stdBasis 0))=
      partialDeriv 0 (cornerNormalDensity S T left north upper r0)
        (microscopicEuclidean (0,t+x))/Real.exp (nativeCornerRetainedReference S T left north r0 t):=by
  rw [nativeCornerMatchedEdgeQ_trace_eq,Real.exp_sub,normalDensity_partial_at_edge]
  cases upper
  · have H:=logCorner_axis_trace S T left north hr hrx (axisSquareEta B) ht
    change _∧_∧0<orbD 1 (logCornerR S T left north r0) (t+x,0)∧
      logCornerW S T left north r0 (axisSquareEta B) (t+x,0)=
        Real.log (orbD 1 (logCornerR S T left north r0) (t+x,0)) at H
    simp only [cornerRetainedOrbitW,Bool.false_eq_true,ite_false,cornerNormalOffset,cornerNormalSign]
    rw [H.2.2.2,Real.exp_log H.2.2.1,one_mul]
  · have H:=logCorner_horizon_trace S T left north hr hry ht
    change _∧_∧orbD 1 (logCornerR S T left north r0) (t+x,Real.pi/2)<0∧
      logCornerw S T left north r0 (t+x,Real.pi/2)=
        Real.log (-orbD 1 (logCornerR S T left north r0) (t+x,Real.pi/2)) at H
    simp only [cornerRetainedOrbitW,ite_true,cornerNormalOffset,cornerNormalSign]
    rw [H.2.2.2,Real.exp_log (neg_pos.mpr H.2.2.1),neg_one_mul]

/-- The same trace, expressed directly as the actual matched
inward derivative with no extra prefactor. -/
theorem nativeCornerMatchedEdgeQ_trace_normal_matched (S:Space)(T:GlobalTwist S)
    (left north upper:Bool){r0:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)
    (B t x:ℝ)(ht:0≤t+x):
    Real.exp (nativeCornerMatchedEdgeQ S T left north upper r0 B t (x•stdBasis 0))=
      partialDeriv 0 (cornerNormalMatchedDensity S T left north upper r0
        (nativeCornerRetainedReference S T left north r0 t)) (microscopicEuclidean (0,t+x)):=by
  let m:=nativeCornerRetainedReference S T left north r0 t
  let f:=cornerNormalDensity S T left north upper r0
  have E:cornerNormalMatchedDensity S T left north upper r0 m=fun y=>(Real.exp m)⁻¹*f y:=by
    funext y
    simp [cornerNormalMatchedDensity,f,div_eq_mul_inv,mul_comm]
  rw [nativeCornerMatchedEdgeQ_trace_normal_derivative S T left north upper hr hrx hry B t x ht]
  change partialDeriv 0 f (microscopicEuclidean (0,t+x))/Real.exp m=
    partialDeriv 0 (cornerNormalMatchedDensity S T left north upper r0 m) (microscopicEuclidean (0,t+x))
  rw [E,partialDeriv_smul ((cornerNormalDensity_smooth S T left north upper r0).differentiable (by simp) _)]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
