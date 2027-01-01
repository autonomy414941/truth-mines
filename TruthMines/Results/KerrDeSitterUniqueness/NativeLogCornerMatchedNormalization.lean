/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerFields
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistAxis
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHyperbolicLiouville
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedMeasure
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerFields
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistAxis
import Mathlib.Tactic

/-! # The actual matched normalization on a corner window

The sole density normalization is the positive scale exp m.
The conformal and orbit fields subtract half of m, and the
twist field subtracts the actual axis value and divides by exp m.
The original source, density equation, normalized twist and
hyperbolic first derivatives are preserved exactly.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def logCornerMatchedSigma (S:Space)(left north:Bool)(r0 m:ℝ)(z:OrbitPlane):ℝ:=
  logCornerSigma S left north r0 z-m/2

def logCornerMatchedP (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 m:ℝ)(z:OrbitPlane):ℝ:=
  logCornerP S T left north r0 z-m/2

def logCornerMatchedA (S:Space)(left north:Bool)(r0 m:ℝ)(z:OrbitPlane):ℝ:=
  logCornerA S left north r0 z-m/2

def logCornerMatchedR (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 m:ℝ)(z:OrbitPlane):ℝ:=
  logCornerR S T left north r0 z/Real.exp m

def logCornerActualY (S:Space)(T:GlobalTwist S)(left north:Bool)(r0:ℝ)(z:OrbitPlane):ℝ:=
  (actualTargetBackground S T).Y (logCornerMap S.μ left north r0 z)

def logCornerMatchedY (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 m:ℝ)(z:OrbitPlane):ℝ:=
  (logCornerActualY S T left north r0 z-relativeAxisTwistValue T north)/Real.exp m

theorem logCornerMatched_Q_eq (S:Space)(left north:Bool)(r0 m:ℝ)(z:OrbitPlane):
    logCornerQ S left north r0 z=
      2*S.Λ*Real.exp m*Real.exp (2*logCornerMatchedSigma S left north r0 m z):=by
  unfold logCornerQ logCornerMatchedSigma
  rw [mul_assoc (2*S.Λ),←Real.exp_add]
  congr 2
  ring

theorem logCornerMatched_density_log_eq (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 m:ℝ)
    {z:OrbitPlane}(hz:logCornerMap S.μ left north r0 z∈Exterior):
    0<logCornerMatchedR S T left north r0 m z∧
      Real.log (logCornerMatchedR S T left north r0 m z)=
        logCornerMatchedA S left north r0 m z+logCornerMatchedP S T left north r0 m z:=by
  have hR:=logCornerR_pos S T left north r0 hz
  refine ⟨div_pos hR (Real.exp_pos _),?_⟩
  unfold logCornerMatchedR logCornerMatchedA logCornerMatchedP
  rw [Real.log_div hR.ne' (Real.exp_pos m).ne',Real.log_exp,logCorner_density_log_eq S T left north r0 hz]
  ring

theorem logCornerMatched_b_eq (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 m:ℝ)
    {z:OrbitPlane}(hz:logCornerMap S.μ left north r0 z∈Exterior):
    logCornerMatchedY S T left north r0 m z*Real.exp (-2*logCornerMatchedP S T left north r0 m z)=
      logCornerB S T left north r0 z:=by
  unfold logCornerMatchedY logCornerMatchedP logCornerActualY logCornerB logCornerP
  rw [nativeAxisNormalizedTwist_eq_target S T north hz]
  unfold targetRelativeTwist
  rw [show -2*((actualTargetBackground S T).p (logCornerMap S.μ left north r0 z)-m/2)=
    -2*(actualTargetBackground S T).p (logCornerMap S.μ left north r0 z)+m by ring,Real.exp_add]
  field_simp [ne_of_gt (Real.exp_pos m)]

theorem logCornerMatched_density_equation (S:Space)(T:GlobalTwist S)(left north:Bool){r0:ℝ}(hr:0<r0)
    (m:ℝ){z:OrbitPlane}(hz:logCornerMap S.μ left north r0 z∈Exterior):
    -conformalLaplacian 1 (logCornerMatchedR S T left north r0 m) z=
      (2*S.Λ*Real.exp m*Real.exp (2*logCornerMatchedSigma S left north r0 m z))*
        logCornerMatchedR S T left north r0 m z:=by
  rw [←logCornerMatched_Q_eq]
  have h:= (logCorner_density_equations S T left north r0 hr hz).1
  have H:logCornerMatchedR S T left north r0 m=(fun q=>(Real.exp m)⁻¹*logCornerR S T left north r0 q):=by
    funext q
    unfold logCornerMatchedR
    rw [div_eq_mul_inv,mul_comm]
  rw [H,corner_lap_scale 1 _ (logCornerR_smooth S T left north r0).contDiffAt]
  linarith only [congrArg (fun x=>(Real.exp m)⁻¹*x) h]

theorem logCornerMatched_hyperbolicZ_eq (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 m:ℝ)
    (i:Fin 2){z:E₂}(hz:logCornerMap S.μ left north r0 (euclideanPlane z)∈Exterior):
    hyperbolicZ (logCornerMatchedP S T left north r0 m∘euclideanPlane)
      (logCornerMatchedY S T left north r0 m∘euclideanPlane) i z=
    hyperbolicZ (logCornerP S T left north r0∘euclideanPlane)
      (logCornerActualY S T left north r0∘euclideanPlane) i z:=by
  let Y:=logCornerActualY S T left north r0∘euclideanPlane
  let p:=logCornerP S T left north r0∘euclideanPlane
  have hs:ContDiffAt ℝ ∞ Y z:=by
    change ContDiffAt ℝ ∞ ((actualTargetBackground S T).Y∘(logCornerMap S.μ left north r0∘euclideanPlane)) z
    have h:=(actual_target_relative_data S T north hz).2.2.1
    exact h.comp z (((logCornerMap_smooth _ _ _ _).comp euclideanPlane.contDiff).contDiffAt)
  have hcomp:logCornerMatchedY S T left north r0 m∘euclideanPlane=
      (fun w=>(Real.exp m)⁻¹*(Y w-relativeAxisTwistValue T north)):=by
    funext w
    simp only [Function.comp_apply,logCornerMatchedY,Y,div_eq_mul_inv,mul_comm]
  have hd:fderiv ℝ (logCornerMatchedY S T left north r0 m∘euclideanPlane) z=
      (Real.exp m)⁻¹ • fderiv ℝ Y z:=by
    rw [hcomp]
    exact ((hs.differentiableAt (by simp)).hasFDerivAt.sub_const _ |>.const_mul _).fderiv
  unfold hyperbolicZ partialDeriv
  rw [hd]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,Function.comp_apply,logCornerMatchedP]
  rw [show -2*(logCornerP S T left north r0 (euclideanPlane z)-m/2)=
    -2*logCornerP S T left north r0 (euclideanPlane z)+m by ring,Real.exp_add]
  change (1/2)*(_*Real.exp m)*((Real.exp m)⁻¹*_)=(1/2)*_*_
  field_simp [ne_of_gt (Real.exp_pos m)]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
