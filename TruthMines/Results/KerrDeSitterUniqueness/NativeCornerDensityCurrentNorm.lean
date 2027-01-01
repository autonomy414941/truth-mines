/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedDensityGradient
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorDensityMoments
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientMoments
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedDensity
import Mathlib.Tactic

/-! # The true matched density derivative norm in each corner chart

The inward signed normal chart is a coordinate permutation and sign.
The centered interior chart is a translation. Both preserve the actual
Euclidean derivative length of the matched physical density; no estimate
or further hypothesis is asserted.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Equality of actual matched current length and derivative norm, with
the inward-normal sign and the angular/time permutation included. -/
theorem cornerNormalMatchedDensity_currentNorm_eq (S:Space)(T:GlobalTwist S)
    (left north upper:Bool)(r0 m:ℝ)(z:E₂):
    currentNorm (fun i=>orbD i (logCornerMatchedR S T left north r0 m))
      (cornerNormalOrbit upper (euclideanPlane z))=
      ‖fderiv ℝ (cornerNormalMatchedDensity S T left north upper r0 m) z‖:=by
  let f:=logCornerMatchedR S T left north r0 m
  let u:=cornerNormalMatchedDensity S T left north upper r0 m
  let p:=cornerNormalOrbit upper (euclideanPlane z)
  have fs:ContDiff ℝ ∞ f:=logCornerMatchedR_smooth S T left north r0 m
  have us:ContDiff ℝ ∞ u:=cornerNormalMatchedDensity_smooth S T left north upper r0 m
  have E:u∘microscopicEuclidean=f∘cornerNormalOrbit upper:=by
    funext w
    simp [u,f,cornerNormalMatchedDensity,cornerNormalDensity,logCornerMatchedR,
      microscopicEuclidean_plane]
  have H(i:Fin 2):partialDeriv i u z=
      cornerNormalCoefficient upper i*orbD (cornerNormalSlot i) f p:=by
    have h:=retainedPacked_orbD_at
      (us.differentiable (by simp) (microscopicEuclidean (euclideanPlane z))) i
    rw [E,cornerNormal_partial upper (fs.differentiable (by simp) p) i,
      microscopicEuclidean_leftInv] at h
    exact h.symm
  have hsq:gradSq u z=∑ i:Fin 2,(orbD i f p)^2:=by
    unfold gradSq
    rw [Fin.sum_univ_two,Fin.sum_univ_two,H 0,H 1]
    cases upper <;> simp [cornerNormalCoefficient,cornerNormalSlot,cornerNormalSign] <;> ring
  have hn:=gradientMagnitude_sq_eq_gradSq u z
  change ‖fderiv ℝ u z‖^2=gradSq u z at hn
  change currentNorm (fun i=>orbD i f) p=‖fderiv ℝ u z‖
  rw [currentNorm_eq,← hsq,← hn,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]

/-- The same equality at a genuine interior translation center, in the
actual retained-reference normalization (not a separately chosen scale). -/
theorem nativeCornerInteriorDensity_currentNorm_eq (S:Space)(T:GlobalTwist S)
    (left north:Bool)(r0 t:ℝ)(c z:E₂):
    currentNorm (fun i=>orbD i (logCornerMatchedR S T left north r0
      (nativeCornerRetainedReference S T left north r0 t)))
      (cornerInteriorCenterEquiv t c z)=
      ‖fderiv ℝ (nativeCornerInteriorDensity S T left north r0 t c) z‖:=by
  let f:=logCornerMatchedR S T left north r0 (nativeCornerRetainedReference S T left north r0 t)
  let u:=nativeCornerInteriorDensity S T left north r0 t c
  let p:=cornerInteriorCenterEquiv t c z
  let A:=horizonAffine (c 0) (c 1) false
  let g:=cornerNormalizedPull 1 t f
  have fs:ContDiff ℝ ∞ f:=logCornerMatchedR_smooth S T left north r0 _
  have E:u=g∘A:=cornerInteriorCenter_pull t c f
  have hs:DifferentiableAt ℝ g (A z):=
    (cornerNormalizedPull_smoothAt 1 t (fs.contDiffAt (x:=cornerShiftEquiv t (A z)))).differentiableAt
      (by simp)
  have hgrad:gradSq u z=conformalDot 1 f f p:=by
    rw [E,horizonAffine_gradSq (c 0) (c 1) false hs]
    change gradSq (cornerNormalizedPull 1 t f) (A z)=
      conformalDot 1 f f (cornerShiftEquiv t (A z))
    rw [cornerNormalizedPull_gradSq 1 t (z:=A z) (fs.differentiable (by simp) _)]
    simp
  have hsq:gradSq u z=∑ i:Fin 2,(orbD i f p)^2:=by
    rw [hgrad,Fin.sum_univ_two]
    change 1⁻¹^2*(orbD 0 f p*orbD 0 f p)+orbD 1 f p*orbD 1 f p=_
    ring
  have hn:=gradientMagnitude_sq_eq_gradSq u z
  change ‖fderiv ℝ u z‖^2=gradSq u z at hn
  change currentNorm (fun i=>orbD i f) p=‖fderiv ℝ u z‖
  rw [currentNorm_eq,← hsq,← hn,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
