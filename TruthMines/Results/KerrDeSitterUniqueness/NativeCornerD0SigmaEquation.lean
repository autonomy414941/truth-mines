/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0StaticPLimit
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerHalfPlaneSmallEnergy
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerHalfPlaneSystem
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorDifferencePointwise
import Mathlib.Tactic

/-! # Actual first-moment normalized conformal equation and potential

The exact signed source of w=Σ+P, together with the true shifted axial
equation, supplies the conformal equation. The original potential
keeps its physical scale D0 after the logarithmic gauge subtraction.
No limit equation or compactness hypothesis is used.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped ContDiff Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The exact physical cosmological potential after the first moment
gauge subtraction. The density moment is positive; no exterior
condition is required for this formula. -/
theorem nativeCornerD0Normalized_potential_eq (S:Space)(T:GlobalTwist S)(left north:Bool)
    (r0 t:ℝ)(hD:0<nativeCornerDensityMoment S T left north r0 t)(z:E₂):
    logCornerQ S left north r0 (cornerShiftEquiv t z)=
      2*S.Λ*nativeCornerDensityMoment S T left north r0 t*
        Real.exp (2*nativeCornerD0NormalizedSigma S T left north r0 t z):=by
  let D:=nativeCornerDensityMoment S T left north r0 t
  let σ:=nativeCornerD0NormalizedSigma S T left north r0 t
  have he:2*logCornerSigma S left north r0 (cornerShiftEquiv t z)=2*σ z+Real.log D:=by
    dsimp [σ,nativeCornerD0NormalizedSigma,cornerNormalizedPull,D]
    ring
  unfold logCornerQ
  rw [he,Real.exp_add,Real.exp_log hD]
  ring

/-- True shifted conformal equation at a mapped physical interior
point. The sign of cornerStaticDrift is the negative logarithmic
density gradient pairing; the original twist source is unscaled. -/
theorem nativeCornerD0NormalizedSigma_equation (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0)(t:ℝ)
    (hD:0<nativeCornerDensityMoment S T left north r0 t){z:E₂}
    (hz:logCornerMap S.μ left north r0 (cornerShiftEquiv t z)∈Exterior):
    let q:=nativeCornerD0NormalizedDensity S T left north r0 t
    let p:=nativeCornerD0NormalizedP S T left north r0 t
    let σ:=nativeCornerD0NormalizedSigma S T left north r0 t
    Δ σ z= -cornerStaticDrift q p z-‖planarGradient p z‖^2+
      logCornerTwistSource S T left north r0 (cornerShiftEquiv t z):=by
  intro q p σ
  let w:=cornerShiftEquiv t z
  let v:=microscopicEuclidean w
  let P:=logCornerP S T left north r0
  let W:=logCornerw S T left north r0
  let D:=nativeCornerDensityMoment S T left north r0 t
  have hv:euclideanPlane v=w:=microscopicEuclidean_plane _
  have hdom:v∈logCornerDifferenceDomain S left north r0:=by
    change logCornerMap S.μ left north r0 (euclideanPlane v)∈Exterior
    rwa [hv]
  have hp:ContDiffAt ℝ ∞ p z:=nativeCornerD0NormalizedP_smoothAt S T left north r0 t hz
  have hσ:ContDiffAt ℝ ∞ σ z:=
    (cornerNormalizedPull_smoothAt 1 t (logCornerSigma_smooth_reflected S left north hr).contDiffAt).sub contDiffAt_const
  have hW:ContDiffAt ℝ ∞ W w:=logCornerw_smoothAt_interior S T left north hr hz
  have hWraw:ContDiffAt ℝ ∞ (cornerNormalizedPull 1 t W) z:=cornerNormalizedPull_smoothAt 1 t hW
  have hsum:σ+p=(cornerNormalizedPull 1 t W)-(fun _:E₂=>Real.log D):=by
    funext y
    change logCornerSigma S left north r0 (cornerShiftEquiv t y)/1-Real.log D/2+
        (P (cornerShiftEquiv t y)/1-Real.log D/2)=W (cornerShiftEquiv t y)/1-Real.log D
    dsimp only [W]
    rw [logCornerw_eq]
    ring
  have hLap:Δ (σ+p) z=Δ (W∘euclideanPlane) v:=by
    rw [hsum,(hWraw.of_le (by simp)).laplacian_sub contDiffAt_const,
      InnerProductSpace.laplacian_const,Pi.zero_apply,sub_zero,
      cornerNormalizedPull_laplacian 1 t hW,div_one,
      cornerPacked_laplacian (show ContDiffAt ℝ ∞ W (euclideanPlane v) by rwa [hv]),hv]
  have hsP:ContDiffAt ℝ ∞ P w:=(corner_orbit_fields_smoothAt S T left north r0 hz).1
  have pd(i:Fin 2):partialDeriv i p z=partialDeriv i (P∘euclideanPlane) v:=by
    change partialDeriv i (fun y=>cornerNormalizedPull 1 t P y-Real.log D/2) z=_
    unfold partialDeriv
    rw [fderiv_sub_const]
    change partialDeriv i (cornerNormalizedPull 1 t P) z=partialDeriv i (P∘euclideanPlane) v
    rw [cornerNormalizedPull_partial 1 t (hsP.differentiableAt (by simp)),div_one,
      plane_partial (show DifferentiableAt ℝ P (euclideanPlane v) by
        rw [hv];exact hsP.differentiableAt (by simp)),hv]
  have pg:gradSq (P∘euclideanPlane) v=‖planarGradient p z‖^2:=by
    rw [planarGradient_sq_eq_gradSq]
    unfold gradSq
    exact Finset.sum_congr rfl (fun i _=>by rw [pd])
  have H:=packed_horizon_source_exact S T left north hr hdom
  have HT:∑i:Fin 2,(hyperbolicZ (P∘euclideanPlane)
    (logCornerActualY S T left north r0∘euclideanPlane) i v)^2=
    logCornerTwistSource S T left north r0 (euclideanPlane v):=
      (nativeLogCorner_halfPlane_system S T left north hr hdom).2.2.1
  unfold logCornerHorizonSourcePlane hyperbolicEnergy at H
  rw [pg,HT,hv,←hLap,(hσ.of_le (by simp)).laplacian_add (hp.of_le (by simp))] at H
  have hpEq:=nativeCornerD0NormalizedP_equation S T left north hr t hD hz
  change Δ p z=cornerStaticDrift q p z-2*logCornerTwistSource S T left north r0 w-
    logCornerQ S left north r0 w/2 at hpEq
  change Δ σ z= -cornerStaticDrift q p z-‖planarGradient p z‖^2+
    logCornerTwistSource S T left north r0 w
  linarith only [H,hpEq]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
