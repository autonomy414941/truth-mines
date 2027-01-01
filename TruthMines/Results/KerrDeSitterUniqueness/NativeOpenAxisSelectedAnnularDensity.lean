/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisInteriorMatchedDensity
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisSelectedEndpointDensity
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfAnnulusRangeFlux
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisNormalDensity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedDensity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerSelectedAnnularDensity

/-! # Ordinary-axis matched density on the selected upper half annulus

The selected opposite endpoints control the low-normal part of the
actual annulus. The remaining part lies in the strictly positive
interior band. A true coordinate swap preserves the derivative norm,
so both estimates use the same matched physical chart.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem axisNormalSwap_partial1 {f:E₂→ℝ} (hf:ContDiff ℝ ∞ f) (z:E₂) :
    partialDeriv 1 (f∘axisNormalSwap) z=partialDeriv 0 f (axisNormalSwap z) := by
  have H:=retainedPacked_orbD_at
    ((hf.comp axisNormalSwap_smooth).differentiable (by simp) (microscopicEuclidean (euclideanPlane z))) 1
  rw [microscopicEuclidean_leftInv,axisNormalSwap_packed,cornerNormal_partial false
    ((hf.comp microscopicEuclidean_smooth).differentiable (by simp) _) 1] at H
  rw [←H]
  simpa [cornerNormalCoefficient,cornerNormalSign,cornerNormalSlot,axisNormalSwap,Function.comp_def]
    using retainedPacked_orbD_at (hf.differentiable (by simp)
      (microscopicEuclidean (cornerNormalOrbit false (euclideanPlane z)))) 0

private theorem axisNormalSwap_fderiv_norm {f:E₂→ℝ} (hf:ContDiff ℝ ∞ f) (z:E₂) :
    ‖fderiv ℝ (f∘axisNormalSwap) z‖=‖fderiv ℝ f (axisNormalSwap z)‖ := by
  have H:‖fderiv ℝ (f∘axisNormalSwap) z‖^2=‖fderiv ℝ f (axisNormalSwap z)‖^2:=by
    rw [show ‖fderiv ℝ (f∘axisNormalSwap) z‖^2=gradSq (f∘axisNormalSwap) z from
      gradientMagnitude_sq_eq_gradSq _ _,
      show ‖fderiv ℝ f (axisNormalSwap z)‖^2=gradSq f (axisNormalSwap z) from
      gradientMagnitude_sq_eq_gradSq _ _]
    unfold gradSq
    rw [Fin.sum_univ_two,Fin.sum_univ_two,axisNormalSwap_partial0 hf,axisNormalSwap_partial1 hf]
    ring
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt H

private theorem axisNormalSwap_involutive (z:E₂) : axisNormalSwap (axisNormalSwap z)=z := by
  rw [axisNormalSwap_apply,axisNormalSwap_apply]
  change microscopicEuclidean (z 0,z 1)=z
  rw [←euclideanPlane_apply,microscopicEuclidean_leftInv]

/-- The same literal matched density in the two coordinate orders. -/
theorem nativeOpenAxisNormalMatchedDensity_eq_swap (S:Space)(north:Bool)(c m:ℝ):
    nativeOpenAxisNormalMatchedDensity S north c m=nativeOpenAxisMatchedDensity S north c m∘axisNormalSwap:=by
  funext w
  change nativeCurrentDensity S (nativeOpenAxisChart S north c (axisNormalSwap w))/Real.exp m=
    (Real.exp m)⁻¹*nativeCurrentDensity S (nativeOpenAxisChart S north c (axisNormalSwap w))
  ring

theorem nativeOpenAxisNormalMatchedDensity_swap_derivative_norm (S:Space)(north:Bool)(c m:ℝ)(z:E₂):
    ‖fderiv ℝ (nativeOpenAxisNormalMatchedDensity S north c m) (axisNormalSwap z)‖=
      ‖fderiv ℝ (nativeOpenAxisMatchedDensity S north c m) z‖:=by
  rw [nativeOpenAxisNormalMatchedDensity_eq_swap,axisNormalSwap_fderiv_norm
    (nativeOpenAxisMatchedDensity_smooth S north c m),axisNormalSwap_involutive]

/-- A uniform matched value and first-jet bound on a selected genuine
half-annular range, with the radius and width independent of the solution. -/
theorem nativeOpenAxis_matched_selected_annular_density {Λ J A r0 δ B Mmax:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax):
    ∃b>0,b≤(r0/2048)/4∧∃D≥0,
      ∀ (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      S.Λ=Λ → T.J=J → S.horizonAreaLeft≤A → S.horizonAreaRight≤A →
      r0≤S.μ*Real.pi/2 → r0/4≤c → c≤S.μ*Real.pi-r0/4 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B (r0/4)≤Mmax →
      let R:=r0/2048
      ∃s∈Icc (5*R/4) (7*R/4),
      let Dref:=nativeOpenAxisReferenceDisk (r0/4)
      let f:=(fun z=>Real.log (S.U z*S.V z))∘nativeOpenAxisChart S north c
      let m:=(∫z in Dref,f z)/volume.real Dref
      let u:=nativeOpenAxisMatchedDensity S north c m
      ∀z∈upperHalfAnnulusRange (s-b) (s+b),u z≤D∧‖fderiv ℝ u z‖≤D := by
  let R:=r0/2048
  have hR:0<R:=by positivity
  obtain ⟨a,ha,ha64,C,hC,H0⟩:=nativeOpenAxis_matched_selected_endpoint_density (A:=A)
    hΛ hJ hr hry hrδ hδ hδπ hB hMmax
  change a≤R/64 at ha64
  let b:=a/16
  have hb:0<b:=by positivity
  have hbR:b≤R/4:=by dsimp [b];linarith
  have hbR':b≤R:=by linarith
  obtain ⟨D,hD,H1⟩:=nativeOpenAxis_matched_interior_density_bounds hΛ hJ hr hry hb hbR'
  refine ⟨b,hb,hbR,max C D,hC.trans (le_max_left _ _),?_⟩
  intro S T north c hS hT hAL hAR hrx hc hc' htw hNorm R'
  obtain ⟨s,hs,Hs⟩:=H0 S T north c hS hT hAL hAR hrx hc hc' htw hNorm
  refine ⟨s,hs,?_⟩
  intro Dref f m u z hz
  have h1:0<z 1:=hz.2
  have hnorm:‖z‖<s+b:=by simpa [mem_ball,dist_zero_right] using hz.1.1
  have hnormR:‖z‖<2*R:=by
    change s∈Icc (5*R/4) (7*R/4) at hs
    linarith [hs.2]
  have h0B:|z 0|<2*R:=(microscopic_coordinate_abs_le z 0).trans_lt hnormR
  have h1B:|z 1|<2*R:=(microscopic_coordinate_abs_le z 1).trans_lt hnormR
  by_cases hzb:z 1<b
  · obtain ⟨e,he,hw⟩:=cornerArc_endpoint_geometry hR ha (show b=a/16 from rfl) hs hz hzb 0
    have hw':axisNormalSwap z∈closedBall (microscopicEuclidean (0,e)) (a/2):=by
      rw [axisNormalSwap_apply]
      simpa only [zero_add] using hw
    have H:=Hs e he (axisNormalSwap z) hw'
    have hval:nativeOpenAxisNormalMatchedDensity S north c m (axisNormalSwap z)=u z:=by
      rw [nativeOpenAxisNormalMatchedDensity_eq_swap,Function.comp_apply,axisNormalSwap_involutive]
    have hder:=nativeOpenAxisNormalMatchedDensity_swap_derivative_norm S north c m z
    change |nativeOpenAxisNormalMatchedDensity S north c m (axisNormalSwap z)|≤C∧
      ‖fderiv ℝ (nativeOpenAxisNormalMatchedDensity S north c m) (axisNormalSwap z)‖≤C at H
    rw [hval,hder] at H
    exact ⟨((le_abs_self _).trans H.1).trans (le_max_left _ _),H.2.trans (le_max_left _ _)⟩
  · have hz0:z 0∈Icc (-2*R) (2*R):=
      ⟨by linarith [(abs_lt.mp h0B).1],(abs_lt.mp h0B).2.le⟩
    have hz1:z 1∈Icc b (2*R):=⟨le_of_not_gt hzb,(abs_lt.mp h1B).2.le⟩
    have H:=H1 S T north c hS hT hrx hc hc' z hz0 hz1
    exact ⟨H.1.trans (le_max_right _ _),H.2.trans (le_max_right _ _)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
