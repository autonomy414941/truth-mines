/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSignedDensityMorreyFive
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalDensityGradientL5
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInteriorPhysicalDensityGradientL5
import all TruthMines.Results.KerrDeSitterUniqueness.NativeSignedDensityMorreyFive
import Mathlib.Tactic

/-! The actual four physical density charts in the unit-window
estimate. Uniform fifth moments and the true chart positivity
already proved by the density Harnack chapter give the claimed
log-density Hölder exponent, with an explicit common smaller
radius. No normalized-density scale or higher estimate is inferred. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem fixedSpin_corner_physical_logDensity_Morrey {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃R>0,∃N≥0,∃C:ℝ≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀right north:Bool,
      let q:=fun z:E₂=>cornerPhysicalDensityProfile S right north (z 0,z 1)
      let F:=fun z=>‖fderiv ℝ (fun y=>Real.log (q y)) z‖^5
      0<q 0∧
      (∀z∈physicalDensityQuarterWindow R,q 0/euclideanNewtonHarnackConstant 4≤q z∧
        q z≤euclideanNewtonHarnackConstant 4*q 0)∧
      IntegrableOn F (physicalDensityQuarterWindow (R/2))∧
      (∫ z in physicalDensityQuarterWindow (R/2),F z)≤N∧
      HolderOnWith C (3/5:ℝ≥0) (fun z=>Real.log (q z)) (closedBall (0:E₂) (R/16)):=by
  obtain ⟨R,hR,N,hN,H⟩:=fixedSpin_corner_physical_logDensity_L5 (A:=A) hΛ hJ hδ hδπ
  obtain ⟨C,HC⟩:=signedMeridianQuarter_logMorrey hR hN
  refine ⟨R,hR,N,hN,C,?_⟩
  intro S T hS hT hL hA right north q F
  obtain ⟨h0,hcmp,hI,hM⟩:=H S T hS hT hL hA right north
  have qs:ContDiff ℝ ∞ q:=by
    simpa [q,Function.comp_def,euclideanPlane_apply] using
      (cornerPhysicalDensityProfile_smooth S right north).comp euclideanPlane.contDiff
  have qe₀(z:E₂):q (normalReflect z)=q z:=by
    dsimp [q]
    rw [(normalReflect_coords z).1,(normalReflect_coords z).2]
    exact (cornerPhysicalDensityProfile_even S right north).1 _ _
  have qe₁(z:E₂):q (angularReflect 0 z)=q z:=by
    dsimp [q]
    rw [(angularReflect_coords 0 z).1,(angularReflect_coords 0 z).2,
      show (2:ℝ)*0-z 1= -z 1 by ring]
    exact (cornerPhysicalDensityProfile_even S right north).2 _ _
  have hp(z:E₂)(hz:z∈signedMeridianQuarter R):0<q z:=
    (div_pos h0 (by norm_num [euclideanNewtonHarnackConstant])).trans_le (hcmp z hz).1
  exact ⟨h0,hcmp,hI,hM,HC q qs qe₀ qe₁ hp (by simpa only [signedMeridianQuarter,physicalDensityQuarterWindow,q,show (5:ℝ)=(↑(5:ℕ):ℝ) by norm_num,Real.rpow_natCast] using hM)⟩

theorem fixedSpin_axis_physical_logDensity_Morrey_with_radius_cap {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2){Rcap:ℝ}(hcap:0<Rcap):
    ∃R>0,R≤Rcap∧∃N≥0,∃C:ℝ≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀(north:Bool)(c:ℝ),4*R≤c→c+4*R≤S.μ*Real.pi→
      let q:=fun z:E₂=>axisPhysicalDensityProfile S north c (z 0,z 1)
      let F:=fun z=>‖fderiv ℝ (fun y=>Real.log (q y)) z‖^5
      0<q 0∧
      (∀z∈physicalDensityHalfWindow 0 R,q 0/euclideanNewtonHarnackConstant 2≤q z∧
        q z≤euclideanNewtonHarnackConstant 2*q 0)∧
      IntegrableOn F (physicalDensityHalfWindow 0 (R/2))∧
      (∫ z in physicalDensityHalfWindow 0 (R/2),F z)≤N∧
      HolderOnWith C (3/5:ℝ≥0) (fun z=>Real.log (q z)) (closedBall (0:E₂) (R/16)):=by
  obtain ⟨R,hR,hRcap,N,hN,H⟩:=fixedSpin_axis_physical_logDensity_L5_with_radius_cap (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨C,HC⟩:=signedMeridianHalf_logMorrey hR hN 0
  refine ⟨R,hR,hRcap,N,hN,C,?_⟩
  intro S T hS hT hL hA north c hc hc' q F
  obtain ⟨h0,hcmp,hI,hM⟩:=H S T hS hT hL hA north c hc hc'
  have qs:ContDiff ℝ ∞ q:=by
    simpa [q,Function.comp_def,euclideanPlane_apply] using
      (axisPhysicalDensityProfile_smooth S north c).comp euclideanPlane.contDiff
  have qe₀(z:E₂):q (normalReflect z)=q z:=by
    dsimp [q]
    rw [(normalReflect_coords z).1,(normalReflect_coords z).2]
    exact axisPhysicalDensityProfile_even S north c _ _
  have hp(z:E₂)(hz:z∈signedMeridianHalf 0 R):0<q z:=
    (div_pos h0 (by norm_num [euclideanNewtonHarnackConstant])).trans_le (hcmp z hz).1
  have HH:=HC q qs qe₀ hp (by simpa only [signedMeridianHalf,physicalDensityHalfWindow,q,show (5:ℝ)=(↑(5:ℕ):ℝ) by norm_num,Real.rpow_natCast] using hM)
  have hzero:microscopicEuclidean (0,0)=0:=by ext i;fin_cases i <;> rfl
  rw [hzero] at HH
  exact ⟨h0,hcmp,hI,hM,HH⟩

theorem fixedSpin_horizon_physical_logDensity_Morrey {Λ J A:ℝ}(hΛ:0<Λ)(hJ:J≠0):
    ∃R>0,∃N≥0,∃C:ℝ≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀(right:Bool)(c:ℝ),4*R≤c→c+4*R≤Real.pi→
      let q:=fun z:E₂=>horizonDensityProfile S right (z 0,z 1)
      let F:=fun z=>‖fderiv ℝ (fun y=>Real.log (q y)) z‖^5
      let c₀:=microscopicEuclidean (0,c)
      0<q c₀∧
      (∀z∈physicalDensityHalfWindow c R,q c₀/euclideanNewtonHarnackConstant 2≤q z∧
        q z≤euclideanNewtonHarnackConstant 2*q c₀)∧
      IntegrableOn F (physicalDensityHalfWindow c (R/2))∧
      (∫ z in physicalDensityHalfWindow c (R/2),F z)≤N∧
      HolderOnWith C (3/5:ℝ≥0) (fun z=>Real.log (q z)) (closedBall c₀ (R/16)):=by
  obtain ⟨R,hR,N,hN,H⟩:=fixedSpin_horizon_physical_logDensity_L5 (A:=A) hΛ hJ
  obtain ⟨C,HC⟩:=signedMeridianHalf_logMorrey_uniform_center hR hN
  refine ⟨R,hR,N,hN,C,?_⟩
  intro S T hS hT hL hA right c hc hc' q F c₀
  obtain ⟨h0,hcmp,hI,hM⟩:=H S T hS hT hL hA right c hc hc'
  have qs:ContDiff ℝ ∞ q:=by
    simpa [q,Function.comp_def,euclideanPlane_apply] using
      (horizonDensityProfile_smooth S right).comp euclideanPlane.contDiff
  have qe₀(z:E₂):q (normalReflect z)=q z:=by
    dsimp [q]
    rw [(normalReflect_coords z).1,(normalReflect_coords z).2]
    exact horizonDensityProfile_even S right _ _
  have hp(z:E₂)(hz:z∈signedMeridianHalf c R):0<q z:=
    (div_pos h0 (by norm_num [euclideanNewtonHarnackConstant])).trans_le (hcmp z hz).1
  exact ⟨h0,hcmp,hI,hM,HC c q qs qe₀ hp (by simpa only [signedMeridianHalf,physicalDensityHalfWindow,q,show (5:ℝ)=(↑(5:ℕ):ℝ) by norm_num,Real.rpow_natCast] using hM)⟩

theorem fixedSpin_interior_physical_logDensity_Morrey {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃R>0,∃K≥1,∃N≥0,∃C:ℝ≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀c:E₂,c 0∈Icc δ (Real.pi-δ)→2*R≤c 1→c 1+2*R≤S.μ*Real.pi→
      let u:=nativeOpenAxisNormalDensity S true 0
      let F:=fun z:E₂=>‖fderiv ℝ (fun y=>Real.log (u y)) z‖^5
      0<u c∧
      (∀z∈closedBall c R,u c/K≤u z∧u z≤K*u c)∧
      IntegrableOn F (closedBall c (R/2))∧
      (∫ z in closedBall c (R/2),F z)≤N∧
      HolderOnWith C (3/5:ℝ≥0) (fun z=>Real.log (u z)) (closedBall c (R/16)):=by
  obtain ⟨R,hR,K,hK,N,hN,H⟩:=fixedSpin_interior_physical_logDensity_L5 (A:=A) hΛ hJ hδ hδπ
  obtain ⟨C,HC⟩:=disk_morrey_five_local_uniform_center (R:=R/4) (M:=N) (by positivity) hN
  refine ⟨R,hR,K,hK,N,hN,C,?_⟩
  intro S T hS hT hL hA c hc hc₁ hc₂ u F
  obtain ⟨h0,hcmp,hI,hM⟩:=H S T hS hT hL hA c hc hc₁ hc₂
  have Eq:2*(R/4)=R/2:=by ring
  have hp(z:E₂)(hz:z∈ball c (2*(R/4))):0<u z:=
    (div_pos h0 (by linarith)).trans_le (hcmp z (closedBall_subset_closedBall
      (by linarith) (ball_subset_closedBall hz))).1
  have fs:ContDiffOn ℝ ∞ (fun z=>Real.log (u z)) (ball c (2*(R/4))):=
    (nativeOpenAxisNormalDensity_smooth S true 0).contDiffOn.log (fun z hz=>(hp z hz).ne')
  have hi:IntegrableOn F (ball c (2*(R/4))):=hI.mono_set (by rw [Eq];exact ball_subset_closedBall)
  have hm:(∫z in ball c (2*(R/4)),F z)≤N:=by
    rw [Eq]
    exact (setIntegral_mono_set hI (Eventually.of_forall (fun z=>by dsimp [F]; exact pow_nonneg (norm_nonneg _) _))
      ball_subset_closedBall.eventuallySubset).trans hM
  have HH:=HC c _ fs (by simpa only [F,show (5:ℝ)=(↑(5:ℕ):ℝ) by norm_num,Real.rpow_natCast] using hi) (by simpa only [F,show (5:ℝ)=(↑(5:ℕ):ℝ) by norm_num,Real.rpow_natCast] using hm)
  rw [show R/4/4=R/16 by ring] at HH
  exact ⟨h0,hcmp,hI,hM,HH⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
