/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonCapStability
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCommonMinimalCaps
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLongitudinalGaugeIndex
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLocalChargeContinuation
import Mathlib.Tactic

/-! # The actual axisymmetric horizon index bound

The smaller horizon is globally minimizing. The larger horizon has a
common minimizing cut for both polar caps. The evaluation at that
cut is a single real linear constraint, so every two-plane of
smooth displacements has a nonzero coefficient pair of nonnegative
weighted index. The longitudinal case and the reverse ordering are
handled with the existing native identities.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.HorizonReversal
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
namespace TruthMines.Results.KerrDeSitterUniqueness

/-- The direct codimension-one cap argument, requiring no spectral
realization of the graph Jacobi operator. -/
theorem nativeHorizonIndexAtMostOne_left_smaller (S:Space)(T:GlobalTwist S)
    (hJ:T.J≠0)(hgap:S.horizonAreaLeft<S.horizonAreaRight) :
    HorizonIndexAtMostOne S := by
  have hstrict:(∫y in (0:ℝ)..Real.pi,meridianDensity S (0,y))<
      (∫y in (0:ℝ)..Real.pi,meridianDensity S (Real.pi,y)) := by
    by_contra! h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left h (show 0≤2*Real.pi by positivity))) hgap
  obtain ⟨y,hy,hN,hS⟩:=native_right_horizon_common_minimal_caps S T hJ hstrict
  have hW:Continuous (fun v=>meridianDensity S (Real.pi,v)):=
    (meridianDensity_smooth S).continuous.comp (continuous_const.prodMk continuous_id)
  have hSouth:finiteAreaDistance S.μ (nativeAreaFields S T) closedOrbitRect2
      (0,Real.pi) (Real.pi,y)=∫ v in y..Real.pi,meridianDensity S (Real.pi,v) := by
    have hsplit:=intervalIntegral.integral_add_adjacent_intervals
      (hW.intervalIntegrable (μ:=volume) 0 y) (hW.intervalIntegrable (μ:=volume) y Real.pi)
    rw [hS,←hsplit]
    ring
  have hm:minimumHorizon S 0:=⟨Or.inl rfl,by rw [min_eq_left hgap.le];rfl⟩
  intro D0 Dπ E0 Eπ hD0 hDπ hE0 hEπ
  obtain ⟨a,b,hab,hz⟩:∃ a b:ℝ,(a≠0∨b≠0)∧a*Dπ y+b*Eπ y=0 := by
    by_cases h:Eπ y=0
    · exact ⟨0,1,Or.inr one_ne_zero,by simp [h]⟩
    · refine ⟨Eπ y,-Dπ y,Or.inl h,?_⟩
      ring
  have h0:ContDiff ℝ ∞ (fun v=>a*D0 v+b*E0 v):=
    (contDiff_const.mul hD0).add (contDiff_const.mul hE0)
  have hπ:ContDiff ℝ ∞ (fun v=>a*Dπ v+b*Eπ v):=
    (contDiff_const.mul hDπ).add (contDiff_const.mul hEπ)
  have k0:=horizonGraphIndex_nonneg S hm h0
  have kπ:=horizonGraphIndex_nonneg_at_cap_crossing S T
    (Or.inr rfl : (Real.pi:ℝ)=0∨Real.pi=Real.pi) hy hN hSouth hπ hz
  refine ⟨a,b,hab,?_⟩
  unfold weightedHorizonIndex
  exact add_nonneg
    (mul_nonneg (surfaceGravityProfile_pos S (0,0)).le k0)
    (mul_nonneg (surfaceGravityProfile_pos S (Real.pi,0)).le kπ)

/-- Every genuine two-horizon space with nonzero actual Komar charge
has axisymmetric horizon index at most one. -/
theorem nativeHorizonIndexAtMostOne (S:Space)(hJ:actualSpin S≠0) :
    HorizonIndexAtMostOne S := by
  obtain ⟨T⟩:=globalTwist_exists S
  have mid:Real.pi/2∈Ioo (0:ℝ) Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have hT:actualSpin S=T.J:=T.komar _ mid
  have hJT:T.J≠0:=by simpa only [←hT] using hJ
  by_cases hlong:NativeLongitudinal S T
  · exact nativeLongitudinal_indexAtMostOne S T hlong
  · rcases nativeTranslation_strict_area_order S T hlong with hL|hR
    · exact nativeHorizonIndexAtMostOne_left_smaller S T hJT hL.1
    · let S₁:=swap S
      have hgap:S₁.horizonAreaLeft<S₁.horizonAreaRight:=by
        simpa only [S₁,swapped_areaLeft,swapped_areaRight] using hR.1
      obtain ⟨T₁⟩:=globalTwist_exists S₁
      have hT₁:actualSpin S₁=T₁.J:=T₁.komar _ mid
      have hJ₁:actualSpin S₁≠0:=by
        rw [show S₁=swap S from rfl,swapped_actualSpin,neg_ne_zero]
        exact hJ
      have hJT₁:T₁.J≠0:=by simpa only [←hT₁] using hJ₁
      have K:=nativeHorizonIndexAtMostOne_left_smaller S₁ T₁ hJT₁ hgap
      simpa only [S₁,swap_twice S] using swapped_horizonIndexAtMostOne S₁ K

/-- The actual non-model continuation no longer takes an index
hypothesis, since the two-cap argument proves it at every nonzero spin. -/
theorem native_local_smaller_area_step_nonzeroSpin (S:Space)(hn:¬IsModel S)
    (hJ:actualSpin S≠0):
    ∃ S':Space,S'.Λ=S.Λ∧actualSpin S'=actualSpin S∧
      smallerArea S<smallerArea S'∧largerArea S'<largerArea S :=
  native_local_smaller_area_step S hn (nativeHorizonIndexAtMostOne S hJ) hJ

end TruthMines.Results.KerrDeSitterUniqueness
end
