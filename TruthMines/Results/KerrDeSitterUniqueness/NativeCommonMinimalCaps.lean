/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisHorizonDichotomy
public import TruthMines.Results.KerrDeSitterUniqueness.NativePolarRodDistance
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeAllJEstimates
import Mathlib.Tactic

/-! # A common minimizing cut of the larger horizon

The actual polar separation is the smaller horizon length. The
continuous distance alternatives cross at an interior latitude of
the larger horizon; both of its meridian caps attain their intrinsic
distance to their respective poles at this cut. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

theorem native_right_horizon_common_minimal_caps
    (S:Space)(T:GlobalTwist S)(hJ:T.J≠0)
    (hstrict:(∫y in (0:ℝ)..Real.pi,meridianDensity S (0,y))<
      (∫y in (0:ℝ)..Real.pi,meridianDensity S (Real.pi,y))):
    ∃y∈Ioo (0:ℝ) Real.pi,
      finiteAreaDistance S.μ (nativeAreaFields S T) closedOrbitRect2 (0,0) (Real.pi,y)=
        (∫z in (0:ℝ)..y,meridianDensity S (Real.pi,z)) ∧
      finiteAreaDistance S.μ (nativeAreaFields S T) closedOrbitRect2 (0,Real.pi) (Real.pi,y)=
        (∫z in (0:ℝ)..Real.pi,meridianDensity S (Real.pi,z))-
          (∫z in (0:ℝ)..y,meridianDensity S (Real.pi,z)):=by
  let F:=nativeAreaFields S T
  let d:=finiteAreaDistance S.μ F closedOrbitRect2
  let m:=d (0,0) (0,Real.pi)
  let W:=fun y:ℝ=>meridianDensity S (Real.pi,y)
  let a:=∫y in (0:ℝ)..Real.pi,W y
  let f:=fun y:ℝ=>d (0,0) (Real.pi,y)
  let g:=fun y:ℝ=>d (0,Real.pi) (Real.pi,y)
  let s:=fun y:ℝ=>∫z in (0:ℝ)..y,W z
  have mleft:m=(∫y in (0:ℝ)..Real.pi,meridianDensity S (0,y)):=by
    change finiteAreaDistance S.μ F closedOrbitRect2 (0,0) (0,Real.pi)=_
    rw [native_polar_distance_eq_min_horizon S T,min_eq_left hstrict.le]
  have m0:0<m:=by
    rw [mleft]
    exact meridian_integral_positive (F:=F) S.v₀_smooth.continuous S.a_smooth.continuous
      (fun _=>rfl) rfl (fun p _=>vProfile_pos S p) ⟨le_rfl,Real.pi_pos.le⟩
  have ma:m<a:=by rw [mleft];exact hstrict
  have cv:Convex ℝ closedOrbitRect2:=(convex_Icc _ _).prod (convex_Icc _ _)
  have cp:IsCompact closedOrbitRect2:=isCompact_Icc.prod isCompact_Icc
  have wc:Continuous (completionDensity F):=(meridianDensity_smooth S).continuous
  have hF:=wc.continuousOn (s:=closedOrbitRect2)
  have nd:((0,0):OrbitPlane)∈closedOrbitRect2:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩
  have sd:((0,Real.pi):OrbitPlane)∈closedOrbitRect2:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨Real.pi_pos.le,le_rfl⟩⟩
  have pd(y:ℝ)(hy:y∈Icc (0:ℝ) Real.pi):((Real.pi,y):OrbitPlane)∈closedOrbitRect2:=
    ⟨⟨Real.pi_pos.le,le_rfl⟩,hy⟩
  have zn:d (0,0) (Real.pi,0)=0:=
    collapsed_axis_zero nd (pd 0 ⟨le_rfl,Real.pi_pos.le⟩) rfl rfl
      (fun p _ h=>by change S.V p=0;simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,h])
  have zs:g Real.pi=0:=
    collapsed_axis_zero sd (pd Real.pi ⟨Real.pi_pos.le,le_rfl⟩) rfl rfl
      (fun p _ h=>by change S.V p=0;simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,h])
  have gn:g 0=m:=by
    have H:=finiteAreaDistance_triangle (μ:=S.μ) cv cp hF sd nd (pd 0 ⟨le_rfl,Real.pi_pos.le⟩)
    have K:=finiteAreaDistance_triangle (μ:=S.μ) cv cp hF sd (pd 0 ⟨le_rfl,Real.pi_pos.le⟩) nd
    change d (0,Real.pi) (Real.pi,0)≤d (0,Real.pi) (0,0)+d (0,0) (Real.pi,0) at H
    change d (0,Real.pi) (0,0)≤d (0,Real.pi) (Real.pi,0)+d (Real.pi,0) (0,0) at K
    have M:d (0,Real.pi) (0,0)=m:=rod_distance_symmetric S.μ F (0,Real.pi) (0,0)
    have Z:d (Real.pi,0) (0,0)=d (0,0) (Real.pi,0):=rod_distance_symmetric S.μ F (Real.pi,0) (0,0)
    rw [M,zn,add_zero] at H
    rw [M,Z,zn,add_zero] at K
    exact le_antisymm H K
  have gc:ContinuousOn g (Icc (0:ℝ) Real.pi):=
    (continuous_finiteAreaDistance (μ:=S.μ) cv cp hF sd).comp
      (continuous_const.prodMk continuous_id).continuousOn pd
  have WC:Continuous W:=(meridianDensity_smooth S).continuous.comp (continuous_const.prodMk continuous_id)
  have sc:Continuous s:=continuous_iff_continuousAt.mpr fun t=>
    (intervalIntegral.integral_hasDerivAt_right (WC.intervalIntegrable 0 t)
      WC.aestronglyMeasurable.stronglyMeasurableAtFilter WC.continuousAt).continuousAt
  let Δ:=fun y:ℝ=>s y-(m+g y)
  have Δc:ContinuousOn Δ (Icc (0:ℝ) Real.pi):=sc.continuousOn.sub (continuousOn_const.add gc)
  have Δ0:Δ 0<0:=by simp only [Δ,s,intervalIntegral.integral_same,gn];linarith only [m0]
  have Δπ:0<Δ Real.pi:=by
    change 0<a-(m+g Real.pi)
    rw [zs,add_zero];exact sub_pos.mpr ma
  obtain ⟨y,hy,he⟩:=intermediate_value_Icc Real.pi_pos.le Δc
    (show (0:ℝ)∈Icc (Δ 0) (Δ Real.pi) from ⟨Δ0.le,Δπ.le⟩)
  have hy':y∈Ioo (0:ℝ) Real.pi:=⟨lt_of_le_of_ne hy.1 (by intro h;rw [←h] at he;exact Δ0.ne he),
    lt_of_le_of_ne hy.2 (by intro h;rw [h] at he;exact Δπ.ne' he)⟩
  have H:s y=m+g y:=sub_eq_zero.mp he
  have pair:=native_right_horizon_distance_pair S T hJ hy
  change (f y=s y∨f y=m+g y)∧(g y=a-s y∨g y=m+f y) at pair
  have A:f y=s y:=by rcases pair.1 with h|h;exact h;exact h.trans H.symm
  have B:g y=a-s y:=by
    rcases pair.2 with h|h
    · exact h
    · exfalso
      linarith only [h,A,H,m0]
  exact ⟨y,hy',A,B⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
