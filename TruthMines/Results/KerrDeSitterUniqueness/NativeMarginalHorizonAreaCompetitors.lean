/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMarginalHorizonExpansionLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonGraphMinimum
import Mathlib.Tactic

 /-! # Genuine marginal graph area competitors

The actual characteristic leaves reach the two collapsed axes and
give admissible smooth arcs in the completed area metric. Their
length cannot be smaller than the minimum horizon area. -/

@[expose] public noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff Interval Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace MarginalHorizonGraph

variable {S:Space}{x:ℝ}{d:ℝ→ℝ}(F:MarginalHorizonGraph S x d)

theorem physical_inward {s t:ℝ}(hs:s∈Icc 0 Real.pi)(ht:t∈Ioo 0 F.δ)
    (hx:x=0∨x=Real.pi):(F.physical (s,t)).1∈Ioo 0 Real.pi:=by
  have hW:(s,t)∈graphProjectionDomain F.δ:=⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,
    (neg_lt_zero.mpr F.δ_pos).trans ht.1,ht.2⟩
  have R:=F.project_pos (s,t) (F.source_proj_closed hW)
  have rp:0<t*graphCharV F.X (s,t):=mul_pos ht.1 R.2.1
  have rc:t*graphCharV F.X (s,t)<S.μ*Real.pi:=(abs_lt.mp R.2.2).2
  have A:0<t*graphCharV F.X (s,t)/S.μ:=div_pos rp S.μ_pos
  have B:t*graphCharV F.X (s,t)/S.μ<Real.pi:=(div_lt_iff₀ S.μ_pos).2 (by simpa [mul_comm] using rc)
  let r:=t*graphCharV F.X (s,t)
  change 0<r/S.μ at A
  change r/S.μ<Real.pi at B
  change x+horizonInwardSign x*r/S.μ∈Ioo 0 Real.pi
  rcases hx with e|e
  · rw [e];simpa [horizonInwardSign] using (show r/S.μ∈Ioo 0 Real.pi from ⟨A,B⟩)
  · rw [e];simp [horizonInwardSign,Real.pi_pos.ne',neg_div]
    constructor <;> linarith

theorem physical_closed {s t:ℝ}(hs:s∈Icc 0 Real.pi)(ht:t∈Ioo 0 F.δ)
    (hx:x=0∨x=Real.pi):F.physical (s,t)∈closedOrbitRect2:=by
  have ht':t∈Ioo (-F.δ) F.δ:=⟨(neg_lt_zero.mpr F.δ_pos).trans ht.1,ht.2⟩
  refine ⟨Ioo_subset_Icc_self (F.physical_inward hs ht hx),?_⟩
  change graphCharY F.X (s,t)∈Icc 0 Real.pi
  rcases eq_or_lt_of_le hs.1 with e|e
  · rw [←e,(F.edge t ht').1]; exact ⟨le_rfl,Real.pi_pos.le⟩
  rcases eq_or_lt_of_le hs.2 with e'|e'
  · rw [e',(F.edge t ht').2];exact ⟨Real.pi_pos.le,le_rfl⟩
  exact Ioo_subset_Icc_self (F.polar_interior (show (s,t)∈Ioo 0 Real.pi×ˢIoo (-F.δ) F.δ from ⟨⟨e,e'⟩,ht'⟩))

theorem characteristicDensity_continuousOn {t:ℝ}(ht:t∈Ioo (-F.δ) F.δ):
    ContinuousOn (fun s=>F.characteristicDensity (s,t)) (Icc 0 Real.pi):=by
  intro s hs
  have hw:(s,t)∈graphProjectionDomain F.δ:=⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,ht⟩
  have h:ContDiffAt ℝ ∞ (fun y:ℝ=>(y,t)) s:=contDiffAt_id.prodMk contDiffAt_const
  exact ((F.characteristicDensity_regular (F.source_sub hw)).comp s h).continuousAt.continuousWithinAt

theorem characteristicDensity_axis_zero {t:ℝ}(ht:t∈Ioo (-F.δ) F.δ):
    F.characteristicDensity (0,t)=0∧F.characteristicDensity (Real.pi,t)=0:=by
  have e:=F.edge t ht
  constructor
  · unfold characteristicDensity meridianDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
    change Real.sin (graphCharY F.X (0,t))*_ * _ * _ * _=0
    rw [e.1,Real.sin_zero];ring
  · unfold characteristicDensity meridianDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
    change Real.sin (graphCharY F.X (Real.pi,t))*_ * _ * _ * _=0
    rw [e.2,Real.sin_pi];ring

theorem actual_area_minimum_lower (W:GlobalTwist S)(hx:minimumHorizon S x)
    {t:ℝ}(ht:t∈Ioo 0 F.δ):
    (∫ s in (0:ℝ)..Real.pi,F.characteristicDensity (s,0))≤
      ∫ s in (0:ℝ)..Real.pi,F.characteristicDensity (s,t) := by
  let C:=comparisonFields S W
  let D:=closedOrbitRect2
  have cv:Convex ℝ D:=(convex_Icc _ _).prod (convex_Icc _ _)
  have cp:IsCompact D:=isCompact_Icc.prod isCompact_Icc
  have eq:completionDensity C=meridianDensity S:=rfl
  have WC:ContinuousOn (completionDensity C) D:=by rw [eq];exact (meridianDensity_smooth S).continuous.continuousOn
  obtain ⟨Dnative,every⟩:=NativeCircular.native_comparison_points S
  have L:=optical_meridian_separation S.μ_pos
    (comparisonFields_solve S W) (comparisonFields_shift S W) every
    S.u₀_smooth S.v₀_smooth S.a_smooth (fun _=>rfl) (fun _=>rfl) rfl
    S.quotient_pos S.u₀_reflected S.v₀_reflected S.a_reflected
  let γ:=fun s:ℝ=>F.physical (Real.pi*s,t)
  have gy(s:ℝ)(hs:s∈Icc (0:ℝ) 1):Real.pi*s∈Icc 0 Real.pi:=by
    exact ⟨mul_nonneg Real.pi_pos.le hs.1,by simpa using mul_le_mul_of_nonneg_left hs.2 Real.pi_pos.le⟩
  have hT:t∈Ioo (-F.δ) F.δ:=⟨(neg_lt_zero.mpr F.δ_pos).trans ht.1,ht.2⟩
  have w(s:ℝ)(hs:s∈Icc (0:ℝ) 1):(Real.pi*s,t)∈graphProjectionDomain F.δ:=
    ⟨⟨by linarith [(gy s hs).1],by linarith [(gy s hs).2]⟩,hT⟩
  have γD:MapsTo γ (Icc 0 1) D:=fun s hs=>F.physical_closed (gy s hs) ht hx.1
  have reg:∀s∈Icc (0:ℝ) 1,ContDiffAt ℝ 1 γ s:=by
    intro s hs
    have h:ContDiffAt ℝ ∞ (fun r:ℝ=>(Real.pi*r,t)) s:=
      (contDiffAt_const.mul contDiffAt_id).prodMk contDiffAt_const
    have R:ContDiffAt ℝ ∞ γ s:=by
      change ContDiffAt ℝ ∞ (F.physical ∘ (fun r:ℝ=>(Real.pi*r,t))) s
      exact (F.physical_regular (F.source_sub (w s hs))).comp s h
    exact R.of_le (by simp)
  have γd(s:ℝ)(hs:s∈Icc (0:ℝ) 1):
      HasDerivAt γ (Real.pi•planeD 0 F.physical (Real.pi*s,t)) s:=by
    have h1:HasDerivAt (fun r:ℝ=>Real.pi*r) Real.pi s:=by
      simpa only [id_eq,mul_one] using (hasDerivAt_id s).const_mul Real.pi
    exact (planeD_space_section ((F.physical_regular (F.source_sub (w s hs))).differentiableAt (by simp))).scomp s h1
  have speed(s:ℝ)(hs:s∈Icc (0:ℝ) 1):
      areaSpeed S.μ C (γ s) (deriv γ s)=Real.pi*F.characteristicDensity (Real.pi*s,t):=by
    rw [(γd s hs).deriv,areaSpeed_smul S.μ C _ _ Real.pi_pos.le]
    rw [F.physical_characteristic_density W (w s hs) (γD hs)]
  have A:areaArcLength S.μ C γ=ENNReal.ofReal (∫ y in (0:ℝ)..Real.pi,F.characteristicDensity (y,t)):=by
    have J:(∫ s in (0:ℝ)..1,areaSpeed S.μ C (γ s) (deriv γ s)) =
        ∫s in (0:ℝ)..1,Real.pi*F.characteristicDensity (Real.pi*s,t):=
      intervalIntegral.integral_congr (fun s hs=>speed s (by simpa [uIcc_of_le (zero_le_one: (0:ℝ)≤1)] using hs))
    rw [areaArcLength_eq_integral S.μ C WC reg γD,J,intervalIntegral.integral_const_mul]
    congr 1
    have H:=intervalIntegral.smul_integral_comp_mul_left
      (a:=0) (b:=1) (fun y=>F.characteristicDensity (y,t)) Real.pi
    simpa only [mul_zero,mul_one,smul_eq_mul] using H
  have aD:((0,0):OrbitPlane)∈D:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩
  have bD:((0,Real.pi):OrbitPlane)∈D:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨Real.pi_pos.le,le_rfl⟩⟩
  have g0:=γD (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  have g1:=γD (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  have e0:(γ 0).2=0:=by change graphCharY F.X (Real.pi*0,t)=0;rw [mul_zero];exact (F.edge t hT).1
  have e1:(γ 1).2=Real.pi:=by change graphCharY F.X (Real.pi*1,t)=Real.pi;rw [mul_one];exact (F.edge t hT).2
  have z0:finiteAreaDistance S.μ C D (0,0) (γ 0)=0:=
    collapsed_axis_zero aD g0 rfl e0
      (fun q _ hq=>by change S.V q=0; simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,hq])
  have z1:finiteAreaDistance S.μ C D (γ 1) (0,Real.pi)=0:=
    collapsed_axis_zero g1 bD e1 rfl
      (fun q _ hq=>by change S.V q=0; simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,hq])
  have n:0≤∫ y in (0:ℝ)..Real.pi,F.characteristicDensity (y,t):=by
    apply intervalIntegral.integral_nonneg Real.pi_pos.le
    intro y hy
    have hW:(y,t)∈graphProjectionDomain F.δ:=⟨⟨by linarith [hy.1],by linarith [hy.2]⟩,hT⟩
    rw [←F.physical_characteristic_density W hW (F.physical_closed hy ht hx.1)]
    exact areaSpeed_nonneg _ _ _ _
  have hlen:=areaDistance_le (HasAreaChain.arc (μ:=S.μ) (F:=C) γ reg γD)
  rw [A] at hlen
  have dlen:finiteAreaDistance S.μ C D (γ 0) (γ 1)≤
      ∫y in (0:ℝ)..Real.pi,F.characteristicDensity (y,t):=by
    simpa only [finiteAreaDistance, ENNReal.toReal_ofReal n] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen
  have tri1:=finiteAreaDistance_triangle (μ:=S.μ) cv cp WC aD g0 bD
  have tri2:=finiteAreaDistance_triangle (μ:=S.μ) cv cp WC g0 g1 bD
  rw [z0,zero_add] at tri1
  rw [z1,add_zero] at tri2
  have H:=L.trans (tri1.trans (tri2.trans dlen))
  rw [eq] at H
  have e:min S.horizonAreaLeft S.horizonAreaRight =
      2*Real.pi * min (∫ y in (0:ℝ)..Real.pi,meridianDensity S (0,y))
        (∫ y in (0:ℝ)..Real.pi,meridianDensity S (Real.pi,y)) := by
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.horizonAreaLeft
      TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.horizonAreaRight meridianDensity
    let a:=∫ y in (0:ℝ)..Real.pi,S.V (0,y)*Real.exp (S.a (0,y))
    let b:=∫ y in (0:ℝ)..Real.pi,S.V (Real.pi,y)*Real.exp (S.a (Real.pi,y))
    change min (2*Real.pi*a) (2*Real.pi*b)=2*Real.pi*min a b
    rcases le_total a b with h|h
    · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h (by positivity))]
    · rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_left h (by positivity))]
  have e' := hx.2.trans e
  have e'' := (mul_left_cancel₀ (show 2*Real.pi≠0 by positivity) e')
  have I:(∫ s in (0:ℝ)..Real.pi,F.characteristicDensity (s,0))=
      ∫ s in (0:ℝ)..Real.pi,meridianDensity S (x,s):=by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le Real.pi_pos.le] at hs
    exact F.initial_characteristic_density ⟨by linarith [hs.1],by linarith [hs.2]⟩
  rw [I,e'']
  exact H

end MarginalHorizonGraph
end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
