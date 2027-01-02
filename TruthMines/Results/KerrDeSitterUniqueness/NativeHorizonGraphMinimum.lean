/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.HorizonGraphVariation
public import TruthMines.Results.KerrDeSitterUniqueness.NativeComparisonPoint
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalMeridianSeparation
import Mathlib.Tactic

/-! # The actual graph area and the collapsed-axis distance

The earlier optical meridian separation theorem applies to the
literal circular metric. Every smooth graph staying in the physical
rectangle gives a legitimate chain between the collapsed axes, so its
actual graph area is bounded below by the smaller genuine horizon area.
This is the minimality inequality used in the horizon stability argument. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Interval Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
namespace TruthMines.Results.KerrDeSitterUniqueness

private theorem meridianDensity_nonneg (S:Space) {p:OrbitPlane} (hp:p∈closedOrbitRect2):
    0≤meridianDensity S p := by
  unfold meridianDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  exact mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2)
    (vProfile_pos S p).le) (Real.exp_nonneg _)

theorem graphArea_ge_min_horizons (S:Space) (x t:ℝ) {d:ℝ→ℝ}
    (hd:ContDiff ℝ ∞ d)
    (hin:∀y∈Icc (0:ℝ) Real.pi,x+t*d y/S.μ∈Icc 0 Real.pi):
    min S.horizonAreaLeft S.horizonAreaRight ≤ graphArea S x d t:=by
  obtain ⟨T⟩:=globalTwist_exists S
  let F:=comparisonFields S T
  let D:=closedOrbitRect2
  have cv:Convex ℝ D:=(convex_Icc _ _).prod (convex_Icc _ _)
  have cp:IsCompact D:=isCompact_Icc.prod isCompact_Icc
  have eq:completionDensity F=meridianDensity S:=rfl
  have WC:ContinuousOn (completionDensity F) D:=by rw [eq];exact (meridianDensity_smooth S).continuous.continuousOn
  obtain ⟨Dnative,every⟩:=NativeCircular.native_comparison_points S
  have L:=optical_meridian_separation S.μ_pos
    (comparisonFields_solve S T) (comparisonFields_shift S T) every
    S.u₀_smooth S.v₀_smooth S.a_smooth (fun _=>rfl) (fun _=>rfl) rfl
    S.quotient_pos S.u₀_reflected S.v₀_reflected S.a_reflected
  let γ:=fun s:ℝ=>(x+t*d (Real.pi*s)/S.μ,Real.pi*s)
  have γs:ContDiff ℝ ∞ γ:=by
    have H:ContDiff ℝ ∞ (fun s:ℝ=>Real.pi*s):=contDiff_const.mul contDiff_id
    exact (contDiff_const.add ((contDiff_const.mul (hd.comp H)).div_const _)).prodMk H
  have gy(s:ℝ)(hs:s∈Icc (0:ℝ) 1):Real.pi*s∈Icc 0 Real.pi:=by
    exact ⟨mul_nonneg Real.pi_pos.le hs.1,by simpa using mul_le_mul_of_nonneg_left hs.2 Real.pi_pos.le⟩
  have γD:MapsTo γ (Icc 0 1) D:=fun s hs=>⟨hin _ (gy s hs),gy s hs⟩
  have reg:∀s∈Icc (0:ℝ) 1,ContDiffAt ℝ 1 γ s:=
    fun s _=>γs.contDiffAt.of_le (by simp)
  have γd(s:ℝ):HasDerivAt γ (t*(deriv d (Real.pi*s)*Real.pi)/S.μ,Real.pi) s:=by
    have h1:HasDerivAt (fun r:ℝ=>Real.pi*r) Real.pi s:=by
      simpa only [id_eq,mul_one] using (hasDerivAt_id s).const_mul Real.pi
    have h2:HasDerivAt (fun r:ℝ=>d (Real.pi*r)) (deriv d (Real.pi*s)*Real.pi) s:=
      ((hd.differentiable (by simp) (Real.pi*s)).hasDerivAt).comp s h1
    exact (((h2.const_mul t).div_const S.μ).const_add x).prodMk h1
  have speed(s:ℝ)(hs:s∈Icc (0:ℝ) 1):
      areaSpeed S.μ F (γ s) (deriv γ s)=Real.pi*graphKernel S x d (t,Real.pi*s):=by
    rw [(γd s).deriv]
    unfold areaSpeed
    rw [eq,abs_of_nonneg (meridianDensity_nonneg S (γD hs))]
    dsimp [γ,graphKernel]
    have E:S.μ*(t*(deriv d (Real.pi*s)*Real.pi)/S.μ)=Real.pi*(t*deriv d (Real.pi*s)):=by
      field_simp [S.μ_pos.ne']
    rw [E,show (Real.pi*(t*deriv d (Real.pi*s)))^2+Real.pi^2=
      Real.pi^2*(1+t^2*(deriv d (Real.pi*s))^2) by ring,
      Real.sqrt_mul (sq_nonneg Real.pi),Real.sqrt_sq Real.pi_pos.le]
    ring
  have A:areaArcLength S.μ F γ=ENNReal.ofReal (∫ y in (0:ℝ)..Real.pi,graphKernel S x d (t,y)):=by
    have J:(∫ s in (0:ℝ)..1,areaSpeed S.μ F (γ s) (deriv γ s)) =
        ∫s in (0:ℝ)..1,Real.pi*graphKernel S x d (t,Real.pi*s):=
      intervalIntegral.integral_congr (fun s hs=>speed s (by simpa [uIcc_of_le (zero_le_one: (0:ℝ)≤1)] using hs))
    rw [areaArcLength_eq_integral S.μ F WC reg γD,J,intervalIntegral.integral_const_mul]
    congr 1
    have H:=intervalIntegral.smul_integral_comp_mul_left
      (a:=0) (b:=1) (fun y=>graphKernel S x d (t,y)) Real.pi
    simpa only [mul_zero,mul_one,smul_eq_mul] using H
  have aD:((0,0):OrbitPlane)∈D:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩
  have bD:((0,Real.pi):OrbitPlane)∈D:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨Real.pi_pos.le,le_rfl⟩⟩
  have g0:=γD (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  have g1:=γD (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  have z0:finiteAreaDistance S.μ F D (0,0) (γ 0)=0:=
    collapsed_axis_zero aD g0 rfl (by simp [γ])
      (fun q _ hq=>by change S.V q=0; simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,hq])
  have z1:finiteAreaDistance S.μ F D (γ 1) (0,Real.pi)=0:=
    collapsed_axis_zero g1 bD (by simp [γ]) rfl
      (fun q _ hq=>by change S.V q=0; simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,hq])
  have n:0≤∫ y in (0:ℝ)..Real.pi,graphKernel S x d (t,y):=by
    apply intervalIntegral.integral_nonneg Real.pi_pos.le
    intro y hy
    exact mul_nonneg (meridianDensity_nonneg S ⟨hin y hy,hy⟩) (Real.sqrt_nonneg _)
  have hlen:=areaDistance_le (HasAreaChain.arc (μ:=S.μ) (F:=F) γ reg γD)
  rw [A] at hlen
  have dlen:finiteAreaDistance S.μ F D (γ 0) (γ 1)≤
      ∫y in (0:ℝ)..Real.pi,graphKernel S x d (t,y):=by
    simpa only [finiteAreaDistance, ENNReal.toReal_ofReal n] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen
  have tri1:=finiteAreaDistance_triangle (μ:=S.μ) cv cp WC aD g0 bD
  have tri2:=finiteAreaDistance_triangle (μ:=S.μ) cv cp WC g0 g1 bD
  rw [z0,zero_add] at tri1
  rw [z1,add_zero] at tri2
  have H:=L.trans (tri1.trans (tri2.trans dlen))
  rw [eq] at H
  unfold graphArea
  have e: min S.horizonAreaLeft S.horizonAreaRight =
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
  rw [e]
  exact mul_le_mul_of_nonneg_left H (by positivity)

end TruthMines.Results.KerrDeSitterUniqueness
