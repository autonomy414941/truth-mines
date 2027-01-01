/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonGraphMinimum
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAreaOpticalTensor
import Mathlib.Tactic

/-! # Exact native distance between the collapsed polar rods

Use the already proved optical meridian separation lower bound and
the actual vertical competitor curves, including the collapsed-axis
identifications. This is the distance equality required by EF1,
not any new geodesic regularity hypothesis.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped ContDiff Interval Topology ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

/-- A change of the twist representative does not change the area
length metric when the actual completion density is unchanged. -/
private theorem areaChain_of_same_density {μ:ℝ}{F G:Fields}{D:Set OrbitPlane}
    (hFG:completionDensity F=completionDensity G) {p q:OrbitPlane}{l:ℝ≥0∞}
    (h:HasAreaChain μ F D p q l):HasAreaChain μ G D p q l := by
  induction h with
  | stationary hp => exact .stationary hp
  | arc γ reg img =>
    have H:=HasAreaChain.arc (μ:=μ) (F:=G) γ reg img
    have E:areaArcLength μ F γ=areaArcLength μ G γ:=by
      simp [areaArcLength,areaSpeed,hFG]
    rw [E]
    exact H
  | reverse h ih=>exact ih.reverse
  | join h k ih ik=>exact ih.join ik

private theorem areaDistance_of_same_density (μ:ℝ){F G:Fields}
    (hFG:completionDensity F=completionDensity G)(D:Set OrbitPlane)(p q:OrbitPlane):
    areaDistance μ F D p q=areaDistance μ G D p q := by
  unfold areaDistance
  apply le_antisymm
  · apply le_iInf
    intro l
    exact iInf_le (fun k:{l:ℝ≥0∞ // HasAreaChain μ F D p q l}=>k.val)
      ⟨l.val,areaChain_of_same_density hFG.symm l.property⟩
  · apply le_iInf
    intro l
    exact iInf_le (fun k:{l:ℝ≥0∞ // HasAreaChain μ G D p q l}=>k.val)
      ⟨l.val,areaChain_of_same_density hFG l.property⟩


theorem native_polar_distance_le_vertical (S:Space)(T:GlobalTwist S)
    {x:ℝ}(hx:x∈Icc (0:ℝ) Real.pi):
    finiteAreaDistance S.μ (nativeAreaFields S T) closedOrbitRect2 (0,0) (0,Real.pi)≤
      ∫y in (0:ℝ)..Real.pi,meridianDensity S (x,y):=by
  let F:=nativeAreaFields S T
  let D:=closedOrbitRect2
  have cv:Convex ℝ D:=(convex_Icc _ _).prod (convex_Icc _ _)
  have cp:IsCompact D:=isCompact_Icc.prod isCompact_Icc
  have eq:completionDensity F=meridianDensity S:=rfl
  have WC:ContinuousOn (completionDensity F) D:=by rw [eq];exact (meridianDensity_smooth S).continuous.continuousOn
  let γ:=fun t:ℝ=>(x,Real.pi*t)
  have γs:ContDiff ℝ ∞ γ:=contDiff_const.prodMk (contDiff_const.mul contDiff_id)
  have gy(t:ℝ)(ht:t∈Icc (0:ℝ) 1):Real.pi*t∈Icc 0 Real.pi:=by
    exact ⟨mul_nonneg Real.pi_pos.le ht.1,by simpa using mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le⟩
  have γD:MapsTo γ (Icc 0 1) D:=fun t ht=>⟨hx,gy t ht⟩
  have reg:∀t∈Icc (0:ℝ) 1,ContDiffAt ℝ 1 γ t:=
    fun t _=>γs.contDiffAt.of_le (by simp)
  have γd(t:ℝ):HasDerivAt γ ((0,Real.pi):OrbitPlane) t:=by
    have h:HasDerivAt (fun z:ℝ=>Real.pi*z) Real.pi t:=by
      simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul Real.pi
    exact (hasDerivAt_const t x).prodMk h
  have hn(p:OrbitPlane)(hp:p∈D):0≤meridianDensity S p:=by
    unfold meridianDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
    exact mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2)
      (vProfile_pos S p).le) (Real.exp_nonneg _)
  have speed(t:ℝ)(ht:t∈Icc (0:ℝ) 1):
      areaSpeed S.μ F (γ t) (deriv γ t)=Real.pi*meridianDensity S (x,Real.pi*t):=by
    rw [(γd t).deriv]
    unfold areaSpeed
    rw [eq,abs_of_nonneg (hn (γ t) (γD ht))]
    simp [γ,Real.sqrt_sq Real.pi_pos.le,mul_comm]
  have A:areaArcLength S.μ F γ=ENNReal.ofReal (∫ y in (0:ℝ)..Real.pi,meridianDensity S (x,y)):=by
    have J:(∫ t in (0:ℝ)..1,areaSpeed S.μ F (γ t) (deriv γ t)) =
        ∫t in (0:ℝ)..1,Real.pi*meridianDensity S (x,Real.pi*t):=
      intervalIntegral.integral_congr (fun t ht=>speed t (by simpa [uIcc_of_le (zero_le_one: (0:ℝ)≤1)] using ht))
    rw [areaArcLength_eq_integral S.μ F WC reg γD,J,intervalIntegral.integral_const_mul]
    congr 1
    have H:=intervalIntegral.smul_integral_comp_mul_left
      (a:=0) (b:=1) (fun y=>meridianDensity S (x,y)) Real.pi
    simpa only [mul_zero,mul_one,smul_eq_mul] using H
  have aD:((0,0):OrbitPlane)∈D:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩
  have bD:((0,Real.pi):OrbitPlane)∈D:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨Real.pi_pos.le,le_rfl⟩⟩
  have g0:=γD (show (0:ℝ)∈Icc 0 1 by simp)
  have g1:=γD (show (1:ℝ)∈Icc 0 1 by simp)
  have z0:finiteAreaDistance S.μ F D (0,0) (γ 0)=0:=
    collapsed_axis_zero aD g0 rfl (by simp [γ])
      (fun q _ hq=>by change S.V q=0; simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,hq])
  have z1:finiteAreaDistance S.μ F D (γ 1) (0,Real.pi)=0:=
    collapsed_axis_zero g1 bD (by simp [γ]) rfl
      (fun q _ hq=>by change S.V q=0; simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,hq])
  have n:0≤∫y in (0:ℝ)..Real.pi,meridianDensity S (x,y):=
    intervalIntegral.integral_nonneg Real.pi_pos.le (fun y hy=>hn _ ⟨hx,hy⟩)
  have hlen:=areaDistance_le (HasAreaChain.arc (μ:=S.μ) (F:=F) γ reg γD)
  rw [A] at hlen
  have dlen:finiteAreaDistance S.μ F D (γ 0) (γ 1)≤
      ∫y in (0:ℝ)..Real.pi,meridianDensity S (x,y):=by
    simpa only [finiteAreaDistance, ENNReal.toReal_ofReal n] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen
  have tri1:=finiteAreaDistance_triangle (μ:=S.μ) cv cp WC aD g0 bD
  have tri2:=finiteAreaDistance_triangle (μ:=S.μ) cv cp WC g0 g1 bD
  rw [z0,zero_add] at tri1
  rw [z1,add_zero] at tri2
  exact tri1.trans (tri2.trans dlen)

/-- The exact collapsed north-south distance in every native space. -/
theorem native_polar_distance_eq_min_horizon (S:Space)(T:GlobalTwist S):
    finiteAreaDistance S.μ (nativeAreaFields S T) closedOrbitRect2 (0,0) (0,Real.pi)=
      min (∫y in (0:ℝ)..Real.pi,meridianDensity S (0,y))
        (∫y in (0:ℝ)..Real.pi,meridianDensity S (Real.pi,y)):=by
  apply le_antisymm
  · exact le_min (native_polar_distance_le_vertical S T ⟨le_rfl,Real.pi_pos.le⟩)
      (native_polar_distance_le_vertical S T ⟨Real.pi_pos.le,le_rfl⟩)
  · obtain ⟨Dnative,every⟩:=NativeCircular.native_comparison_points S
    have L:=optical_meridian_separation S.μ_pos
      (comparisonFields_solve S T) (comparisonFields_shift S T) every
      S.u₀_smooth S.v₀_smooth S.a_smooth (fun _=>rfl) (fun _=>rfl) rfl
      S.quotient_pos S.u₀_reflected S.v₀_reflected S.a_reflected
    have hd:completionDensity (comparisonFields S T)=completionDensity (nativeAreaFields S T):=rfl
    have he:=areaDistance_of_same_density S.μ hd closedOrbitRect2 (0,0) (0,Real.pi)
    change _≤(areaDistance S.μ (nativeAreaFields S T) closedOrbitRect2 (0,0) (0,Real.pi)).toReal
    rw [←he]
    exact L

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
end
