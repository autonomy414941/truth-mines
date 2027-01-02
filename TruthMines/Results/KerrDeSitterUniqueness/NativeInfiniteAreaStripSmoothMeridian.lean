/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripPoleGraph
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.GlobalSmoothMeridian
import all TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.GlobalSmoothMeridian
import Mathlib.Tactic

/-! The genuine infinite-strip isometry, with its two actual signed
pole graphs, lies in a finite longitudinal box and has a globally
smooth regular meridian parametrization of exactly the same length.
No geometric splitting or filled sphere construction is asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

/-- From the actual finite longitudinal limits at both ends and
continuity in the middle, obtain one strict finite box for the entire
original distance parametrization. -/
private theorem finite_meridian_longitudinal_box {D:ℝ}(hD:0<D)
    {γ:ℝ→OrbitPlane}{x₀ x₁:ℝ}
    (lim₀:Tendsto (fun t=>(γ t).1) (𝓝[>] (0:ℝ)) (𝓝 x₀))
    (lim₁:Tendsto (fun t=>(γ (D-t)).1) (𝓝[>] (0:ℝ)) (𝓝 x₁))
    (hγ:ContinuousOn γ (Ioo 0 D)) :
    ∃R>0,x₀∈Ioo (-R) R∧x₁∈Ioo (-R) R∧
      ∀t∈Ioo 0 D,(γ t).1∈Ioo (-R) R:=by
  obtain ⟨ε₀,e₀,H₀⟩:=right_event_interval
    (lim₀.eventually (ball_mem_nhds x₀ (show (0:ℝ)<1 by norm_num)))
  obtain ⟨ε₁,e₁,H₁⟩:=right_event_interval
    (lim₁.eventually (ball_mem_nhds x₁ (show (0:ℝ)<1 by norm_num)))
  let δ:=min (D/4) (min (ε₀/2) (ε₁/2))
  have δ0:0<δ:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδD:δ≤D/4:=min_le_left _ _
  have hδε₀:δ≤ε₀/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hδε₁:δ≤ε₁/2:=(min_le_right _ _).trans (min_le_right _ _)
  have mid:Icc δ (D-δ)⊆Ioo 0 D:=fun t ht=>⟨δ0.trans_le ht.1,ht.2.trans_lt (sub_lt_self _ δ0)⟩
  obtain ⟨M,hM⟩:=isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_fst.comp_continuousOn hγ).mono mid)
  let R:=max (max (|x₀|+1) (|x₁|+1)) (|M|+1)+1
  have R0:0<R:=by
    have H:=le_max_right (max (|x₀|+1) (|x₁|+1)) (|M|+1)
    dsimp[R];linarith [abs_nonneg M]
  have Rx0:|x₀|+1<R:=by
    have H:|x₀|+1≤max (max (|x₀|+1) (|x₁|+1)) (|M|+1):=
      (le_max_left _ _).trans (le_max_left _ _)
    dsimp[R];linarith
  have Rx1:|x₁|+1<R:=by
    have H:|x₁|+1≤max (max (|x₀|+1) (|x₁|+1)) (|M|+1):=
      (le_max_right _ _).trans (le_max_left _ _)
    dsimp[R];linarith
  have RM:|M|+1<R:=by
    dsimp[R];linarith [le_max_right (max (|x₀|+1) (|x₁|+1)) (|M|+1)]
  refine ⟨R,R0,abs_lt.mp (by linarith),abs_lt.mp (by linarith),?_⟩
  intro t ht
  apply abs_lt.mp
  by_cases hn:t<δ
  · have T:=H₀ t ⟨ht.1,hn.trans_le (hδε₀.trans (by linarith))⟩
    rw [Real.dist_eq] at T
    have S:|(γ t).1|≤|(γ t).1-x₀|+|x₀|:=by
      simpa only [sub_add_cancel] using abs_add_le ((γ t).1-x₀) x₀
    linarith
  by_cases hs:D-δ<t
  · have T:=H₁ (D-t) ⟨sub_pos.mpr ht.2,by linarith⟩
    rw [Real.dist_eq,show D-(D-t)=t by ring] at T
    have S:|(γ t).1|≤|(γ t).1-x₁|+|x₁|:=by
      simpa only [sub_add_cancel] using abs_add_le ((γ t).1-x₁) x₁
    linarith
  · have T:=hM t ⟨le_of_not_gt hn,le_of_not_gt hs⟩
    rw [Real.norm_eq_abs] at T
    change |(γ t).1|≤M at T
    linarith [le_abs_self M]

/-- The actual global smooth meridian of the original infinite-strip
isometry. Both endpoint limits are derived, not assumed; the compact
finite box is selected only after these limits are available. The
parametrization covers precisely the true interior path and its two
pole germs, with unchanged total ordinary area length. -/
theorem infiniteAreaStrip_isometric_smooth_meridian {c C B D:ℝ}
    (hc:0<c)(hC:0<C)(hB:0≤B)(hD:0<D)
    (F:Fields)(A:OrbitPlane→ℝ)(As:ContDiff ℝ ∞ A)
    (even0:∀x y:ℝ,A (x,-y)=A (x,y))
    (evenπ:∀x y:ℝ,A (x,Real.pi-y)=A (x,Real.pi+y))
    (axisPos:∀x:ℝ,0<A (x,0)∧0<A (x,Real.pi))
    (hfactor:∀q∈infiniteAreaStrip,completionDensity F q=Real.sin q.2*A q)
    (hF:ContinuousOn (completionDensity F) infiniteAreaStrip)
    (hlo:∀q∈infiniteAreaStrip,c*Real.sin q.2≤completionDensity F q)
    (hhi:∀q∈infiniteAreaStrip,completionDensity F q≤C*Real.sin q.2)
    (hb:∀q∈(univ:Set ℝ)×ˢIoo 0 Real.pi,
      |orbitD 0 (completionDensity F) q|≤B*completionDensity F q)
    (hk:ContDiffOn ℝ ∞ F.k ((univ:Set ℝ)×ˢIoo 0 Real.pi))
    (γ:ℝ→OrbitPlane)(hγ:MapsTo γ (Ioo 0 D) ((univ:Set ℝ)×ˢIoo 0 Real.pi))
    (isom:∀s∈Ioo 0 D,∀t∈Ioo 0 D,
      finiteAreaDistance 1 F infiniteAreaStrip (γ s) (γ t)=|s-t|)
    (hTime:∀t∈Ioo 0 D,c*(1-Real.cos (γ t).2)≤t∧t≤C*(1-Real.cos (γ t).2)∧
      c*(1+Real.cos (γ t).2)≤D-t∧D-t≤C*(1+Real.cos (γ t).2)):
    ∃R>0,∃(x₀ x₁:ℝ)(β:ℝ→OrbitPlane),
      x₀∈Ioo (-R) R∧x₁∈Ioo (-R) R∧
      (∀t∈Icc 0 1,ContDiffAt ℝ ∞ β t)∧
      β 0=(x₀,0)∧β 1=(x₁,Real.pi)∧
      MapsTo β (Icc 0 1) (Ioo (-R) R×ˢIcc 0 Real.pi)∧
      MapsTo β (Ioo 0 1) (Ioo (-R) R×ˢIoo 0 Real.pi)∧
      (∀t∈Icc 0 1,deriv β t≠0)∧
      (deriv β 0).1=0∧0<(deriv β 0).2∧(deriv β 1).1=0∧0<(deriv β 1).2∧
      (∀s∈Ioo 0 D,∃t∈Ioo 0 1,β t=γ s)∧
      (∀t∈Ioo 0 1,β t=γ ((Real.sqrt D*Real.sin ((Real.pi/2)*t))^2))∧
      (∫t in (0:ℝ)..1,areaSpeed 1 F (β t) (deriv β t))=D :=by
  obtain ⟨⟨G₀⟩,⟨G₁⟩⟩:=infiniteAreaStrip_isometric_pole_graphs hc hC hB hD F A As
    even0 evenπ axisPos hfactor hF hlo hhi hb hk γ hγ isom hTime
  obtain ⟨B₁,B1s,B1,dB1,B1a⟩:=G₁.opposite_axis_square_root
  have H(t:ℝ)(ht:t∈Ioo 0 D):=infiniteAreaStrip_isometric_regular hc F hF hlo hk γ hγ isom ht
  have reg(t:ℝ)(ht:t∈Ioo 0 D):ContDiffAt ℝ ∞ γ t:=(H t ht).1
  have unit(t:ℝ)(ht:t∈Ioo 0 D):areaMetric 1 F (γ t) (deriv γ t) (deriv γ t)=1:=(H t ht).2.1
  have cont:ContinuousOn γ (Ioo 0 D):=fun t ht=>(reg t ht).continuousAt.continuousWithinAt
  obtain ⟨R,R0,x0,x1,box⟩:=finite_meridian_longitudinal_box hD G₀.x_lim G₁.x_lim cont
  have pos(t:ℝ)(ht:t∈Ioo 0 D):0<F.axial (γ t):=by
    have hq:=hγ ht
    exact pos_of_mul_pos_left
      ((mul_pos hc (Real.sin_pos_of_pos_of_lt_pi hq.2.1 hq.2.2)).trans_le
        (hlo _ ⟨hq.1,Ioo_subset_Icc_self hq.2⟩)) (Real.exp_pos _).le
  have axis0(x:ℝ):F.axial (x,0)=0:=by
    have E:=hfactor (x,0) ⟨mem_univ _,⟨le_rfl,Real.pi_pos.le⟩⟩
    rw [completionDensity,Real.sin_zero,zero_mul] at E
    exact (mul_eq_zero.mp E).resolve_right (Real.exp_pos _).ne'
  have axis1(x:ℝ):F.axial (x,Real.pi)=0:=by
    have E:=hfactor (x,Real.pi) ⟨mem_univ _,⟨Real.pi_pos.le,le_rfl⟩⟩
    rw [completionDensity,Real.sin_pi,zero_mul] at E
    exact (mul_eq_zero.mp E).resolve_right (Real.exp_pos _).ne'
  have image:MapsTo γ (Ioo 0 D) (Ioo (-R) R×ˢIoo 0 Real.pi):=
    fun t ht=>⟨box t ht,(hγ ht).2⟩
  have first:G₀.β=ᶠ[𝓝[>] (0:ℝ)] fun t=>γ (t^2):=Filter.Eventually.mono G₀.β_actual (fun _ ht=>ht.symm)
  have last:B₁=ᶠ[𝓝[>] (0:ℝ)] fun t=>γ (D-t^2):=Filter.Eventually.mono B1a (fun _ ht=>ht.symm)
  obtain ⟨β,hβ⟩:=smooth_area_meridian hD G₀.v_pos G₁.v_pos G₀.β_smooth B1s
    G₀.β_zero B1 G₀.β_deriv dB1 first last reg unit pos
    ⟨axis0 G₀.x₀,axis1 G₁.x₀⟩ x0 x1 image
  exact ⟨R,R0,G₀.x₀,G₁.x₀,β,x0,x1,hβ⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
end
