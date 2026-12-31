module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.VoronoiTwistBound
import Mathlib.Tactic

/-! # Global fourth-order twist control on the two actual nearest-axis cells. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))

theorem native_twist_nearest_axis_bounds {μ Λ J m k:ℝ}{F:Fields}{shift u v a:Plane→ℝ}
    (hm:0<μ)(hΛ:0<Λ)(m0:0<m)(k0:0<k)
    (S:F.Solves μ Λ Ωπ)
    (us:ContDiff ℝ ∞ u)(vs:ContDiff ℝ ∞ v)(as:ContDiff ℝ ∞ a)
    (ys:ContDiff ℝ ∞ F.twist)(ss:ContDiff ℝ ∞ shift)
    (U:∀q:Plane,F.lapse q=Real.sin q.1*u q)(V:∀q:Plane,F.axial q=Real.sin q.2*v q)(AA:F.conformal=a)
    (up:∀q:Plane,0<u q)(vp:∀q:Plane,0<v q)
    (sx0:∀x y,shift (-x,y)=shift (x,y))(sxπ:∀x y,shift (2*Real.pi-x,y)=shift (x,y))
    (twist:F.IsShift μ shift Ωπ)
    (Yaxis:∀x∈Icc 0 Real.pi,F.twist (x,0)= -4*J∧F.twist (x,Real.pi)=4*J)
    (area:m≤finiteAreaDistance μ F Dπ (0,0) (0,Real.pi))
    (Vl:∀q∈Ωπ,k*nearestRodDistance μ F q≤F.axial q):
    let B:=8*|J|/(k*(m/2))^4
    (∀q∈Dπ,|F.twist q|≤4*|J|) ∧
    ∀q∈Dπ,q.2∈Ioo 0 Real.pi→
      (lowerRodDistance μ F q≤upperRodDistance μ F q→|normalizedTwist F (-4*J) (-4) q|≤B)∧
      (upperRodDistance μ F q≤lowerRodDistance μ F q→|normalizedTwist F (4*J) (-4) q|≤B) := by
  let dl:=lowerRodDistance μ F
  let du:=upperRodDistance μ F
  let B:=8*|J|/(k*(m/2))^4
  have Vreg:ContDiff ℝ ∞ F.axial:=by rw [funext V];exact (Real.contDiff_sin.comp contDiff_snd).mul vs
  have Areg:ContDiff ℝ ∞ F.conformal:=by rw [AA];exact as
  have hF:Continuous (completionDensity F):=Vreg.continuous.mul (Real.continuous_exp.comp Areg.continuous)
  have cv:Convex ℝ Dπ:=(convex_Icc _ _).prod (convex_Icc _ _)
  have cp:IsCompact Dπ:=isCompact_Icc.prod isCompact_Icc
  have aD:((0,0):Plane)∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩
  have bD:((0,Real.pi):Plane)∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨Real.pi_pos.le,le_rfl⟩⟩
  have lc:ContinuousOn dl Dπ:=continuous_finiteAreaDistance cv cp hF.continuousOn aD
  have uc:ContinuousOn du Dπ:=continuous_finiteAreaDistance cv cp hF.continuousOn bD
  have sum(z:Plane)(hz:z∈Dπ):m≤dl z+du z:=by
    have H:=finiteAreaDistance_triangle (μ:=μ) cv cp hF.continuousOn aD hz bD
    rw [rod_distance_symmetric μ F z (0,Real.pi)] at H
    exact area.trans H
  have lzero(z:Plane)(hz:z∈Dπ)(hy:z.2=0):dl z=0:=
    axis_collapse aD hz rfl hy (fun q _ hy=>by rw [V,hy,Real.sin_zero,zero_mul])
  have uzero(z:Plane)(hz:z∈Dπ)(hy:z.2=Real.pi):du z=0:=
    axis_collapse bD hz rfl hy (fun q _ hy=>by rw [V,hy,Real.sin_pi,zero_mul])
  have lside(z:Plane)(hz:z∈Dπ)(h:dl z≤du z):z.2<Real.pi:=by
    rcases lt_or_eq_of_le hz.2.2 with lt|eq
    · exact lt
    · have H:=sum z hz
      have E:=uzero z hz eq
      linarith only [H,E,h,m0]
  have uside(z:Plane)(hz:z∈Dπ)(h:du z≤dl z):0<z.2:=by
    rcases eq_or_lt_of_le hz.2.1 with eq|lt
    · have H:=sum z hz
      have E:=lzero z hz eq.symm
      linarith only [H,E,h,m0]
    · exact lt
  have eqY(z:Plane)(hz:z∈Dπ)(h:dl z=du z):z.2∈Ioo 0 Real.pi:=
    ⟨uside z hz h.ge,lside z hz h.le⟩
  have OD:Ωπ⊆Dπ:=fun q hq=>⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩
  have cl:closure Ωπ=Dπ:=by
    change closure (Ioo (0:ℝ) Real.pi×ˢIoo 0 Real.pi)=Icc 0 Real.pi×ˢIcc 0 Real.pi
    simp only [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  have nearC:=nearestRodDistance_continuous μ F hF.continuousOn
  have Vl'(z:Plane)(hz:z∈Dπ):k*nearestRodDistance μ F z≤F.axial z:=by
    letI:NeBot (𝓝[Ωπ] z):=mem_closure_iff_nhdsWithin_neBot.mp (by rw [cl];exact hz)
    have Lcont:ContinuousOn (fun q=>k*nearestRodDistance μ F q) Dπ:=continuousOn_const.mul nearC
    have L:= (Lcont z hz).tendsto.mono_left (nhdsWithin_mono z OD)
    have R: Tendsto F.axial (𝓝[Ωπ] z) (𝓝 (F.axial z)):=
      Vreg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto L R ((show ∀ᶠ p in 𝓝[Ωπ] z,p∈Ωπ from self_mem_nhdsWithin).mono Vl)
  have range:=native_twist_range S us vs ys U V (fun z _=>up z) (fun z _=>vp z) Yaxis
  have Yl(z:Plane)(hz:z∈Dπ):|F.twist z-(-4*J)|≤8*|J|:=by
    have H:=abs_sub_le (F.twist z) 0 (-4*J)
    rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_neg,abs_of_nonneg (by norm_num:(0:ℝ)≤4)] at H
    linarith only [H,range z hz]
  have Yu(z:Plane)(hz:z∈Dπ):|F.twist z-4*J|≤8*|J|:=by
    have H:=abs_sub_le (F.twist z) 0 (4*J)
    rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤4)] at H
    linarith only [H,range z hz]
  obtain ⟨Q₀,Q₁,Q₀s,Q₁s,QId⟩:=native_axis_twist_extensions hm.ne' us vs ys ss U V up vp sx0 sxπ twist
    (fun x hx=>(Yaxis x hx).1) (fun x hx=>(Yaxis x hx).2)
  have L:=voronoi_twist_fourth_bound hΛ m0 k0 (by positivity:0≤8*|J|) S us vs U V (fun z _=>vp z)
    lc uc sum eqY Vl' Yl (fun z hz h=>Q₀s z hz (lside z hz h)) (fun z hz h=>(QId z hz h).1)
  have R:=voronoi_twist_fourth_bound hΛ m0 k0 (by positivity:0≤8*|J|) S us vs U V (fun z _=>vp z)
    uc lc (fun z hz=>by rw [add_comm];exact sum z hz) (fun z hz e=>eqY z hz e.symm)
    (fun z hz=>by rw [min_comm];exact Vl' z hz) Yu
    (fun z hz h=>Q₁s z hz (uside z hz h)) (fun z hz h=>(QId z hz h).2)
  have equal(z:Plane)(hz:z∈Dπ)(h:dl z=du z){c₀:ℝ}(Y:|F.twist z-c₀|≤8*|J|):
      |normalizedTwist F c₀ (-4) z|≤B:=by
    have hy:=eqY z hz h
    have V0:0<F.axial z:=by rw [V];exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vp z)
    have e:normalizedTwist F c₀ (-4) z=(F.twist z-c₀)/(F.axial z)^4:=by
      simpa only [Nat.cast_ofNat] using normalizedTwist_eq_div F c₀ 4 V0
    have H:=sum z hz
    have b:k*(m/2)≤F.axial z:=(mul_le_mul_of_nonneg_left (show m/2≤min (dl z) (du z) by rw [h,min_self];linarith only [H,h]) k0.le).trans (Vl' z hz)
    rw [e,abs_div,abs_of_nonneg (pow_nonneg V0.le _)]
    exact (div_le_div_of_nonneg_right Y (pow_nonneg V0.le _)).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos (mul_pos k0 (half_pos m0)) 4)
        (pow_le_pow_left₀ (mul_pos k0 (half_pos m0)).le b 4))
  refine ⟨range,?_⟩
  intro z hz hy
  constructor
  · intro h
    rcases lt_or_eq_of_le h with lt|eq
    · rw [←(QId z hz hy).1];exact L z hz lt
    · exact equal z hz eq (Yl z hz)
  · intro h
    rcases lt_or_eq_of_le h with lt|eq
    · rw [←(QId z hz hy).2];exact R z hz lt
    · exact equal z hz eq.symm (Yu z hz)

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
