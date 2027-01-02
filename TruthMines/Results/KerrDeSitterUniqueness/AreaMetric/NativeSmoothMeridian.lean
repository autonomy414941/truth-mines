module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeAxisProfiles
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.GlobalSmoothMeridian
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AreaDistanceReflection
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AreaBridgeGeometry
import Mathlib.Tactic

/-! # A genuine smooth short minimizing meridian for reflected profiles

This theorem derives the full compact smooth path, including its
two non-corner endpoints and exact length, from the native signed
sine radius and genuine compact intrinsic distance. The prescribed
point is in the entire minimal locus. Both endpoints are proved
using the same actual axis graph after reflection of fields and
distance, so no endpoint regularity is inserted in advance. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))

theorem reflected_profile_positive {v:Plane→ℝ}
    (vp:∀p∈Dπ,0<v p)
    (vx0:∀x y,v (-x,y)=v (x,y))(vxπ:∀x y,v (2*Real.pi-x,y)=v (x,y))
    (vy0:∀x y,v (x,-y)=v (x,y))(vyπ:∀x y,v (x,2*Real.pi-y)=v (x,y))
    (p:Plane):0<v p := by
  obtain ⟨x,hx,X⟩:=reflected_fold (f:=fun x=>v (x,p.2)) (fun x=>vx0 x p.2) (fun x=>vxπ x p.2) p.1
  obtain ⟨y,hy,Y⟩:=reflected_fold (f:=fun y=>v (x,y)) (fun y=>vy0 x y) (fun y=>vyπ x y) p.2
  exact (by rw [←X,←Y];exact vp (x,y) ⟨hx,hy⟩)

theorem native_short_smooth_meridian {μ:ℝ}(hm:0<μ){F:Fields}{v a:Plane→ℝ}
    (vs:ContDiff ℝ ∞ v)(as:ContDiff ℝ ∞ a)
    (V:∀p:Plane,F.axial p=Real.sin p.2*v p)(A:F.conformal=a)
    (vp:∀p∈Dπ,0<v p)
    (vx0:∀x y,v (-x,y)=v (x,y))(ax0:∀x y,a (-x,y)=a (x,y))
    (vxπ:∀x y,v (2*Real.pi-x,y)=v (x,y))(axπ:∀x y,a (2*Real.pi-x,y)=a (x,y))
    (vy0:∀x y,v (x,-y)=v (x,y))(ay0:∀x y,a (x,-y)=a (x,y))
    (vyπ:∀x y,v (x,2*Real.pi-y)=v (x,y))(ayπ:∀x y,a (x,2*Real.pi-y)=a (x,y))
    (p:Dπ)(hp:p∈minimalLocus μ F Dπ (0,0) (0,Real.pi))
    (py:p.val.2∈Ioo 0 Real.pi)
    (short:finiteAreaDistance μ F Dπ (0,0) (0,Real.pi)<
      min (∫y in (0:ℝ)..Real.pi,completionDensity F (0,y))
          (∫y in (0:ℝ)..Real.pi,completionDensity F (Real.pi,y))):
    let L:=finiteAreaDistance μ F Dπ (0,0) (0,Real.pi)
    0<L∧∃β:ℝ→Plane, (∀t∈Icc 0 1,ContDiffAt ℝ ∞ β t)∧
      (β 0).2=0∧(β 1).2=Real.pi∧
      MapsTo β (Icc 0 1) (Ioo 0 Real.pi×ˢIcc 0 Real.pi)∧MapsTo β (Ioo 0 1) Ωπ∧
      (∀t∈Icc 0 1,deriv β t≠0)∧
      (deriv β 0).1=0∧0<(deriv β 0).2∧(deriv β 1).1=0∧0<(deriv β 1).2∧
      (∃t∈Ioo 0 1,β t=p.val)∧
      (∫t in (0:ℝ)..1,areaSpeed μ F (β t) (deriv β t))=L ∧
      ∃(γ:ℝ→Plane), (∀s∈Ioo 0 L,areaMetric μ F (γ s) (deriv γ s) (deriv γ s)=1)∧
        (∀t∈Ioo 0 1,β t=γ ((Real.sqrt L*Real.sin ((Real.pi/2)*t))^2))∧
        (∀s∈Ioo 0 L,ContDiffAt ℝ ∞ γ s)∧
        (∀s∈Ioo 0 L,HasDerivAt (deriv γ)
          (-(2*directional (deriv γ s) F.k (γ s))•deriv γ s+
            (μ^2*(deriv γ s).1^2+(deriv γ s).2^2)•
            (μ⁻¹^2*orbitD 0 F.k (γ s),orbitD 1 F.k (γ s))) s) := by
  dsimp only
  let L:=finiteAreaDistance μ F Dπ (0,0) (0,Real.pi)
  have pv:=reflected_profile_positive vp vx0 vxπ vy0 vyπ
  let K:=fun p:Plane=>v p*Real.exp (a p)
  have Ks:ContDiff ℝ ∞ K:=vs.mul as.exp
  have K0(p:Plane):0<K p:=mul_pos (pv p) (Real.exp_pos _)
  have hD:Convex ℝ Dπ:=(convex_Icc _ _).prod (convex_Icc _ _)
  have hK:IsCompact Dπ:=isCompact_Icc.prod isCompact_Icc
  have zeroD:((0,0):Plane)∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩
  have topD:((0,Real.pi):Plane)∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨Real.pi_pos.le,le_rfl⟩⟩
  obtain ⟨z,hz,minz⟩:=hK.exists_isMinOn ⟨_,zeroD⟩ Ks.continuous.continuousOn
  let C:ℝ:=(K z)⁻¹
  have C0:0<C:=inv_pos.mpr (K0 z)
  have WC:Continuous (completionDensity F):=by
    have E:(completionDensity F)=(fun p:Plane=>Real.sin p.2*K p):=by
      funext p
      rw [completionDensity,V,A];dsimp [K];ring
    rw [E];exact (Real.continuous_sin.comp continuous_snd).mul Ks.continuous
  have density(q:Plane)(hq:q∈Dπ):Real.sin q.2≤C*|completionDensity F q|:=by
    have s0:0≤Real.sin q.2:=Real.sin_nonneg_of_nonneg_of_le_pi hq.2.1 hq.2.2
    have E:completionDensity F q=Real.sin q.2*K q:=by rw [completionDensity,V,A];dsimp [K];ring
    rw [E,abs_of_nonneg (mul_nonneg s0 (K0 q).le)]
    have L:K z≤K q:=minz hq
    have U:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left L s0) C0.le
    have I:C*(Real.sin q.2*K z)=Real.sin q.2:=by dsimp [C];field_simp [(K0 z).ne']
    rwa [I] at U
  have pos(q:Plane)(hq:q.2∈Ioo (0:ℝ) Real.pi):0<F.axial q:=by
    rw [V];exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2) (pv q)
  let Ω:=(univ:Set ℝ)×ˢIoo (0:ℝ) Real.pi
  have FVs:ContDiff ℝ ∞ F.axial:=by
    have E:F.axial=(fun q:Plane=>Real.sin q.2*v q):=funext V
    rw [E];exact (Real.contDiff_sin.comp contDiff_snd).mul vs
  have kreg:ContDiffOn ℝ ∞ F.k Ω:=by
    have E:F.k=fun q:Plane=>a q+Real.log (F.axial q):=by funext q;change F.conformal q+_ =_;rw [A]
    rw [E]
    exact as.contDiffOn.add (FVs.contDiffOn.log (fun q hq=>(pos q hq.2).ne'))
  have left:∀x y:ℝ,y∈Ioo (0:ℝ) Real.pi→F.k (2*0-x,y)=F.k (x,y):=by
    intro x y _
    change F.conformal (2*0-x,y)+Real.log (F.axial (2*0-x,y))=
      F.conformal (x,y)+Real.log (F.axial (x,y))
    rw [A,V,V]
    simp [vx0,ax0]
  have right:∀x y:ℝ,y∈Ioo (0:ℝ) Real.pi→F.k (2*Real.pi-x,y)=F.k (x,y):=by
    intro x y _
    change F.conformal (2*Real.pi-x,y)+Real.log (F.axial (2*Real.pi-x,y))=
      F.conformal (x,y)+Real.log (F.axial (x,y))
    rw [A,V,V]
    simp [vxπ,axπ]
  have edge0(q:Plane)(hq:q∈Icc (0:ℝ) Real.pi×ˢ({0}:Set ℝ)):F.axial q=0:=by
    rw [V,show q.2=0 from hq.2,Real.sin_zero,zero_mul]
  have edgeπ(q:Plane)(hq:q∈Icc (0:ℝ) Real.pi×ˢ({Real.pi}:Set ℝ)):F.axial q=0:=by
    rw [V,show q.2=Real.pi from hq.2,Real.sin_pi,zero_mul]
  obtain ⟨L0,γ,gp,gimg,y0,yL,yc,inside,data,iso,jet⟩:=
    interior_minimal_bridge hm Real.pi_pos C0 WC density kreg (fun p hp=>pos p hp.2)
      edge0 edgeπ left right 0 0 ⟨le_rfl,Real.pi_pos.le⟩ ⟨le_rfl,Real.pi_pos.le⟩ p hp short
  have ylim:Tendsto (fun t=>(γ t).2) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have w:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 L:=
      inter_mem self_mem_nhdsWithin ((eventually_lt_nhds L0).filter_mono nhdsWithin_le_nhds)
    have win:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Icc 0 L:=Filter.Eventually.mono w (fun _ h=>Ioo_subset_Icc_self h)
    have H:Tendsto id (𝓝[>] (0:ℝ)) (𝓝[Icc 0 L] (0:ℝ)):=
      tendsto_nhdsWithin_iff.mpr ⟨continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds,win⟩
    simpa only [y0,Function.comp_id] using ((yc 0 ⟨le_rfl,L0.le⟩).tendsto.comp H)
  obtain ⟨x0,u0,B0,hx0,hu0,B0s,B0value,B0der,_,B0eq⟩:=
    native_lower_axis_endpoint hm L0 vs as V A vp vx0 ax0 vxπ axπ vy0 ay0
      (fun t ht=>(jet t ht).1) inside ylim (fun t ht=>(data t (Ioo_subset_Icc_self ht)).1)
      (fun t ht=>(jet t ht).2.1) (fun t ht=>(jet t ht).2.2)
  let γ':=fun t:ℝ=>verticalReflect Real.pi (γ (L-t))
  let F':=reflectedAreaFields Real.pi F
  let v':=fun q:Plane=>v (verticalReflect Real.pi q)
  let a':=fun q:Plane=>a (verticalReflect Real.pi q)
  have vs':ContDiff ℝ ∞ v':=vs.comp (verticalReflect_smooth _)
  have as':ContDiff ℝ ∞ a':=as.comp (verticalReflect_smooth _)
  have V'(q:Plane):F'.axial q=Real.sin q.2*v' q:=by
    change F.axial (verticalReflect Real.pi q)=_
    rw [V];simp [verticalReflect,v',Real.sin_pi_sub]
  have A':F'.conformal=a':=by funext p;change F.conformal (verticalReflect Real.pi p)=_;rw [A]
  have vp'(q:Plane)(hq:q∈Dπ):0<v' q:=vp _ ⟨hq.1,⟨sub_nonneg.mpr hq.2.2,sub_le_self _ hq.2.1⟩⟩
  have vx0':∀x y,v' (-x,y)=v' (x,y):=fun x y=>vx0 x (Real.pi-y)
  have ax0':∀x y,a' (-x,y)=a' (x,y):=fun x y=>ax0 x (Real.pi-y)
  have vxπ':∀x y,v' (2*Real.pi-x,y)=v' (x,y):=fun x y=>vxπ x (Real.pi-y)
  have axπ':∀x y,a' (2*Real.pi-x,y)=a' (x,y):=fun x y=>axπ x (Real.pi-y)
  have vy0':∀x y,v' (x,-y)=v' (x,y):=by
    intro x y;change v (x,Real.pi-(-y))=v (x,Real.pi-y)
    convert vyπ x (Real.pi-y) using 1 <;> ring
  have ay0':∀x y,a' (x,-y)=a' (x,y):=by
    intro x y;change a (x,Real.pi-(-y))=a (x,Real.pi-y)
    convert ayπ x (Real.pi-y) using 1 <;> ring
  have src(t:ℝ)(ht:t∈Ioo 0 L):L-t∈Ioo 0 L:=⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have inside':MapsTo γ' (Ioo 0 L) Ωπ:=by
    intro t ht
    have H:=inside (src t ht)
    exact ⟨H.1,⟨sub_pos.mpr H.2.2,sub_lt_self _ H.2.1⟩⟩
  have R:Tendsto (fun t:ℝ=>L-t) (𝓝[>] (0:ℝ)) (𝓝[Icc 0 L] L):=by
    have H:ContinuousAt (fun t:ℝ=>L-t) 0:=continuousAt_const.sub continuousAt_id
    have E:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 L:=
      inter_mem self_mem_nhdsWithin ((eventually_lt_nhds L0).filter_mono nhdsWithin_le_nhds)
    exact tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [sub_zero] using H.tendsto.mono_left nhdsWithin_le_nhds,
        E.mono (fun t ht=>Ioo_subset_Icc_self (src t ht))⟩
  have ylim':Tendsto (fun t=>(γ' t).2) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have Y:=((yc L ⟨L0.le,le_rfl⟩).tendsto.comp R)
    have YL:(γ L).2=Real.pi:=yL
    rw [YL] at Y
    have Z:Tendsto (fun t:ℝ=>Real.pi-(γ (L-t)).2) (𝓝[>] (0:ℝ)) (𝓝 (Real.pi-Real.pi)):=
      tendsto_const_nhds.sub Y
    simpa only [sub_self,γ',verticalReflect] using Z
  have distance'(t:ℝ)(ht:t∈Ioo 0 L):finiteAreaDistance μ F' Dπ (0,0) (γ' t)=t:=by
    have H:=reflected_rect_finiteDistance 0 Real.pi Real.pi μ Real.pi_pos.le F (0,Real.pi) (γ (L-t))
    change finiteAreaDistance μ F' Dπ (0,Real.pi-Real.pi) (γ' t)=_ at H
    rw [sub_self] at H
    rw [H]
    have sym:finiteAreaDistance μ F Dπ (0,Real.pi) (γ (L-t))=finiteAreaDistance μ F Dπ (γ (L-t)) (0,Real.pi):=by
      unfold finiteAreaDistance;rw [areaDistance_symm]
    rw [show finiteAreaDistance μ F (Icc (0:ℝ) Real.pi×ˢIcc 0 Real.pi) (0,Real.pi) (γ (L-t))=
      finiteAreaDistance μ F (Icc (0:ℝ) Real.pi×ˢIcc 0 Real.pi) (γ (L-t)) (0,Real.pi) from sym]
    rw [(data _ (Ioo_subset_Icc_self (src t ht))).2]
    change L-(L-t)=t
    ring
  have kd(t:ℝ)(ht:t∈Ioo 0 L):DifferentiableAt ℝ F.k (γ t):=
    (kreg.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _,(inside ht).2⟩)).differentiableAt (by simp)
  have jets:=reversed_reflected_geodesic (c:=Real.pi) (fun t ht=>(jet t ht).1) kd
    (fun t ht=>(jet t ht).2.1) (fun t ht=>(jet t ht).2.2)
  obtain ⟨x1,u1,B1',hx1,hu1,B1's,B1'value,B1'der,_,B1'eq⟩:=
    native_lower_axis_endpoint hm L0 vs' as' V' A' vp' vx0' ax0' vxπ' axπ' vy0' ay0'
      (fun t ht=>(jets t ht).1) inside' ylim' distance' (fun t ht=>(jets t ht).2.2.1)
      (fun t ht=>(jets t ht).2.2.2)
  let B1:=fun t:ℝ=>verticalReflect Real.pi (B1' t)
  have B1s:ContDiffAt ℝ ∞ B1 0:=(verticalReflect_smooth _).contDiffAt.comp 0 B1's
  have B1value:B1 0=(x1,Real.pi):=by dsimp [B1];rw [B1'value];simp [verticalReflect]
  have B1der:HasDerivAt B1 (0,-u1) 0:=
    (verticalReflect_deriv Real.pi (B1' 0)).comp_hasDerivAt 0 B1'der
  have B1eq:B1=ᶠ[𝓝[>] (0:ℝ)] fun t=>γ (L-t^2):=by
    filter_upwards [B1'eq] with t ht
    change verticalReflect Real.pi (γ (L-t^2))=B1' t at ht
    dsimp [B1]
    rw [←ht,verticalReflect_involutive]
  obtain ⟨β,bs,b0,b1,bimg,binner,bnz,dx0,dy0,dx1,dy1,cover,reparam,len⟩:=
    smooth_area_meridian L0 hu0 hu1 B0s B1s B0value B1value B0der B1der (Filter.EventuallyEq.symm B0eq) B1eq
      (fun t ht=>(jet t ht).1) (fun t ht=>(jet t ht).2.1) (fun t ht=>pos _ (inside ht).2)
      ⟨edge0 _ ⟨Ioo_subset_Icc_self hx0,rfl⟩,edgeπ _ ⟨Ioo_subset_Icc_self hx1,rfl⟩⟩ hx0 hx1 inside
  let tₚ:=finiteAreaDistance μ F Dπ (0,0) p.val
  have t0:0≤tₚ:=ENNReal.toReal_nonneg
  have tL:tₚ≤L:=by
    change tₚ+finiteAreaDistance μ F Dπ (0,Real.pi) p.val=L at hp
    have H:0≤finiteAreaDistance μ F Dπ (0,Real.pi) p.val:=ENNReal.toReal_nonneg
    linarith only [hp,H]
  have tint:tₚ∈Ioo 0 L:=by
    constructor
    · by_contra! h
      have z:tₚ=0:=le_antisymm h t0
      change γ tₚ=p.val at gp
      rw [z] at gp
      have E:=congrArg Prod.snd gp;rw [y0] at E
      linarith only [E,py.1]
    · by_contra! h
      have z:tₚ=L:=le_antisymm tL h
      change γ tₚ=p.val at gp
      rw [z] at gp
      have E:=congrArg Prod.snd gp
      rw [show (γ L).2=Real.pi from yL] at E
      linarith only [E,py.2]
  obtain ⟨t,ht,e⟩:=cover tₚ tint
  refine ⟨L0,β,bs,congrArg Prod.snd b0,congrArg Prod.snd b1,bimg,binner,bnz,dx0,dy0,dx1,dy1,⟨t,ht,e.trans gp⟩,len,
    γ,fun t ht=>(jet t ht).2.1,reparam,fun t ht=>(jet t ht).1,fun t ht=>(jet t ht).2.2⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
