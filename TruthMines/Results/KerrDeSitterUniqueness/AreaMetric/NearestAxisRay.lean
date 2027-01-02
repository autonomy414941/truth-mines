module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeAxisProfiles
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeSmoothMeridian
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WavefrontTurning
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisLapseNormalization
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NearestAxisGeodesic
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AreaDistanceReflection
public import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic

/-! # A nearest-axis ray with genuine strut-free normalization.
The endpoint normalization is derived from the signed optical graph.
Reflection of a ray is only a coordinate change of the true area metric. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Optical Prolate
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))

/-- A minimizing ray from the nearest collapsed axis to a regular point.
The independent length parameter is the intrinsic completed distance. -/
structure NearestAxisRay (μ:ℝ)(F:Fields)(p:Plane) where
  curve : ℝ→Plane
  length_pos : 0<nearestRodDistance μ F p
  endpoint : curve (nearestRodDistance μ F p)=p
  continuous : ContinuousOn curve (Ioc 0 (nearestRodDistance μ F p))
  regular : ∀t∈Ioo 0 (nearestRodDistance μ F p),ContDiffAt ℝ ∞ curve t
  interior : MapsTo curve (Ioo 0 (nearestRodDistance μ F p)) Ωπ
  nearest : ∀t∈Ioo 0 (nearestRodDistance μ F p),nearestRodDistance μ F (curve t)=t
  unit : ∀t∈Ioo 0 (nearestRodDistance μ F p),areaMetric μ F (curve t) (deriv curve t) (deriv curve t)=1
  acceleration : ∀t∈Ioo 0 (nearestRodDistance μ F p),
    HasDerivAt (deriv curve) (conformalAcceleration μ F.k (curve t) (deriv curve t)) t
  minimizing : ∀ (s t:ℝ),s∈Ioo 0 (nearestRodDistance μ F p)→t∈Ioo 0 (nearestRodDistance μ F p)→
    s≤t→finiteAreaDistance μ F Dπ (curve s) (curve t)=t-s
  normalization : Tendsto (fun t:ℝ=>(F.axial (curve t))^2/(2*t)) (𝓝[>] (0:ℝ)) (𝓝 1)

theorem native_lower_nearest_ray {μ:ℝ}(hm:0<μ){F:Fields}{v a:Plane→ℝ}
    (vs:ContDiff ℝ ∞ v)(as:ContDiff ℝ ∞ a)
    (V:∀p:Plane,F.axial p=Real.sin p.2*v p)(A:F.conformal=a)
    (vp:∀p∈Dπ,0<v p)
    (vx0:∀x y,v (-x,y)=v (x,y))(ax0:∀x y,a (-x,y)=a (x,y))
    (vxπ:∀x y,v (2*Real.pi-x,y)=v (x,y))(axπ:∀x y,a (2*Real.pi-x,y)=a (x,y))
    (vy0:∀x y,v (x,-y)=v (x,y))(ay0:∀x y,a (x,-y)=a (x,y))
    (vyπ:∀x y,v (x,2*Real.pi-y)=v (x,y))
    (strut:∀x∈Ioo 0 Real.pi,v (x,0)=Real.exp (a (x,0)))
    {p:Plane}(hp:p∈Ωπ)(near:lowerRodDistance μ F p≤upperRodDistance μ F p):
    Nonempty (NearestAxisRay μ F p) := by
  have pv:=reflected_profile_positive vp vx0 vxπ vy0 vyπ
  let K:=fun q:Plane=>v q*Real.exp (a q)
  have Ks:ContDiff ℝ ∞ K:=vs.mul as.exp
  have K0(q:Plane):0<K q:=mul_pos (pv q) (Real.exp_pos _)
  have D0:((0,0):Plane)∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩
  obtain ⟨z,hz,minz⟩:=(isCompact_Icc.prod isCompact_Icc : IsCompact Dπ).exists_isMinOn ⟨_,D0⟩ Ks.continuous.continuousOn
  let C:ℝ:=(K z)⁻¹
  have C0:0<C:=inv_pos.mpr (K0 _)
  have E(q:Plane):completionDensity F q=Real.sin q.2*K q:=by rw [completionDensity,V,A];unfold K;ring
  have WC:Continuous (completionDensity F):=by rw [funext E];exact (Real.continuous_sin.comp continuous_snd).mul Ks.continuous
  have density(q:Plane)(hq:q∈Dπ):Real.sin q.2≤C*|completionDensity F q|:=by
    have s0:0≤Real.sin q.2:=Real.sin_nonneg_of_nonneg_of_le_pi hq.2.1 hq.2.2
    rw [E,abs_of_nonneg (mul_nonneg s0 (K0 q).le)]
    have U:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (minz hq) s0) C0.le
    have I:C*(Real.sin q.2*K z)=Real.sin q.2:=by dsimp [C];field_simp [(K0 z).ne']
    rwa [I] at U
  have pos(q:Plane)(hq:q.2∈Ioo (0:ℝ) Real.pi):0<F.axial q:=by
    rw [V];exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2) (pv q)
  let Ω:=(univ:Set ℝ)×ˢIoo (0:ℝ) Real.pi
  have FVs:ContDiff ℝ ∞ F.axial:=by rw [funext V];exact (Real.contDiff_sin.comp contDiff_snd).mul vs
  have kreg:ContDiffOn ℝ ∞ F.k Ω:=by
    have E:F.k=fun q:Plane=>a q+Real.log (F.axial q):=by funext q;change F.conformal q+_ =_;rw [A]
    rw [E]
    exact as.contDiffOn.add (FVs.contDiffOn.log (fun q hq=>(pos q hq.2).ne'))
  have left:∀x y:ℝ,y∈Ioo (0:ℝ) Real.pi→F.k (2*0-x,y)=F.k (x,y):=by
    intro x y _
    change F.conformal (2*0-x,y)+Real.log (F.axial (2*0-x,y))=F.conformal (x,y)+Real.log (F.axial (x,y))
    rw [A,V,V];simp [vx0,ax0]
  have right:∀x y:ℝ,y∈Ioo (0:ℝ) Real.pi→F.k (2*Real.pi-x,y)=F.k (x,y):=by
    intro x y _
    change F.conformal (2*Real.pi-x,y)+Real.log (F.axial (2*Real.pi-x,y))=F.conformal (x,y)+Real.log (F.axial (x,y))
    rw [A,V,V];simp [vxπ,axπ]
  obtain ⟨L0,γ,gp,imgs,y0,yc,cc,inside,data,iso,jet⟩:=
    lower_axis_minimizer hm C0 WC density kreg (fun p hp=>pos p hp.2)
      (fun q _ hy=>by rw [V,hy,Real.sin_zero,zero_mul])
      (fun q _ hy=>by rw [V,hy,Real.sin_pi,zero_mul]) left right hp near
  let L:=lowerRodDistance μ F p
  have eq:nearestRodDistance μ F p=L:=min_eq_left near
  have ylim:Tendsto (fun t=>(γ t).2) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have w:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 L:=
      inter_mem self_mem_nhdsWithin ((eventually_lt_nhds L0).filter_mono nhdsWithin_le_nhds)
    have win:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Icc 0 L:=w.mono (fun _ h=>Ioo_subset_Icc_self h)
    have H:Tendsto id (𝓝[>] (0:ℝ)) (𝓝[Icc 0 L] (0:ℝ)):=
      tendsto_nhdsWithin_iff.mpr ⟨continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds,win⟩
    simpa only [y0,Function.comp_id] using ((yc 0 ⟨le_rfl,L0.le⟩).tendsto.comp H)
  obtain ⟨x,u,β,hx,hu,βs,B0,Bd,norm,agree⟩:=
    native_lower_axis_endpoint hm L0 vs as V A vp vx0 ax0 vxπ axπ vy0 ay0
      (fun t ht=>(jet t ht).1) inside ylim (fun t ht=>(data t (Ioo_subset_Icc_self ht)).1)
      (fun t ht=>(jet t ht).2.1) (fun t ht=>(jet t ht).2.2)
  let norm0:=strut_free_axis_asymptotic vs V hu B0 Bd norm (strut x hx) agree
  refine ⟨{
    curve:=γ
    length_pos:=by rw [eq];exact L0
    endpoint:=by rw [eq];exact gp
    continuous:=by rw [eq];exact cc
    regular:=by rw [eq];exact fun t ht=>(jet t ht).1
    interior:=by rw [eq];exact inside
    nearest:=by rw [eq];exact fun t ht=>(data t (Ioo_subset_Icc_self ht)).2.2
    unit:=by rw [eq];exact fun t ht=>(jet t ht).2.1
    acceleration:=by rw [eq];exact fun t ht=>(jet t ht).2.2
    minimizing:=by
      rw [eq];intro s t hs ht st
      rw [iso s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht),abs_of_nonpos (sub_nonpos.mpr st)];ring
    normalization:=norm0 }⟩

theorem reflect_nearest_distances (μ:ℝ)(F:Fields)(q:Plane):
    lowerRodDistance μ (reflectedAreaFields Real.pi F) (verticalReflect Real.pi q)=upperRodDistance μ F q∧
    upperRodDistance μ (reflectedAreaFields Real.pi F) (verticalReflect Real.pi q)=lowerRodDistance μ F q∧
    nearestRodDistance μ (reflectedAreaFields Real.pi F) (verticalReflect Real.pi q)=nearestRodDistance μ F q:=by
  have L:=reflected_rect_finiteDistance 0 Real.pi Real.pi μ Real.pi_pos.le F (0,Real.pi) q
  have R:=reflected_rect_finiteDistance 0 Real.pi Real.pi μ Real.pi_pos.le F (0,0) q
  simp only [verticalReflect,sub_self,sub_zero] at L R
  change lowerRodDistance μ (reflectedAreaFields Real.pi F) (verticalReflect Real.pi q)=upperRodDistance μ F q at L
  change upperRodDistance μ (reflectedAreaFields Real.pi F) (verticalReflect Real.pi q)=lowerRodDistance μ F q at R
  exact ⟨L,R,by unfold nearestRodDistance;rw [L,R,min_comm]⟩


/-- Reversing a geodesic parameter preserves the native quadratic
acceleration equation. -/
theorem reverse_nearest_geodesic {μ L:ℝ}{F:Fields}{γ:ℝ→Plane}
    (reg:∀t∈Ioo 0 L,ContDiffAt ℝ ∞ γ t)
    (unit:∀t∈Ioo 0 L,areaMetric μ F (γ t) (deriv γ t) (deriv γ t)=1)
    (acc:∀t∈Ioo 0 L,HasDerivAt (deriv γ) (conformalAcceleration μ F.k (γ t) (deriv γ t)) t):
    let q:=fun t:ℝ=>γ (L-t)
    ∀t∈Ioo 0 L,ContDiffAt ℝ ∞ q t∧areaMetric μ F (q t) (deriv q t) (deriv q t)=1∧
      HasDerivAt (deriv q) (conformalAcceleration μ F.k (q t) (deriv q t)) t := by
  dsimp only
  let q:=fun t:ℝ=>γ (L-t)
  intro t ht
  have src:L-t∈Ioo 0 L:=⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have qs:ContDiffAt ℝ ∞ q t:=(reg _ src).comp t (contDiffAt_const.sub contDiffAt_id)
  have dQ(s:ℝ):deriv q s= -deriv γ (L-s):=deriv_comp_const_sub γ L s
  have u:areaMetric μ F (q t) (deriv q t) (deriv q t)=1:=by
    rw [dQ]
    have H:=unit _ src
    simpa only [q,areaMetric,Prod.fst_neg,Prod.snd_neg,mul_neg,neg_mul,neg_neg] using H
  have A:=((acc _ src).comp_const_sub L t).neg
  have B:conformalAcceleration μ F.k (q t) (-deriv γ (L-t))=
      conformalAcceleration μ F.k (γ (L-t)) (deriv γ (L-t)):=by
    unfold conformalAcceleration
    have H:directional (-deriv γ (L-t)) F.k (q t)= -directional (deriv γ (L-t)) F.k (γ (L-t)):=by
      unfold directional q;rw [map_neg]
    rw [H]
    simp only [neg_smul,smul_neg,neg_neg,Prod.fst_neg,Prod.snd_neg,neg_sq]
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_neg,Prod.snd_neg,smul_eq_mul,q] <;> ring
  refine ⟨qs,u,?_⟩
  rw [dQ t,B,show deriv q=fun s=>-deriv γ (L-s) from funext dQ]
  change HasDerivAt (fun s:ℝ=> -deriv γ (L-s))
    (- -conformalAcceleration μ F.k (γ (L-t)) (deriv γ (L-t))) t at A
  simpa only [neg_neg] using A

theorem native_nearest_axis_ray {μ:ℝ}(hm:0<μ){F:Fields}{v a:Plane→ℝ}
    (vs:ContDiff ℝ ∞ v)(as:ContDiff ℝ ∞ a)
    (V:∀p:Plane,F.axial p=Real.sin p.2*v p)(A:F.conformal=a)
    (vp:∀p∈Dπ,0<v p)
    (vr:∀x y,v (-x,y)=v (x,y)∧v (2*Real.pi-x,y)=v (x,y)∧v (x,-y)=v (x,y)∧v (x,2*Real.pi-y)=v (x,y))
    (ar:∀x y,a (-x,y)=a (x,y)∧a (2*Real.pi-x,y)=a (x,y)∧a (x,-y)=a (x,y)∧a (x,2*Real.pi-y)=a (x,y))
    (strut0:∀x∈Ioo 0 Real.pi,v (x,0)=Real.exp (a (x,0)))
    (strutπ:∀x∈Ioo 0 Real.pi,v (x,Real.pi)=Real.exp (a (x,Real.pi)))
    {p:Plane}(hp:p∈Ωπ):
    Nonempty (NearestAxisRay μ F p) := by
  by_cases near:lowerRodDistance μ F p≤upperRodDistance μ F p
  · exact native_lower_nearest_ray hm vs as V A vp (fun x y=>(vr x y).1) (fun x y=>(ar x y).1)
      (fun x y=>(vr x y).2.1) (fun x y=>(ar x y).2.1)
      (fun x y=>(vr x y).2.2.1) (fun x y=>(ar x y).2.2.1) (fun x y=>(vr x y).2.2.2) strut0 hp near
  · let F':=reflectedAreaFields Real.pi F
    let p':=verticalReflect Real.pi p
    let v':=fun q:Plane=>v (verticalReflect Real.pi q)
    let a':=fun q:Plane=>a (verticalReflect Real.pi q)
    have vs':ContDiff ℝ ∞ v':=vs.comp (verticalReflect_smooth _)
    have as':ContDiff ℝ ∞ a':=as.comp (verticalReflect_smooth _)
    have V'(q:Plane):F'.axial q=Real.sin q.2*v' q:=by
      change F.axial (verticalReflect Real.pi q)=_
      rw [V];simp [verticalReflect,v',Real.sin_pi_sub]
    have A':F'.conformal=a':=by funext p;change F.conformal (verticalReflect Real.pi p)=_;rw [A]
    have vp'(q:Plane)(hq:q∈Dπ):0<v' q:=vp _ ⟨hq.1,⟨sub_nonneg.mpr hq.2.2,sub_le_self _ hq.2.1⟩⟩
    have vy0'(x y:ℝ):v' (x,-y)=v' (x,y):=by
      change v (x,Real.pi-(-y))=v (x,Real.pi-y)
      convert (vr x (Real.pi-y)).2.2.2 using 1 <;> ring
    have ay0'(x y:ℝ):a' (x,-y)=a' (x,y):=by
      change a (x,Real.pi-(-y))=a (x,Real.pi-y)
      convert (ar x (Real.pi-y)).2.2.2 using 1 <;> ring
    have vyπ'(x y:ℝ):v' (x,2*Real.pi-y)=v' (x,y):=by
      change v (x,Real.pi-(2*Real.pi-y))=v (x,Real.pi-y)
      convert (vr x (Real.pi-y)).2.2.1 using 1 <;> ring
    have ss(x:ℝ)(hx:x∈Ioo 0 Real.pi):v' (x,0)=Real.exp (a' (x,0)):=by simpa [v',a',verticalReflect] using strutπ x hx
    have hp':p'∈Ωπ:=⟨hp.1,sub_pos.mpr hp.2.2,sub_lt_self _ hp.2.1⟩
    have D:=reflect_nearest_distances μ F p
    have near':lowerRodDistance μ F' p'≤upperRodDistance μ F' p':=by
      change lowerRodDistance μ (reflectedAreaFields Real.pi F) (verticalReflect Real.pi p)≤_
      rw [D.1,D.2.1];exact le_of_not_ge near
    obtain ⟨ray⟩:=native_lower_nearest_ray hm vs' as' V' A' vp'
      (fun x y=>(vr x (Real.pi-y)).1) (fun x y=>(ar x (Real.pi-y)).1)
      (fun x y=>(vr x (Real.pi-y)).2.1) (fun x y=>(ar x (Real.pi-y)).2.1)
      vy0' ay0' vyπ' ss hp' near'
    let L:=nearestRodDistance μ F' p'
    have eq:L=nearestRodDistance μ F p:=D.2.2
    have vpos(q:Plane):0<v' q:=reflected_profile_positive vp'
      (fun x y=>(vr x (Real.pi-y)).1) (fun x y=>(vr x (Real.pi-y)).2.1) vy0' vyπ' q
    have Vreg:ContDiff ℝ ∞ F'.axial:=by rw [funext V'];exact (Real.contDiff_sin.comp contDiff_snd).mul vs'
    have kd(t:ℝ)(ht:t∈Ioo 0 L):DifferentiableAt ℝ F'.k (ray.curve t):=by
      have h:0<F'.axial (ray.curve t):=by
        rw [V']
        exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (ray.interior ht).2.1 (ray.interior ht).2.2) (vpos _)
      unfold Routhian.VacuumFields.k Routhian.logArea
      rw [A']
      exact (as'.differentiable (by simp) _).add ((Vreg.differentiable (by simp) _).log h.ne')
    let γ:=fun t:ℝ=>verticalReflect Real.pi (ray.curve t)
    let η:=fun t:ℝ=>verticalReflect Real.pi (ray.curve (L-t))
    have H:=reversed_reflected_geodesic (c:=Real.pi) (L:=L) ray.regular kd ray.unit ray.acceleration
    have Fsame:reflectedAreaFields Real.pi F'=F:=reflected_areaFields_involutive Real.pi F
    change ∀t∈Ioo 0 L,ContDiffAt ℝ ∞ η t∧_ at H
    have eqη:(fun t:ℝ=>η (L-t))=γ:=by funext t;unfold η γ;rw [show L-(L-t)=t by ring]
    have H':∀t∈Ioo 0 L,ContDiffAt ℝ ∞ η t∧areaMetric μ F (η t) (deriv η t) (deriv η t)=1∧
        HasDerivAt (deriv η) (conformalAcceleration μ F.k (η t) (deriv η t)) t:=by
      intro t ht
      obtain ⟨R,vel,U,A⟩:=H t ht
      change areaMetric μ (reflectedAreaFields Real.pi F') (η t) (deriv η t) (deriv η t)=1 at U
      rw [Fsame] at U
      have B:HasDerivAt (deriv η) (conformalAcceleration μ (reflectedAreaFields Real.pi F').k (η t) (deriv η t)) t:=A
      rw [Fsame] at B
      exact ⟨R,U,B⟩
    have G:=reverse_nearest_geodesic (fun t ht=>(H' t ht).1) (fun t ht=>(H' t ht).2.1) (fun t ht=>(H' t ht).2.2)
    change ∀t∈Ioo 0 L,ContDiffAt ℝ ∞ (fun t=>η (L-t)) t∧_ at G
    dsimp only at G
    rw [eqη] at G
    have dist(s t:ℝ):finiteAreaDistance μ F Dπ (γ s) (γ t)=finiteAreaDistance μ F' Dπ (ray.curve s) (ray.curve t):=by
      have H:=reflected_rect_finiteDistance 0 Real.pi Real.pi μ Real.pi_pos.le F' (ray.curve s) (ray.curve t)
      rw [Fsame] at H
      exact H
    have n(t:ℝ)(ht:t∈Ioo 0 L):nearestRodDistance μ F (γ t)=t:=by
      have X:=reflect_nearest_distances μ F' (ray.curve t)
      rw [Fsame] at X
      exact X.2.2.trans (ray.nearest t ht)
    have VE(t:ℝ):F.axial (γ t)=F'.axial (ray.curve t):=rfl
    have lim:Tendsto (fun t:ℝ=>(F.axial (γ t))^2/(2*t)) (𝓝[>] (0:ℝ)) (𝓝 1):=by
      simp only [VE];exact ray.normalization
    refine ⟨{
      curve:=γ
      length_pos:=eq ▸ ray.length_pos
      endpoint:=by rw [←eq];change verticalReflect Real.pi (ray.curve L)=p
                   rw [ray.endpoint];exact verticalReflect_involutive _ _
      continuous:=by rw [←eq];exact (verticalReflect_smooth _).continuous.continuousOn.comp ray.continuous (fun _ _=>mem_univ _)
      regular:=by rw [←eq];exact fun t ht=>(G t ht).1
      interior:=by
        rw [←eq];intro t ht
        have I:=ray.interior ht
        exact ⟨I.1,sub_pos.mpr I.2.2,sub_lt_self _ I.2.1⟩
      nearest:=by rw [←eq];exact n
      unit:=by
        rw [←eq];intro t ht
        simpa only [show η (L-t)=γ t from congrFun eqη t] using (G t ht).2.1
      acceleration:=by
        rw [←eq];intro t ht
        simpa only [show η (L-t)=γ t from congrFun eqη t] using (G t ht).2.2
      minimizing:=by rw [←eq];intro s t hs ht st;rw [dist];exact ray.minimizing s t hs ht st
      normalization:=lim }⟩


end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
