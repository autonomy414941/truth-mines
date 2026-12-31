module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.CornerAxisGraph
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisSquareRootCoordinate
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.SmoothSineDivision
import Mathlib.Tactic

/-! # The axis density factor of the actual reflected sine profiles

The signed radius sin(y) v₀ and the genuine conformal factor eᵃ
give a smooth even density quotient by y, with no arbitrary
extension or endpoint metric. Its positivity and the derivative
bounds on a compact half rectangle give precisely the hypotheses
of the true inverse-graph regularity and distance-square lemmas. -/
@[expose] public noncomputable section
open Set Filter Metric
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

def signedSineAxisFactor (y:ℝ):ℝ:=transverseFactor 0 (fun q:Plane=>Real.cos q.2) (0,y)

theorem signedSineAxisFactor_smooth:ContDiff ℝ ∞ signedSineAxisFactor:=
  (transverseFactor_smooth 0 (Real.contDiff_cos.comp contDiff_snd)).comp (contDiff_const.prodMk contDiff_id)

theorem signedSineAxisFactor_identity (y:ℝ):Real.sin y=y*signedSineAxisFactor y := by
  have E:=transverse_factor_identity 0
    (Real.contDiff_sin.comp contDiff_snd : ContDiff ℝ 1 (fun q:Plane=>Real.sin q.2))
    (Real.continuous_cos.comp continuous_snd)
    (f:=fun q:Plane=>Real.sin q.2) (G:=fun q:Plane=>Real.cos q.2)
    (fun q=>by
      have D:HasFDerivAt (fun q:Plane=>Real.sin q.2)
          (Real.cos q.2•ContinuousLinearMap.snd ℝ ℝ ℝ) q:=
        (Real.hasDerivAt_sin q.2).comp_hasFDerivAt q (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      unfold orbitD
      rw [D.fderiv]
      norm_num [planarBasis])
    ((0,y):Plane)
  simpa only [Real.sin_zero,sub_zero,zero_add,pow_one,signedSineAxisFactor] using E

@[simp] theorem signedSineAxisFactor_zero:signedSineAxisFactor 0=1:=by
  simp [signedSineAxisFactor,transverseFactor_value_zero]

theorem signedSineAxisFactor_even:Function.Even signedSineAxisFactor:=
  fun y=>transverseFactor_even 0 (G:=fun q:Plane=>Real.cos q.2) (fun _ y=>Real.cos_neg y) (0,y)

theorem signedSineAxisFactor_positive {y:ℝ}(hy:y∈Ico 0 Real.pi):0<signedSineAxisFactor y:=by
  rcases eq_or_lt_of_le hy.1 with e|p
  · rw [←e,signedSineAxisFactor_zero];norm_num
  · have h:=Real.sin_pos_of_pos_of_lt_pi p hy.2
    rw [signedSineAxisFactor_identity] at h
    exact pos_of_mul_pos_right h p.le

def nativeAxisDensityFactor (v a:Plane→ℝ)(q:Plane):ℝ:=
  signedSineAxisFactor q.2*v q*Real.exp (a q)

theorem nativeAxisDensityFactor_smooth {v a:Plane→ℝ}
    (vs:ContDiff ℝ ∞ v)(as:ContDiff ℝ ∞ a):
    ContDiff ℝ ∞ (nativeAxisDensityFactor v a):=
  ((signedSineAxisFactor_smooth.comp contDiff_snd).mul vs).mul as.exp

theorem nativeAxisDensityFactor_identity {F:Fields}{v a:Plane→ℝ}
    (V:∀p:Plane,F.axial p=Real.sin p.2*v p)(A:F.conformal=a)(p:Plane):
    completionDensity F p=p.2*nativeAxisDensityFactor v a p := by
  rw [completionDensity,V,A,signedSineAxisFactor_identity];unfold nativeAxisDensityFactor;ring

theorem native_axis_profile_bounds {F:Fields}{v a:Plane→ℝ}
    (vs:ContDiff ℝ ∞ v)(as:ContDiff ℝ ∞ a)
    (V:∀p:Plane,F.axial p=Real.sin p.2*v p)(A:F.conformal=a)
    (vp:∀p∈Icc (0:ℝ) Real.pi×ˢIcc 0 Real.pi,0<v p):
    let H:=nativeAxisDensityFactor v a
    ∃c C B:ℝ,0<c∧0<C∧0≤B∧
      ∀p∈Icc (0:ℝ) Real.pi×ˢIcc 0 (Real.pi/2),
        0<H p∧c*p.2≤completionDensity F p∧completionDensity F p≤C*p.2∧
        0≤completionDensity F p∧|orbitD 0 H p/H p|≤B := by
  dsimp only
  let H:=nativeAxisDensityFactor v a
  let D:=Icc (0:ℝ) Real.pi×ˢIcc 0 (Real.pi/2)
  have Hs:ContDiff ℝ ∞ H:=nativeAxisDensityFactor_smooth vs as
  have K:IsCompact D:=isCompact_Icc.prod isCompact_Icc
  have D0:D.Nonempty:=⟨(0,0),⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,(half_pos Real.pi_pos).le⟩⟩⟩
  have sub:D⊆Icc (0:ℝ) Real.pi×ˢIcc 0 Real.pi:=
    fun p hp=>⟨hp.1,⟨hp.2.1,hp.2.2.trans (half_le_self Real.pi_pos.le)⟩⟩
  have H0(p:Plane)(hp:p∈D):0<H p:=mul_pos
    (mul_pos (signedSineAxisFactor_positive ⟨hp.2.1,hp.2.2.trans_lt (half_lt_self Real.pi_pos)⟩) (vp p (sub hp))) (Real.exp_pos _)
  obtain ⟨p,hp,minp⟩:=K.exists_isMinOn D0 Hs.continuous.continuousOn
  obtain ⟨q,hq,maxq⟩:=K.exists_isMaxOn D0 Hs.continuous.continuousOn
  let G:=fun p=>|orbitD 0 H p/H p|
  have reg:ContDiff ℝ ∞ (orbitD 0 H):=(Hs.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have CG:ContinuousOn G D:=(reg.continuous.continuousOn.div Hs.continuous.continuousOn (fun p hp=>(H0 p hp).ne')).abs
  obtain ⟨z,hz,maxz⟩:=K.exists_isMaxOn D0 CG
  refine ⟨H p,H q,G z,H0 p hp,H0 q hq,abs_nonneg _,?_⟩
  intro t ht
  have Hd:completionDensity F t=t.2*H t:=nativeAxisDensityFactor_identity V A t
  rw [Hd]
  exact ⟨H0 t ht,by simpa only [mul_comm] using mul_le_mul_of_nonneg_right (minp ht) ht.2.1,
    by simpa only [mul_comm] using mul_le_mul_of_nonneg_right (maxq ht) ht.2.1,
    mul_nonneg ht.2.1 (H0 t ht).le,maxz ht⟩

theorem native_axis_log_factor {F:Fields}{v a:Plane→ℝ}
    (vs:ContDiff ℝ ∞ v)(as:ContDiff ℝ ∞ a)
    (V:∀p:Plane,F.axial p=Real.sin p.2*v p)(A:F.conformal=a)
    {q:Plane}(y0:0<q.2)(H0:0<nativeAxisDensityFactor v a q):
    F.k=ᶠ[𝓝 q] fun z=>Real.log z.2+Real.log (nativeAxisDensityFactor v a z) := by
  have Hs:=nativeAxisDensityFactor_smooth vs as
  filter_upwards [continuousAt_snd.tendsto.eventually (eventually_gt_nhds y0),
    Hs.continuous.continuousAt.tendsto.eventually (eventually_gt_nhds H0)] with z hz hz'
  have W0:0<completionDensity F z:=by rw [nativeAxisDensityFactor_identity V A z];exact mul_pos hz hz'
  have V0:0<F.axial z:=pos_of_mul_pos_left W0 (Real.exp_pos _).le
  rw [←Real.log_mul hz.ne' hz'.ne',←nativeAxisDensityFactor_identity V A z,completionDensity,
    Real.log_mul V0.ne' (Real.exp_pos _).ne',Real.log_exp]
  change F.conformal z+Real.log (F.axial z)=Real.log (F.axial z)+F.conformal z
  ring

theorem native_lower_axis_endpoint {μ L:ℝ}(hm:0<μ)(L0:0<L){F:Fields}{v a:Plane→ℝ}
    (vs:ContDiff ℝ ∞ v)(as:ContDiff ℝ ∞ a)
    (V:∀p:Plane,F.axial p=Real.sin p.2*v p)(A:F.conformal=a)
    (vp:∀p∈Icc (0:ℝ) Real.pi×ˢIcc 0 Real.pi,0<v p)
    (vx0:∀x y,v (-x,y)=v (x,y))(ax0:∀x y,a (-x,y)=a (x,y))
    (vxπ:∀x y,v (2*Real.pi-x,y)=v (x,y))(axπ:∀x y,a (2*Real.pi-x,y)=a (x,y))
    (vy0:∀x y,v (x,-y)=v (x,y))(ay0:∀x y,a (x,-y)=a (x,y))
    {γ:ℝ→Plane}(reg:∀t∈Ioo 0 L,ContDiffAt ℝ ∞ γ t)
    (inside:MapsTo γ (Ioo 0 L) (Ioo 0 Real.pi×ˢIoo 0 Real.pi))
    (limY:Tendsto (fun t=>(γ t).2) (𝓝[>] (0:ℝ)) (𝓝 0))
    (distance:∀t∈Ioo 0 L,finiteAreaDistance μ F (Icc (0:ℝ) Real.pi×ˢIcc 0 Real.pi) (0,0) (γ t)=t)
    (energy:∀t∈Ioo 0 L,areaMetric μ F (γ t) (deriv γ t) (deriv γ t)=1)
    (acc:∀t∈Ioo 0 L,HasDerivAt (deriv γ)
      (-(2*directional (deriv γ t) F.k (γ t))•deriv γ t+
        (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)•
        (μ⁻¹^2*orbitD 0 F.k (γ t),orbitD 1 F.k (γ t))) t):
    ∃(x₀ u₀:ℝ)(β:ℝ→Plane),x₀∈Ioo 0 Real.pi∧0<u₀∧ContDiffAt ℝ ∞ β 0∧
      β 0=(x₀,0)∧HasDerivAt β (0,u₀) 0∧
      u₀^2=2/(v (x₀,0)*Real.exp (a (x₀,0)))∧
      (∀ᶠ t in 𝓝[>] (0:ℝ),γ (t^2)=β t) := by
  let H:=nativeAxisDensityFactor v a
  have Hs:=nativeAxisDensityFactor_smooth vs as
  have Hy:∀x y,H (x,-y)=H (x,y):=fun x y=>by
    simp only [H,nativeAxisDensityFactor,signedSineAxisFactor_even y,vy0,ay0]
  have Hx0:∀x y,H (2*0-x,y)=H (x,y):=fun x y=>by
    simp [H,nativeAxisDensityFactor,vx0,ax0]
  have Hxπ:∀x y,H (2*Real.pi-x,y)=H (x,y):=fun x y=>by
    simp [H,nativeAxisDensityFactor,vxπ,axπ]
  let D:=Icc (0:ℝ) Real.pi×ˢIcc 0 Real.pi
  let S:=Icc (0:ℝ) Real.pi×ˢIcc 0 (Real.pi/2)
  have hD:Convex ℝ D:=(convex_Icc _ _).prod (convex_Icc _ _)
  have hK:IsCompact D:=isCompact_Icc.prod isCompact_Icc
  have WC:Continuous (completionDensity F):=by
    have E:(completionDensity F)=(fun p:Plane=>p.2*H p):=funext (nativeAxisDensityFactor_identity V A)
    rw [E];exact continuous_snd.mul Hs.continuous
  obtain ⟨c,C,B,c0,C0,B0,bd⟩:=native_axis_profile_bounds vs as V A vp
  have Haxis(x:ℝ)(hx:x∈Icc (0:ℝ) Real.pi):0<H (x,0):=(bd _ ⟨hx,⟨le_rfl,(half_pos Real.pi_pos).le⟩⟩).1
  have E:∀ᶠ t in 𝓝[>] (0:ℝ),(γ t).2<Real.pi/4:=
    limY.eventually (eventually_lt_nhds (by positivity:0<Real.pi/4))
  obtain ⟨ε,e0,eb⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp E
  obtain ⟨r,r0,rb⟩:=Metric.mem_nhds_iff.mp e0
  let δ:=min r L
  have δ0:0<δ:=lt_min r0 L0
  have sub:Ioo 0 δ⊆Ioo 0 L:=fun t ht=>⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩
  have small(t:ℝ)(ht:t∈Ioo 0 δ):(γ t).2≤Real.pi/4:=
    (eb ⟨rb (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1];exact ht.2.trans_le (min_le_left _ _)),ht.1⟩).le
  have imgD(t:ℝ)(ht:t∈Ioo 0 L):γ t∈D:=⟨Ioo_subset_Icc_self (inside ht).1,Ioo_subset_Icc_self (inside ht).2⟩
  have imgS(t:ℝ)(ht:t∈Ioo 0 δ):γ t∈S:=
    ⟨(imgD t (sub ht)).1,⟨(inside (sub ht)).2.1.le,(small t ht).trans (by linarith only [Real.pi_pos])⟩⟩
  have pos(t:ℝ)(ht:t∈Ioo 0 δ):0<F.axial (γ t):=by
    rw [V]
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (inside (sub ht)).2.1 (inside (sub ht)).2.2) (vp _ (imgD _ (sub ht)))
  let Z:=D∩{p:Plane|p.2=0}
  have vanish(p:Plane)(hp:p∈Z):F.axial p=0:=by rw [V,hp.2,Real.sin_zero,zero_mul]
  have aZ:((0,0):Plane)∈Z:=⟨⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩,rfl⟩
  have dist(t:ℝ)(ht:t∈Ioo 0 δ):t≤C*(γ t).2^2/2:=by
    have low(p:Plane)(hp:p∈D)(hy:p.2≤Real.pi/2):c*p.2≤|completionDensity F p|:=by
      have T:=bd p ⟨hp.1,⟨hp.2.1,hy⟩⟩
      rw [abs_of_nonneg T.2.2.2.1];exact T.2.1
    have high(p:Plane)(hp:p∈D)(hy:p.2≤Real.pi/2):|completionDensity F p|≤C*p.2:=by
      have T:=bd p ⟨hp.1,⟨hp.2.1,hy⟩⟩
      rw [abs_of_nonneg T.2.2.2.1];exact T.2.2.1
    have Q:=axis_distance_quadratic (μ:=μ) hD hK WC.continuousOn (A:=Z) rfl
      (fun p hp=>hp.2.1) (fun p hp=>⟨hp.1,⟨le_rfl,Real.pi_pos.le⟩⟩)
      (half_pos Real.pi_pos) c0 C0 low high (imgD t (sub ht))
      (by rw [show Real.pi/2/2=Real.pi/4 by ring];exact small t ht)
    have E:=axis_distanceTo_eq_point (μ:=μ) (F:=F) hD rfl vanish (γ t) aZ
    rw [E,areaDistance_symm] at Q
    have fin:areaDistance μ F D (0,0) (γ t)≠⊤:=by
      obtain ⟨K,hK'⟩:=exists_areaDistance_bound (μ:=μ) hD hK WC.continuousOn
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hK' _ aZ.1 _ (imgD t (sub ht)))
    have P:=ENNReal.toReal_mono ENNReal.ofReal_ne_top Q.2
    rw [ENNReal.toReal_ofReal (by positivity)] at P
    exact (distance t (sub ht)).symm.le.trans P
  obtain ⟨x₀,s,X,U,η,s0,xmem,xz,uz,Xs,Us,Xeven,Uodd,ηlim,Xlim,jet⟩:=
    actual_axis_graph hm δ0 c0 C0 B0 Hs Hy Haxis (fun t ht=>reg t (sub ht))
      (fun t ht=>⟨Ioo_subset_Icc_self (inside (sub ht)).1,(inside (sub ht)).2.1⟩) limY pos
      (fun t ht=>native_axis_log_factor vs as V A (inside (sub ht)).2.1 (bd _ (imgS t ht)).1)
      (fun t ht=>nativeAxisDensityFactor_identity V A (γ t))
      (fun t ht=>(bd _ (imgS t ht)).2.1)
      (fun t ht=>(bd _ (imgS t ht)).2.2.1)
      dist (fun t ht=>(bd _ (imgS t ht)).2.2.2.2)
      (fun t ht=>energy t (sub ht)) (fun t ht=>acc t (sub ht))
  have notcorner(edge:ℝ)(edgeMem:edge∈Icc (0:ℝ) Real.pi)
      (even:∀x y,H (2*edge-x,y)=H (x,y))(xe:x₀=edge)(boundary:edge=0∨edge=Real.pi):
      False:=by
    obtain ⟨d,d0,ds,D⟩:=corner_axis_graph_no_departure hm s0 Hs even (Haxis edge edgeMem)
      Xs Us (xz.trans xe) uz (fun y hy=>(jet y hy).2.2.2.2.2.1)
      (fun y hy=>(jet y hy).2.2.2.2.2.2)
    have ht:d∈Ioo 0 s:=⟨d0,ds⟩
    have E:=jet d ht
    have Y:=inside (sub E.1)
    rw [E.2.1,D d ⟨d0.le,le_rfl⟩] at Y
    -- A genuine edge cannot be a positive-height point of the strict interior.
    rcases boundary with e|e
    · linarith only [Y.1.1,e]
    · linarith only [Y.1.2,e]
  have xin:x₀∈Ioo 0 Real.pi:=by
    constructor
    · rcases eq_or_lt_of_le xmem.1 with h|h
      · have z:=notcorner 0 ⟨le_rfl,Real.pi_pos.le⟩ Hx0 h.symm (Or.inl rfl)
        exact z.elim
      · exact h
    · rcases eq_or_lt_of_le xmem.2 with h|h
      · have z:=notcorner Real.pi ⟨Real.pi_pos.le,le_rfl⟩ Hxπ h (Or.inr rfl)
        exact z.elim
      · exact h
  have Hstart:0<H (X 0,0):=by rw [xz];exact Haxis _ xmem
  obtain ⟨A',AS,Aeven,Az,d,d0,ds,fact⟩:=axis_distance_squared_factor s0 Hs Hy Xs Us Xeven Uodd uz Hstart ηlim
    (fun y hy=>(jet y hy).2.2.2.2.1)
  have Ap:0<A' 0:=by rw [Az];exact half_pos Hstart
  obtain ⟨β,bs,bz,bdv,eq⟩:=signed_square_root_meridian d0 AS.contDiffAt Ap
    (Xs.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr s0,s0⟩)) Xeven fact
    (fun t ht=>(jet t ⟨ht.1,ht.2.trans ds⟩).2.1)
  refine ⟨x₀,(Real.sqrt (A' 0))⁻¹,β,xin,inv_pos.mpr (Real.sqrt_pos.2 Ap),bs,?_,bdv,?_,eq⟩
  · rw [bz,xz]
  · rw [inv_pow,Real.sq_sqrt Ap.le,Az,xz]
    simp only [H,nativeAxisDensityFactor,signedSineAxisFactor_zero,one_mul]
    have vp0:0<v (x₀,0):=vp _ ⟨xmem,⟨le_rfl,Real.pi_pos.le⟩⟩
    field_simp [vp0.ne',Real.exp_ne_zero]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
