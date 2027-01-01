/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisHorizonInterior
public import TruthMines.Results.KerrDeSitterUniqueness.HorizonGraphVariation
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.VerticalHorizonLength
import Mathlib.Tactic

/-! # Exact dichotomy of distances to the open horizon

A minimizing arc either contacts the other pole (and its distance
splits there), lies on the horizon itself, or crosses the regular
interior. The last case is excluded at nonzero angular momentum.
This is the nonzero-spin, Sard-free distance dichotomy. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))

private theorem vertical_horizon_length_abs {L c d:ℝ}(hL:0<L)
    {W y:ℝ→ℝ}(Wc:Continuous W)
    (yc:ContinuousOn y (Icc 0 L))(y0:y 0=c)(yL:y L=d)
    (dy:∀t∈Ioo 0 L,DifferentiableAt ℝ y t)
    (energy:∀t∈Ioo 0 L,W (y t)^2*(deriv y t)^2=1):
    L=|∫s in c..d,W s|:=by
  let P:=fun z:ℝ=>∫s in c..z,W s
  have dP(t:ℝ):HasDerivAt P (W t) t:=
    intervalIntegral.integral_hasDerivAt_right (Wc.intervalIntegrable c t)
      Wc.aestronglyMeasurable.stronglyMeasurableAtFilter Wc.continuousAt
  let f:=fun t=>P (y t)
  have df(t:ℝ)(ht:t∈Ioo 0 L):HasDerivAt f (W (y t)*deriv y t) t:=
    (dP (y t)).comp t (dy t ht).hasDerivAt
  have pc:Continuous P:=continuous_iff_continuousAt.mpr fun s=>(dP s).continuousAt
  have fc:ContinuousOn f (Icc 0 L):=pc.comp_continuousOn yc
  obtain ⟨t,ht,E⟩:=exists_deriv_eq_slope f hL fc (fun t ht=>(df t ht).differentiableAt.differentiableWithinAt)
  have f0:f 0=0:=by simp [f,P,y0]
  have fL:f L=∫s in c..d,W s:=by simp [f,P,yL]
  rw [(df t ht).deriv,fL,f0,sub_zero,sub_zero] at E
  have S:((∫s in c..d,W s)/L)^2=1:=by rw [←E,mul_pow];exact energy t ht
  have S':(∫s in c..d,W s)^2=L^2:=by
    rw [div_pow,div_eq_iff (pow_ne_zero _ hL.ne')] at S
    simpa only [one_mul] using S
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp S' with H|H
  · rw [H,abs_of_pos hL]
  · rw [H,abs_neg,abs_of_pos hL]

theorem native_horizon_axis_distance_dichotomy
    (S:Space)(T:GlobalTwist S)(hJ:T.J≠0)
    {c y:ℝ}(hc:c=0∨c=Real.pi)(hy:y∈Icc (0:ℝ) Real.pi):
    let d:=finiteAreaDistance S.μ (nativeAreaFields S T) Dπ
    d (0,c) (Real.pi,y)=|∫z in c..y,meridianDensity S (Real.pi,z)| ∨
      d (0,c) (Real.pi,y)=d (0,c) (0,Real.pi-c)+d (0,Real.pi-c) (Real.pi,y):=by
  dsimp only
  let F:=nativeAreaFields S T
  let d:=finiteAreaDistance S.μ F Dπ
  let a:OrbitPlane:=(0,c)
  let b:OrbitPlane:=(0,Real.pi-c)
  let p:OrbitPlane:=(Real.pi,y)
  let L:=d a p
  have cv:Convex ℝ Dπ:=(convex_Icc _ _).prod (convex_Icc _ _)
  have cp:IsCompact Dπ:=isCompact_Icc.prod isCompact_Icc
  have cc:c∈Icc (0:ℝ) Real.pi:=by rcases hc with h|h <;> rw [h] <;> exact ⟨by positivity,by linarith only [Real.pi_pos]⟩
  have cb:Real.pi-c=0∨Real.pi-c=Real.pi:=by rcases hc with h|h <;> rw [h] <;> simp
  have aD:a∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,cc⟩
  have bD:b∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,sub_nonneg.mpr cc.2,sub_le_self _ cc.1⟩
  have pD:p∈Dπ:=⟨⟨Real.pi_pos.le,le_rfl⟩,hy⟩
  let K:=fun p:OrbitPlane=>S.v₀ p*Real.exp (S.a p)
  have Ks:ContDiff ℝ ∞ K:=S.v₀_smooth.mul S.a_smooth.exp
  have K0(p:OrbitPlane):0<K p:=mul_pos (vProfile_pos S p) (Real.exp_pos _)
  obtain ⟨z,hz,minz⟩:=cp.exists_isMinOn ⟨a,aD⟩ Ks.continuous.continuousOn
  let C:ℝ:=(K z)⁻¹
  have C0:0<C:=inv_pos.mpr (K0 z)
  have DE(q:OrbitPlane):completionDensity F q=Real.sin q.2*K q:=by
    change S.V q*Real.exp (S.a q)=_
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V K
    ring
  have WC:Continuous (completionDensity F):=by
    rw [funext DE];exact (Real.continuous_sin.comp continuous_snd).mul Ks.continuous
  have hF:=WC.continuousOn (s:=Dπ)
  have density(q:OrbitPlane)(hq:q∈Dπ):Real.sin q.2≤C*|completionDensity F q|:=by
    have s0:0≤Real.sin q.2:=Real.sin_nonneg_of_nonneg_of_le_pi hq.2.1 hq.2.2
    rw [DE,abs_of_nonneg (mul_nonneg s0 (K0 q).le)]
    have U:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (minz hq) s0) C0.le
    have I:C*(Real.sin q.2*K z)=Real.sin q.2:=by dsimp [C];field_simp [(K0 z).ne']
    rwa [I] at U
  have syma(q r:OrbitPlane):d q r=d r q:=rod_distance_symmetric S.μ F q r
  have tri(q r w:OrbitPlane)(hq:q∈Dπ)(hr:r∈Dπ)(hw:w∈Dπ):d q w≤d q r+d r w:=
    finiteAreaDistance_triangle cv cp hF hq hr hw
  have zaxis(z:OrbitPlane)(e:ℝ)(he:e=0∨e=Real.pi)(hz:z.2=e):F.axial z=0:=by
    change S.V z=0
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
    rcases he with h|h <;> rw [hz,h] <;> simp
  have acoll(q:OrbitPlane)(hq:q∈Dπ)(h:q.2=c):d a q=0:=
    axis_collapse aD hq rfl h (fun z _ hz=>zaxis z c hc hz)
  have bcoll(q:OrbitPlane)(hq:q∈Dπ)(h:q.2=Real.pi-c):d b q=0:=
    axis_collapse bD hq rfl h (fun z _ hz=>zaxis z (Real.pi-c) cb hz)
  have shiftZero(q r w:OrbitPlane)(hq:q∈Dπ)(hr:r∈Dπ)(hw:w∈Dπ)(H:d r w=0):d q r=d q w:=by
    have A:=tri q r w hq hr hw
    have B:=tri q w r hq hw hr
    rw [H,add_zero] at A
    rw [syma w r,H,add_zero] at B
    exact le_antisymm B A
  by_cases yc:y=c
  · left
    change d a p=_
    rw [acoll p pD yc,yc,intervalIntegral.integral_same,abs_zero]
  by_cases yo:y=Real.pi-c
  · right
    change d a p=d a b+d b p
    rw [bcoll p pD yo,add_zero]
    exact (shiftZero a b p aD bD pD (bcoll p pD yo)).symm
  have py:y∈Ioo (0:ℝ) Real.pi:=by
    constructor
    · by_contra! h
      have e:y=0:=le_antisymm h hy.1
      rcases hc with h|h
      · exact yc (e.trans h.symm)
      · exact yo (by rw [e,h,sub_self])
    · by_contra! h
      have e:y=Real.pi:=le_antisymm hy.2 h
      rcases hc with h|h
      · exact yo (by rw [e,h,sub_zero])
      · exact yc (e.trans h.symm)
  have L0:0<L:=by
    by_contra! neg
    have eq:L=0:=le_antisymm neg ENNReal.toReal_nonneg
    have Z:=rod_distance_separates_regular S.μ_pos C0 WC density pD aD py ((syma p a).trans eq)
    have Y:=congrArg Prod.snd Z
    exact yc Y
  have pM:(⟨p,pD⟩:Dπ)∈minimalLocus S.μ F Dπ a p:=by
    change d a p+d p p=d a p
    have e:d p p=0:=by unfold d finiteAreaDistance;rw [areaDistance_self pD];rfl
    rw [e,add_zero]
  obtain ⟨g,gp,gd,gi⟩:=minimizing_geodesic_through cv cp hF ⟨a,aD⟩ ⟨p,pD⟩ ⟨p,pD⟩ pM
  let γ:=fun t:ℝ=>(g t).val
  have endp:γ L=p:=congrArg Subtype.val gp
  have img(t:ℝ):γ t∈Dπ:=(g t).property
  have data(t:ℝ)(ht:t∈Icc 0 L):d a (γ t)=t∧d (γ t) p=L-t:=gd t ht
  have iso(s:ℝ)(hs:s∈Icc 0 L)(t:ℝ)(ht:t∈Icc 0 L):d (γ s) (γ t)=|s-t|:=gi s hs t ht
  by_cases opp:∃t∈Icc 0 L,(γ t).2=Real.pi-c
  · obtain ⟨t,ht,hyt⟩:=opp
    have Z:=bcoll (γ t) (img t) hyt
    have A:=shiftZero a b (γ t) aD bD (img t) Z
    have B:=shiftZero p b (γ t) pD bD (img t) Z
    rw [(data t ht).1] at A
    rw [syma p b,syma p (γ t),(data t ht).2] at B
    right
    change L=d a b+d b p
    linarith only [A,B]
  have y0:(γ 0).2=c:=by
    have H:=height_calibration (μ:=S.μ) Real.pi_pos.le C0 WC density aD (img 0)
    change |Real.cos (γ 0).2-Real.cos c|≤C*d a (γ 0) at H
    rw [(data 0 ⟨le_rfl,L0.le⟩).1,mul_zero,abs_nonpos_iff] at H
    exact Real.strictAntiOn_cos.injOn (img 0).2 cc (sub_eq_zero.mp H)
  have yreg(t:ℝ)(ht:t∈Ioc 0 L):(γ t).2∈Ioo 0 Real.pi:=by
    have noA:(γ t).2≠c:=by
      intro E
      have Z:=acoll (γ t) (img t) E
      rw [(data t ⟨ht.1.le,ht.2⟩).1] at Z
      exact ht.1.ne' Z
    have noB:(γ t).2≠Real.pi-c:=fun h=>opp ⟨t,⟨ht.1.le,ht.2⟩,h⟩
    have n0:(γ t).2≠0:=by
      intro E
      rcases hc with h|h
      · exact noA (E.trans h.symm)
      · exact noB (by rw [E,h,sub_self])
    have nπ:(γ t).2≠Real.pi:=by
      intro E
      rcases hc with h|h
      · exact noB (by rw [E,h,sub_zero])
      · exact noA (E.trans h.symm)
    exact ⟨lt_of_le_of_ne (img t).2.1 n0.symm,lt_of_le_of_ne (img t).2.2 nπ⟩
  let Y:=fun t:ℝ=>(γ t).2
  have ycont:ContinuousOn Y (Icc 0 L):=by
    have lips:LipschitzOnWith ⟨C,C0.le⟩ (fun t=>Real.cos (Y t)) (Icc 0 L):=
      LipschitzOnWith.of_dist_le_mul fun s hs t ht=>by
        have H:=height_calibration (μ:=S.μ) Real.pi_pos.le C0 WC density (img t) (img s)
        change |Real.cos (Y s)-Real.cos (Y t)|≤C*d (γ t) (γ s) at H
        rw [iso t ht s hs,abs_sub_comm t s] at H
        exact H
    refine (Real.continuous_arccos.comp_continuousOn lips.continuousOn).congr ?_
    intro t _;exact (Real.arccos_cos (img t).2.1 (img t).2.2).symm
  have yc':ContinuousOn Y (Ioc 0 L):=ycont.mono (fun t ht=>⟨ht.1.le,ht.2⟩)
  let C':=(S.μ⁻¹+2*Real.pi)*C
  have C'0:0≤C':=mul_nonneg (add_nonneg (inv_nonneg.mpr S.μ_pos.le) (by positivity)) C0.le
  have Hc:ContinuousOn (fun t=>horizontalRodTest (γ t)) (Icc 0 L):=by
    have Li:LipschitzOnWith ⟨C',C'0⟩ (fun t=>horizontalRodTest (γ t)) (Icc 0 L):=
      LipschitzOnWith.of_dist_le_mul fun s hs t ht=>by
        have Q:=horizontal_rod_calibration S.μ_pos C0 WC density (img t) (img s)
        change |horizontalRodTest (γ s)-horizontalRodTest (γ t)|≤C'*d (γ t) (γ s) at Q
        rw [iso t ht s hs,abs_sub_comm t s] at Q
        exact Q
    exact Li.continuousOn
  have xc:ContinuousOn (fun t=>(γ t).1) (Ioc 0 L):=by
    have V(t:ℝ)(ht:t∈Ioc 0 L):(Real.sin (Y t))^2≠0:=
      pow_ne_zero _ (Real.sin_pos_of_pos_of_lt_pi (yreg t ht).1 (yreg t ht).2).ne'
    refine ((Hc.mono (fun t ht=>⟨ht.1.le,ht.2⟩)).div ((Real.continuous_sin.comp_continuousOn yc').pow 2) V).congr ?_
    intro t ht;unfold horizontalRodTest
    exact (mul_div_cancel_right₀ _ (V t ht)).symm
  have kreg:=native_area_k_regular S T
  have left:∀x y:ℝ,y∈Ioo (0:ℝ) Real.pi→F.k (2*0-x,y)=F.k (x,y):=
    fun x y _=>native_area_k_left S T x y
  have right:∀x y:ℝ,y∈Ioo (0:ℝ) Real.pi→F.k (2*Real.pi-x,y)=F.k (x,y):=
    fun x y _=>native_area_k_right S T x y
  have pos:∀z∈Icc (0:ℝ) Real.pi×ˢIoo 0 Real.pi,0<F.axial z:=fun z hz=>
    mul_pos (Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2) (vProfile_pos S z)
  have jets(t:ℝ)(ht:t∈Ioo 0 L):ContDiffAt ℝ ∞ γ t∧
      areaMetric S.μ F (γ t) (deriv γ t) (deriv γ t)=1∧
      HasDerivAt (deriv γ) (conformalAcceleration S.μ F.k (γ t) (deriv γ t)) t:=
    rectangular_regular_geodesic S.μ_pos Real.pi_pos Real.pi_pos isOpen_Ioo hF
      kreg pos left right (fun t _=>img t)
      (fun s hs t ht=>iso s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht)) ht
      (yreg t ⟨ht.1,ht.2.le⟩)
  have smooth:ContDiffOn ℝ ∞ γ (Ioo 0 L):=fun t ht=>(jets t ht).1.contDiffWithinAt
  have atEnd(e:ℝ)(all:∀t∈Ioo 0 L,(γ t).1=e):p.1=e:=by
    have win:∀ᶠ t in 𝓝[<] L,t∈Ioo 0 L:=
      inter_mem ((eventually_gt_nhds L0).filter_mono nhdsWithin_le_nhds) self_mem_nhdsWithin
    have T:Tendsto id (𝓝[<] L) (𝓝[Ioc 0 L] L):=
      tendsto_nhdsWithin_iff.mpr ⟨continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds,
        win.mono fun t ht=>⟨ht.1,ht.2.le⟩⟩
    have Xt:=((xc L ⟨L0,le_rfl⟩).tendsto.comp T)
    have Xp:Tendsto (fun t=>(γ t).1) (𝓝[<] L) (𝓝 p.1):=by simpa only [Function.comp_id,endp] using Xt
    have Ax:(fun t=>(γ t).1)=ᶠ[𝓝[<] L] fun _=>e:=win.mono all
    exact tendsto_nhds_unique (Xp.congr' Ax) tendsto_const_nhds
  have xleft(t:ℝ)(ht:t∈Ioo 0 L):0<(γ t).1:=by
    by_contra! bad
    have E:(γ t).1=0:=le_antisymm bad (img t).1.1
    have H:=reflected_horizon_coordinate_rigid kreg left isOpen_Ioo (convex_Ioo 0 L).isPreconnected
      smooth (fun s hs=>yreg s ⟨hs.1,hs.2.le⟩) (fun s hs=>(jets s hs).2.2)
      (Or.inl (fun s _=>(img s).1.1)) ht E
    exact Real.pi_pos.ne' (atEnd 0 H)
  by_cases touch:∃t∈Ioo 0 L,(γ t).1=Real.pi
  · obtain ⟨t,ht,e⟩:=touch
    have H:=reflected_horizon_coordinate_rigid kreg right isOpen_Ioo (convex_Ioo 0 L).isPreconnected
      smooth (fun s hs=>yreg s ⟨hs.1,hs.2.le⟩) (fun s hs=>(jets s hs).2.2)
      (Or.inr (fun s _=>(img s).1.2)) ht e
    let W:=fun t:ℝ=>meridianDensity S (Real.pi,t)
    have Wc:Continuous W:=(meridianDensity_smooth S).continuous.comp (continuous_const.prodMk continuous_id)
    have dy(t:ℝ)(ht:t∈Ioo 0 L):HasDerivAt Y (deriv γ t).2 t:=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        ((jets t ht).1.differentiableAt (by simp)).hasDerivAt
    have energy(t:ℝ)(ht:t∈Ioo 0 L):W (Y t)^2*(deriv Y t)^2=1:=by
      have DX:HasDerivAt (fun s=>(γ s).1) (deriv γ t).1 t:=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
          ((jets t ht).1.differentiableAt (by simp)).hasDerivAt
      have D:(deriv γ t).1=0:=DX.unique ((hasDerivAt_const t Real.pi).congr_of_eventuallyEq
        ((show ∀ᶠ s in 𝓝 t,s∈Ioo 0 L from isOpen_Ioo.mem_nhds ht).mono fun s hs=>H s hs))
      have G:γ t=(Real.pi,Y t):=Prod.ext (H t ht) rfl
      have P:0<F.axial (γ t):=pos _ ⟨(img t).1,yreg t ⟨ht.1,ht.2.le⟩⟩
      have U:Real.exp (F.k (γ t))=completionDensity F (γ t):=by
        change Real.exp (F.conformal (γ t)+Real.log (F.axial (γ t)))=_
        rw [Real.exp_add,Real.exp_log P,completionDensity,mul_comm]
      have M:areaScale F (γ t)=W (Y t)^2:=by
        unfold areaScale
        rw [show 2*F.k (γ t)=F.k (γ t)+F.k (γ t) by ring,Real.exp_add,U,G,pow_two]
        rfl
      have A:=(jets t ht).2.1
      unfold areaMetric at A
      rw [M,D] at A
      rw [(dy t ht).deriv]
      simpa [pow_two] using A
    left
    change L=_
    exact vertical_horizon_length_abs L0 Wc ycont y0 (congrArg Prod.snd endp)
      (fun t ht=>(dy t ht).differentiableAt) energy
  · have inside:MapsTo γ (Ioo 0 L) Exterior:=fun t ht=>
      ⟨⟨xleft t ht,lt_of_le_of_ne (img t).1.2 (fun h=>touch ⟨t,ht,h⟩)⟩,yreg t ⟨ht.1,ht.2.le⟩⟩
    have ylim:Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 c):=by
      have w:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 L:=
        inter_mem self_mem_nhdsWithin ((eventually_lt_nhds L0).filter_mono nhdsWithin_le_nhds)
      have win:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Icc 0 L:=w.mono fun _ h=>Ioo_subset_Icc_self h
      have H:Tendsto id (𝓝[>] (0:ℝ)) (𝓝[Icc 0 L] (0:ℝ)):=
        tendsto_nhdsWithin_iff.mpr ⟨continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds,win⟩
      simpa only [Y,y0,Function.comp_id] using ((ycont 0 ⟨le_rfl,L0.le⟩).tendsto.comp H)
    exact False.elim (native_interior_rod_horizon_arc_impossible S T hJ L0 hc (fun t _=>img t)
      inside (by rw [endp]) (by rw [endp];exact py) ylim (fun t ht=>(data t (Ioo_subset_Icc_self ht)).1) iso)


/-- The northern and southern distance alternatives in the orientation
used in the horizon index argument, before identifying the pole distance
with the smaller horizon length. -/
theorem native_right_horizon_distance_pair
    (S:Space)(T:GlobalTwist S)(hJ:T.J≠0){y:ℝ}(hy:y∈Icc (0:ℝ) Real.pi):
    let d:=finiteAreaDistance S.μ (nativeAreaFields S T) Dπ
    let f:=d (0,0) (Real.pi,y)
    let g:=d (0,Real.pi) (Real.pi,y)
    let m:=d (0,0) (0,Real.pi)
    let s:=∫z in (0:ℝ)..y,meridianDensity S (Real.pi,z)
    let a:=∫z in (0:ℝ)..Real.pi,meridianDensity S (Real.pi,z)
    (f=s∨f=m+g)∧(g=a-s∨g=m+f):=by
  dsimp only
  let W:=fun z:ℝ=>meridianDensity S (Real.pi,z)
  have WC:Continuous W:=(meridianDensity_smooth S).continuous.comp (continuous_const.prodMk continuous_id)
  have W0(z:ℝ)(hz:z∈Icc (0:ℝ) Real.pi):0≤W z:=by
    change 0≤S.V (Real.pi,z)*Real.exp (S.a (Real.pi,z))
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
    exact mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2)
      (vProfile_pos S _).le) (Real.exp_pos _).le
  have N:0≤∫z in (0:ℝ)..y,W z:=
    intervalIntegral.integral_nonneg hy.1 (fun z hz=>W0 z ⟨hz.1,hz.2.trans hy.2⟩)
  have P:0≤∫z in y..Real.pi,W z:=
    intervalIntegral.integral_nonneg hy.2 (fun z hz=>W0 z ⟨hy.1.trans hz.1,hz.2⟩)
  have A:|∫z in Real.pi..y,W z|=(∫z in (0:ℝ)..Real.pi,W z)-(∫z in (0:ℝ)..y,W z):=by
    rw [intervalIntegral.integral_symm,abs_neg,abs_of_nonneg P]
    have H:(∫z in (0:ℝ)..y,W z)+(∫z in y..Real.pi,W z)=(∫z in (0:ℝ)..Real.pi,W z):=
      intervalIntegral.integral_add_adjacent_intervals (WC.intervalIntegrable 0 y) (WC.intervalIntegrable y Real.pi)
    linarith only [H]
  have lo:=native_horizon_axis_distance_dichotomy S T hJ (c:=0) (Or.inl rfl) hy
  have up:=native_horizon_axis_distance_dichotomy S T hJ (c:=Real.pi) (Or.inr rfl) hy
  dsimp only at lo up
  dsimp only [W] at N A
  constructor
  · simpa only [sub_zero,abs_of_nonneg N] using lo
  · have E:=rod_distance_symmetric S.μ (nativeAreaFields S T) (0,Real.pi) (0,0)
    simpa only [sub_self,A,E] using up

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
