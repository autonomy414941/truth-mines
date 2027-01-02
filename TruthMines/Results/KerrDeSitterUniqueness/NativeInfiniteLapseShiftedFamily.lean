/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteLapseEndpointLeaf
import all TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteLapseEndpointLeaf
import all TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeInfiniteStripOpticalFamily
import all TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalRectangularStrip
import Mathlib.Tactic

/-! A genuine short optical family at an admitted affine endpoint.
The same native exponential map is translated in time, without
choosing a new geodesic family. The endpoint's actual unit and
orthogonal data are propagated by the native energy and Gauss
cross-pair derivatives. Reflection ODE uniqueness and the compact
strip argument preserve its closed and principal images. No phase
admission, subsequent rigidity, or global continuation is assumed
or asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter Function Metric Bundle
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

local notation "Plane" => OrbitPlane
local notation "I₂" => 𝓘(ℝ,Plane)
local notation "D∞" => infiniteAreaStrip
local notation "Ω∞" => (Set.prod (univ:Set ℝ) (Ioo 0 Real.pi))
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

/-- Time translation of the same actual parameter plane. -/
def opticalTimeShift (τ:ℝ)(z:Plane):Plane:=(z.1,τ+z.2)

theorem opticalTimeShift_eq_add (τ:ℝ)(z:Plane):opticalTimeShift τ z=z+(0,τ):=by
  ext <;> simp [opticalTimeShift,add_comm]

theorem opticalTimeShift_smooth (τ:ℝ):ContDiff ℝ ∞ (opticalTimeShift τ):=
  contDiff_fst.prodMk (contDiff_const.add contDiff_snd)

/-- Translation commutes with actual coordinate differentiation,
including the total Fréchet derivative convention. -/
theorem orbitD_opticalTimeShift (τ:ℝ)(i:OrbitSlot)(f:Plane→ℝ)(z:Plane):
    orbitD i (f∘opticalTimeShift τ) z=orbitD i f (opticalTimeShift τ z):=by
  unfold orbitD
  rw [show f∘opticalTimeShift τ=(fun p=>f (p+(0,τ))) from
    funext (fun p=>congrArg f (opticalTimeShift_eq_add τ p)),
    fderiv_comp_add_right,opticalTimeShift_eq_add]

theorem planeD_opticalTimeShift (τ:ℝ)(i:OrbitSlot)(φ:Plane→Plane)(z:Plane):
    planeD i (φ∘opticalTimeShift τ) z=planeD i φ (opticalTimeShift τ z):=by
  unfold planeD
  exact Prod.ext (orbitD_opticalTimeShift τ i (fun p=>(φ p).1) z)
    (orbitD_opticalTimeShift τ i (fun p=>(φ p).2) z)

theorem planeDD_opticalTimeShift (τ:ℝ)(i j:OrbitSlot)(φ:Plane→Plane)(z:Plane):
    planeD i (planeD j (φ∘opticalTimeShift τ)) z=
      planeD i (planeD j φ) (opticalTimeShift τ z):=by
  rw [show planeD j (φ∘opticalTimeShift τ)=(planeD j φ)∘opticalTimeShift τ from
    funext (planeD_opticalTimeShift τ j φ),planeD_opticalTimeShift]

/-- The actual admitted native family's acceleration, on its original
open exponential domain. This is obtained from its own maximal
geodesics and native connection, rather than from a new family. -/
theorem native_optical_family_acceleration {b:Plane→ℝ}(bs:ContDiff ℝ ∞ b)
    (D:CovariantDerivative I₂ Plane (TangentSpace I₂ : Plane→Type))
    (hr:∀U:Set Plane,IsOpen U→ContMDiffCovariantDerivativeOn Plane ∞ D.toFun U)
    (hmD:(conformalRiemannianMetric (μ:=1) (by norm_num) b bs).Compatible D)(htD:D.torsion=0)
    {q n:ℝ→Plane}{J I:Set ℝ}(Jo:IsOpen J)(Io:IsOpen I)
    (dom:J×ˢI⊆geodesicFamilyDomain D hr q n)
    (smooth:ContDiffOn ℝ ∞ (geodesicNormalFamily D hr q n) (J×ˢI)):
    let φ:=geodesicNormalFamily D hr q n
    ∀z∈J×ˢI,planeD 1 (planeD 1 φ) z=conformalAcceleration 1 b (φ z) (planeD 1 φ z):=by
  dsimp only
  let φ:=geodesicNormalFamily D hr q n
  let gam:=fun s=>maximalGeodesic D hr (planeTangent (q s) (n s))
  have reg(z:Plane)(hz:z∈J×ˢI):ContDiffAt ℝ 2 φ z:=
    (smooth.contDiffAt ((Jo.prod Io).mem_nhds hz)).of_le (by simp)
  have rad(s t:ℝ)(hs:s∈J)(ht:t∈I):
      t∈geodesicTimeDomain D hr (planeTangent (q s) (n s))∧φ (s,t)=gam s t:=
    family_radial D hr q n (z:=(s,t)) (dom ⟨hs,ht⟩)
  have dEq(s t:ℝ)(hs:s∈J)(ht:t∈I):deriv (gam s) t=planeD 1 φ (s,t):=by
    have E:gam s=ᶠ[𝓝 t] fun u=>φ (s,u):=
      (show ∀ᶠ u in 𝓝 t,u∈I from Io.mem_nhds ht).mono (fun u hu=>(rad s u hs hu).2.symm)
    exact ((planeD_time_section ((reg (s,t) ⟨hs,ht⟩).differentiableAt (by norm_num))).congr_of_eventuallyEq E).deriv
  intro z hz
  let s:=z.1
  let t:=z.2
  have r:=rad s t hz.1 hz.2
  have A:=native_conformal_geodesic_acceleration (μ:=1) (by norm_num) b bs D hmD htD
    (maximalGeodesic_spec D hr (planeTangent (q s) (n s))).1 r.1
  change HasDerivAt (deriv (gam s)) (conformalAcceleration 1 b (gam s t) (deriv (gam s) t)) t at A
  have E:deriv (gam s)=ᶠ[𝓝 t] fun u=>planeD 1 φ (s,u):=
    (show ∀ᶠ u in 𝓝 t,u∈I from Io.mem_nhds hz.2).mono (fun u hu=>dEq s u hz.1 hu)
  have V:=planeD_time_section ((planeD_regular (reg (s,t) hz) 1).differentiableAt (by norm_num))
  have T:=V.congr_of_eventuallyEq E
  rw [←r.2,dEq s t hz.1 hz.2] at A
  exact T.unique A

/-- The compact strip argument requires only the true horizontal
velocity at the two axes, not a newly normalized initial normal. -/
theorem shrink_optical_infinite_strip_horizontal_endpoints {μ ε:ℝ}(ε0:0<ε){b:Plane→ℝ}
    (bs:ContDiff ℝ ∞ b)
    {β:ℝ→Plane}{φ:Plane→Plane}{O:Set Plane} {J:Set ℝ}
    (Jo:IsOpen J)(sub:Icc (0:ℝ) 1⊆J)(Oo:IsOpen O)
    (Oim:MapsTo β (Icc 0 1) O)(inner:MapsTo β (Ioo 0 1) Ω∞)
    (β0:(β 0).2=0)(β1:(β 1).2=Real.pi)
    (even0:(fun p:Plane=>b (p.1,2*0-p.2))=ᶠ[𝓝 (β 0)] b)
    (evenπ:(fun p:Plane=>b (p.1,2*Real.pi-p.2))=ᶠ[𝓝 (β 1)] b)
    (dy0:0<(deriv β 0).2)
    (dy1:0<(deriv β 1).2)
    (nz:∀s∈Icc 0 1,deriv β s≠0)
    (φs:ContDiffOn ℝ 3 φ (J×ˢIoo (-ε) ε))
    (init:∀s∈J,φ (s,0)=β s∧planeD 0 φ (s,0)=deriv β s)
    (N0:(planeD 1 φ (0,0)).2=0)(N1:(planeD 1 φ (1,0)).2=0)
    (acc:∀z∈J×ˢIoo (-ε) ε,
      planeD 1 (planeD 1 φ) z=conformalAcceleration μ b (φ z) (planeD 1 φ z)):
    ∃δ:ℝ,0<δ∧δ≤ε∧
      (∀t∈Ioo (-δ) δ,(φ (0,t)).2=0∧(φ (1,t)).2=Real.pi)∧
      MapsTo φ (Icc 0 1×ˢIoo (-δ) δ) D∞∧
      MapsTo φ (Ioo 0 1×ˢIoo (-δ) δ) Ω∞∧
      MapsTo φ (Icc 0 1×ˢIoo (-δ) δ) O∧
      (∀z∈Icc 0 1×ˢIoo (-δ) δ,planeD 0 φ z≠0) := by
  let I:=Ioo (-ε) ε
  let W:=J×ˢI
  have Wo:IsOpen W:=Jo.prod isOpen_Ioo
  have t0:(0:ℝ)∈I:=⟨neg_lt_zero.mpr ε0,ε0⟩
  have j0:(0:ℝ)∈J:=sub ⟨le_rfl,zero_le_one⟩
  have j1:(1:ℝ)∈J:=sub ⟨zero_le_one,le_rfl⟩
  have reg(z:Plane)(hz:z∈W):ContDiffAt ℝ 2 φ z:=(φs.contDiffAt (Wo.mem_nhds hz)).of_le (by norm_num)
  have sc(z:Plane)(hz:z∈W):ContinuousAt (planeD 0 φ) z:=(planeD_regular (reg z hz) 0).continuousAt
  have SC:ContinuousOn (planeD 0 φ) W:=fun z hz=>(sc z hz).continuousWithinAt
  have nativeJets(s:ℝ)(hs:s∈J):∀ᶠ t in 𝓝 (0:ℝ),
      HasDerivAt (fun u=>φ (s,u)) (planeD 1 φ (s,t)) t∧
      HasDerivAt (fun u=>planeD 1 φ (s,u))
        (conformalAcceleration μ b (φ (s,t)) (planeD 1 φ (s,t))) t:=by
    filter_upwards [isOpen_Ioo.mem_nhds t0] with t ht
    refine ⟨planeD_time_section ((reg (s,t) ⟨hs,ht⟩).differentiableAt (by norm_num)),?_⟩
    rw [←acc (s,t) ⟨hs,ht⟩]
    exact planeD_time_section ((planeD_regular (reg (s,t) ⟨hs,ht⟩) 1).differentiableAt (by norm_num))
  have Y0:(φ (0,0)).2=0:=by rw [(init 0 j0).1,β0]
  have Y1:(φ (1,0)).2=Real.pi:=by rw [(init 1 j1).1,β1]
  have E0:=optical_axis_geodesic_stays_germ bs (edge:=0)
    (by rw [(init 0 j0).1];exact even0) (nativeJets 0 j0) Y0 N0
  have E1:=optical_axis_geodesic_stays_germ bs (edge:=Real.pi)
    (by rw [(init 1 j1).1];exact evenπ) (nativeJets 1 j1) Y1 N1
  have edges:∀ᶠ t in 𝓝 (0:ℝ),(φ (0,t)).2=0∧(φ (1,t)).2=Real.pi:=E0.and E1
  obtain ⟨ηe,ηe0,he⟩:=Metric.mem_nhds_iff.mp edges
  let V:=W∩φ⁻¹' O
  have Vo:IsOpen V:=φs.continuousOn.isOpen_inter_preimage Wo Oo
  let V':=V∩{z:Plane|planeD 0 φ z≠0}
  have V'o:IsOpen V':=(SC.mono inter_subset_left).isOpen_inter_preimage Vo
    (isOpen_compl_singleton (x:=(0:Plane)))
  have K:Icc (0:ℝ) 1×ˢ({0}:Set ℝ)⊆V':=by
    intro z hz
    have z0:z.2=0:=hz.2
    have zs:z.1∈J:=sub hz.1
    have zE:z=(z.1,0):=Prod.ext rfl z0
    refine ⟨⟨⟨zs,z0 ▸ t0⟩,?_⟩,?_⟩
    · change φ z∈O
      rw [zE,(init z.1 zs).1]
      exact Oim hz.1
    · change planeD 0 φ z≠0
      rw [zE,(init z.1 zs).2]
      exact nz z.1 hz.1
  obtain ⟨ηx,ηx0,hx⟩:=compact_time_strip V'o K
  have D0:(planeD 0 φ (0,0)).2>0:=by rw [(init 0 j0).2];exact dy0
  have D1:(planeD 0 φ (1,0)).2>0:=by rw [(init 1 j1).2];exact dy1
  have near0:∀ᶠ z in 𝓝 ((0,0):Plane),z∈W∧0<(planeD 0 φ z).2∧(φ z).2<Real.pi:=
    (show ∀ᶠ z in 𝓝 ((0,0):Plane),z∈W from Wo.mem_nhds ⟨j0,t0⟩).and
      (((sc (0,0) ⟨j0,t0⟩).snd.tendsto.eventually (eventually_gt_nhds D0)).and
        ((reg (0,0) ⟨j0,t0⟩).continuousAt.snd.tendsto.eventually (eventually_lt_nhds (by rw [Y0];exact Real.pi_pos))))
  have near1:∀ᶠ z in 𝓝 ((1,0):Plane),z∈W∧0<(planeD 0 φ z).2∧0<(φ z).2:=
    (show ∀ᶠ z in 𝓝 ((1,0):Plane),z∈W from Wo.mem_nhds ⟨j1,t0⟩).and
      (((sc (1,0) ⟨j1,t0⟩).snd.tendsto.eventually (eventually_gt_nhds D1)).and
        ((reg (1,0) ⟨j1,t0⟩).continuousAt.snd.tendsto.eventually (eventually_gt_nhds (by rw [Y1];exact Real.pi_pos))))
  obtain ⟨r0,r0p,R0⟩:=Metric.mem_nhds_iff.mp near0
  obtain ⟨r1,r1p,R1⟩:=Metric.mem_nhds_iff.mp near1
  let d:=min (1/4:ℝ) (min (r0/2) (r1/2))
  have d0:0<d:=lt_min (by norm_num) (lt_min (half_pos r0p) (half_pos r1p))
  have d1:d≤1/4:=min_le_left _ _
  have dR0:d<r0:=((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self r0p)
  have dR1:d<r1:=((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self r1p)
  let Vmid:=W∩φ⁻¹' (univ×ˢIoo (0:ℝ) Real.pi)
  have Vmo:IsOpen Vmid:=φs.continuousOn.isOpen_inter_preimage Wo (isOpen_univ.prod isOpen_Ioo)
  have middle:Icc d (1-d)×ˢ({0}:Set ℝ)⊆Vmid:=by
    intro z hz
    have z0:z.2=0:=hz.2
    have ti:z.1∈Ioo (0:ℝ) 1:=⟨d0.trans_le hz.1.1,hz.1.2.trans_lt (sub_lt_self _ d0)⟩
    have zs:z.1∈J:=sub (Ioo_subset_Icc_self ti)
    refine ⟨⟨zs,z0 ▸ t0⟩,⟨mem_univ _,?_⟩⟩
    rw [show z=(z.1,0) from Prod.ext rfl z0,(init z.1 zs).1]
    exact (inner ti).2
  obtain ⟨ηm,ηm0,hm⟩:=compact_time_strip Vmo middle
  let δ:=min (ε/2) (min d (min ηe (min ηx ηm)))
  have δ0:0<δ:=lt_min (half_pos ε0) (lt_min d0 (lt_min ηe0 (lt_min ηx0 ηm0)))
  have δε:δ≤ε:=(min_le_left _ _).trans (half_le_self ε0.le)
  have δd:δ≤d:=(min_le_right _ _).trans (min_le_left _ _)
  have δe:δ≤ηe:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have δx:δ≤ηx:=(min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have δm:δ≤ηm:=(min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have smaller(r:ℝ)(hr:δ≤r){t:ℝ}(ht:t∈Ioo (-δ) δ):t∈Ioo (-r) r:=
    ⟨(neg_le_neg hr).trans_lt ht.1,ht.2.trans_le hr⟩
  have edge(t:ℝ)(ht:t∈Ioo (-δ) δ):(φ (0,t)).2=0∧(φ (1,t)).2=Real.pi:=
    he (by rw [mem_ball,Real.dist_eq,sub_zero,abs_lt];exact smaller ηe δe ht)
  have hor(s t:ℝ)(hs:s∈Icc 0 1)(ht:t∈Ioo (-δ) δ):φ (s,t)∈O∧planeD 0 φ (s,t)≠0:=
    let H:=hx ⟨hs,smaller ηx δx ht⟩
    ⟨H.1.2,H.2⟩
  have Lside(s t:ℝ)(hs:s∈Icc 0 d)(ht:t∈Ioo (-δ) δ):
      (s,t)∈W∧0<(planeD 0 φ (s,t)).2∧(φ (s,t)).2<Real.pi:=by
    apply R0
    rw [mem_ball,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hs.1,max_lt_iff]
    exact ⟨hs.2.trans_lt dR0,(abs_lt.mpr (smaller d δd ht)).trans dR0⟩
  have Rside(s t:ℝ)(hs:s∈Icc (1-d) 1)(ht:t∈Ioo (-δ) δ):
      (s,t)∈W∧0<(planeD 0 φ (s,t)).2∧0<(φ (s,t)).2:=by
    apply R1
    rw [mem_ball,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hs.2),max_lt_iff]
    exact ⟨by linarith only [hs.1,dR1],(abs_lt.mpr (smaller d δd ht)).trans dR1⟩
  have leftY(s t:ℝ)(hs:s∈Ioo 0 1)(sd:s≤d)(ht:t∈Ioo (-δ) δ):0<(φ (s,t)).2:=by
    let f:=fun u:ℝ=>(φ (u,t)).2
    have D(u:ℝ)(hu:u∈Icc 0 s):HasDerivAt f (planeD 0 φ (u,t)).2 u:=
      (planeD_space_section ((reg (u,t) (Lside u t ⟨hu.1,hu.2.trans sd⟩ ht).1).differentiableAt (by norm_num))).snd
    have C:ContinuousOn f (Icc 0 s):=fun u hu=>(D u hu).continuousAt.continuousWithinAt
    obtain ⟨u,hu,E⟩:=exists_deriv_eq_slope f hs.1 C (fun u hu=>(D u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt)
    rw [(D u (Ioo_subset_Icc_self hu)).deriv,show f 0=0 from (edge t ht).1,sub_zero,sub_zero] at E
    have P:0<(planeD 0 φ (u,t)).2:=(Lside u t ⟨hu.1.le,hu.2.le.trans sd⟩ ht).2.1
    rw [E] at P
    exact (div_pos_iff_of_pos_right hs.1).mp P
  have rightY(s t:ℝ)(hs:s∈Ioo 0 1)(sd:1-d≤s)(ht:t∈Ioo (-δ) δ):(φ (s,t)).2<Real.pi:=by
    let f:=fun u:ℝ=>(φ (u,t)).2
    have D(u:ℝ)(hu:u∈Icc s 1):HasDerivAt f (planeD 0 φ (u,t)).2 u:=
      (planeD_space_section ((reg (u,t) (Rside u t ⟨sd.trans hu.1,hu.2⟩ ht).1).differentiableAt (by norm_num))).snd
    have C:ContinuousOn f (Icc s 1):=fun u hu=>(D u hu).continuousAt.continuousWithinAt
    obtain ⟨u,hu,E⟩:=exists_deriv_eq_slope f hs.2 C (fun u hu=>(D u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt)
    rw [(D u (Ioo_subset_Icc_self hu)).deriv,show f 1=Real.pi from (edge t ht).2] at E
    have P:0<(planeD 0 φ (u,t)).2:=(Rside u t ⟨sd.trans hu.1.le,hu.2.le⟩ ht).2.1
    rw [E] at P
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hs.2)).mp P)
  have Yin(s t:ℝ)(hs:s∈Ioo 0 1)(ht:t∈Ioo (-δ) δ):(φ (s,t)).2∈Ioo 0 Real.pi:=by
    by_cases l:s≤d
    · exact ⟨leftY s t hs l ht,(Lside s t ⟨hs.1.le,l⟩ ht).2.2⟩
    · by_cases r:1-d≤s
      · exact ⟨(Rside s t ⟨r,hs.2.le⟩ ht).2.2,rightY s t hs r ht⟩
      · exact (hm ⟨⟨(not_le.mp l).le,(not_le.mp r).le⟩,smaller ηm δm ht⟩).2.2
  have Yclosed(s t:ℝ)(hs:s∈Icc 0 1)(ht:t∈Ioo (-δ) δ):(φ (s,t)).2∈Icc 0 Real.pi:=by
    rcases eq_or_lt_of_le hs.1 with z|p
    · subst s;rw [(edge t ht).1];exact ⟨le_rfl,Real.pi_pos.le⟩
    rcases eq_or_lt_of_le hs.2 with z|q
    · subst s;rw [(edge t ht).2];exact ⟨Real.pi_pos.le,le_rfl⟩
    exact Ioo_subset_Icc_self (Yin s t ⟨p,q⟩ ht)
  refine ⟨δ,δ0,δε,edge,?_,?_,?_,?_⟩
  · intro z hz
    exact ⟨mem_univ _,Yclosed z.1 z.2 hz.1 hz.2⟩
  · intro z hz
    exact ⟨mem_univ _,Yin z.1 z.2 hz.1 hz.2⟩
  · exact fun z hz=>(hor z.1 z.2 hz.1 hz.2).1
  · exact fun z hz=>(hor z.1 z.2 hz.1 hz.2).2

/-- The prescribed optical family's unit and cross pair propagate
from any critical time in the same open smooth family. -/
private theorem optical_pairs_from_time_zero {b:Plane→ℝ}(bs:ContDiff ℝ ∞ b)
    {φ:Plane→Plane}{J:Set ℝ}{ε:ℝ}(Jo:IsOpen J)(Jsub:Icc (0:ℝ) 1⊆J)(ε0:0<ε)
    (φs:ContDiffOn ℝ 3 φ (J×ˢIoo (-ε) ε))
    (acc:∀z∈J×ˢIoo (-ε) ε,planeD 1 (planeD 1 φ) z=conformalAcceleration 1 b (φ z) (planeD 1 φ z))
    (iniU:∀s∈Icc (0:ℝ) 1,conformalAreaPair 1 b (φ (s,0)) (planeD 1 φ (s,0)) (planeD 1 φ (s,0))=1)
    (iniO:∀s∈Icc (0:ℝ) 1,conformalAreaPair 1 b (φ (s,0)) (planeD 0 φ (s,0)) (planeD 1 φ (s,0))=0):
    (∀z∈Icc (0:ℝ) 1×ˢIoo (-ε) ε,conformalAreaPair 1 b (φ z) (planeD 1 φ z) (planeD 1 φ z)=1)∧
    (∀z∈Icc (0:ℝ) 1×ˢIoo (-ε) ε,conformalAreaPair 1 b (φ z) (planeD 0 φ z) (planeD 1 φ z)=0):=by
  let I:=Ioo (-ε) ε
  let W:=J×ˢI
  let K:=Icc (0:ℝ) 1
  let Ki:=Ioo (0:ℝ) 1
  have Wo:IsOpen W:=Jo.prod isOpen_Ioo
  have zI:(0:ℝ)∈I:=⟨neg_lt_zero.mpr ε0,ε0⟩
  have reg(z:Plane)(hz:z∈W):ContDiffAt ℝ 2 φ z:=
    (φs.contDiffAt (Wo.mem_nhds hz)).of_le (by norm_num)
  let E:=fun z:Plane=>conformalAreaPair 1 b (φ z) (planeD 1 φ z) (planeD 1 φ z)
  let P:=fun z:Plane=>conformalAreaPair 1 b (φ z) (planeD 0 φ z) (planeD 1 φ z)
  have pairD(z:Plane)(hz:z∈W)(i j:OrbitSlot):
      DifferentiableAt ℝ (fun q=>conformalAreaPair 1 b (φ q) (planeD i φ q) (planeD j φ q)) z:=by
    have da:ContDiffAt ℝ 1 (fun q=>b (φ q)) z:=
      (bs.contDiffAt.of_le (by simp)).comp z ((reg z hz).of_le (by norm_num))
    have di:=planeD_regular (reg z hz) i
    have dj:=planeD_regular (reg z hz) j
    simp only [conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply,one_pow,one_mul]
    exact (((contDiffAt_const.mul da).exp).mul ((di.fst.mul dj.fst).add (di.snd.mul dj.snd))).differentiableAt (by norm_num)
  have Ec(z:Plane)(hz:z∈W):orbitD 1 E z=0:=
    optical_time_energy_derivative one_ne_zero (reg z hz) (bs.differentiable (by simp) _) (acc z hz)
  have unit(z:Plane)(hz:z∈K×ˢI):E z=1:=by
    let s:=z.1
    let t:=z.2
    have Dd(u:ℝ)(hu:u∈I):HasDerivAt (fun u=>E (s,u)) 0 u:=by
      rw [←Ec (s,u) ⟨Jsub hz.1,hu⟩]
      exact orbitD_time_section (pairD (s,u) ⟨Jsub hz.1,hu⟩ 1 1)
    have H:=Convex.norm_image_sub_le_of_norm_deriv_le (s:=I) (C:=0) (f:=fun u=>E (s,u))
      (fun u hu=>(Dd u hu).differentiableAt)
      (fun u hu=>by rw [(Dd u hu).deriv,norm_zero])
      (convex_Ioo _ _) zI hz.2
    have Q:E (s,t)=E (s,0):=sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using H) (norm_nonneg _)))
    exact Q.trans (iniU s hz.1)
  have Pc(z:Plane)(hz:z∈Ki×ˢI):orbitD 1 P z=0:=by
    have hz':z∈W:=⟨Jsub (Ioo_subset_Icc_self hz.1),hz.2⟩
    have H:=geodesic_family_cross_pair one_ne_zero (reg z hz') (bs.differentiable (by simp) _) (acc z hz')
    change orbitD 1 P z=(1/2)*orbitD 0 E z at H
    have E0:E=ᶠ[𝓝 z] fun _=>(1:ℝ):=
      (show ∀ᶠ w in 𝓝 z,w∈Ki×ˢI from (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz).mono
        (fun w hw=>unit w ⟨Ioo_subset_Icc_self hw.1,hw.2⟩)
    have Q:orbitD 0 E z=0:=by
      change directional (planarBasis 0) E z=0
      rw [directional_congr _ E0,directional_const]
    rw [H,Q,mul_zero]
  have orthI(z:Plane)(hz:z∈Ki×ˢI):P z=0:=by
    let s:=z.1
    let t:=z.2
    have Dd(u:ℝ)(hu:u∈I):HasDerivAt (fun u=>P (s,u)) 0 u:=by
      rw [←Pc (s,u) ⟨hz.1,hu⟩]
      exact orbitD_time_section (pairD (s,u) ⟨Jsub (Ioo_subset_Icc_self hz.1),hu⟩ 0 1)
    have H:=Convex.norm_image_sub_le_of_norm_deriv_le (s:=I) (C:=0) (f:=fun u=>P (s,u))
      (fun u hu=>(Dd u hu).differentiableAt)
      (fun u hu=>by rw [(Dd u hu).deriv,norm_zero])
      (convex_Ioo _ _) zI hz.2
    have Q:P (s,t)=P (s,0):=sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using H) (norm_nonneg _)))
    exact Q.trans (iniO s (Ioo_subset_Icc_self hz.1))
  refine ⟨unit,?_⟩
  intro z hz
  have C:ContinuousOn (fun s=>P (s,z.2)) K:=by
    intro s hs
    have cs:ContinuousAt (fun r:ℝ=>(r,z.2)) s:=continuousAt_id.prodMk continuousAt_const
    exact ((pairD (s,z.2) ⟨Jsub hs,hz.2⟩ 0 1).continuousAt.comp
      (f:=fun r:ℝ=>(r,z.2)) (x:=s) cs).continuousWithinAt
  have eq:EqOn (fun s=>P (s,z.2)) (fun _=>0) Ki:=fun s hs=>orthI (s,z.2) ⟨hs,hz.2⟩
  exact (eq.of_subset_closure C continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (0:ℝ)≠1)])) hz.1

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => OrbitPlane
local notation "K" => (Icc (0:ℝ) 1)
local notation "Ki" => (Ioo (0:ℝ) 1)

section Fields
variable {σ U V Y:E₂→ℝ}{φ:Plane→Plane}
local notation "b" => (fun p=>σ (microscopicEuclidean p)-Real.log (U (microscopicEuclidean p)))

/-- The literal density translates with the actual parameter. -/
theorem infiniteLapseFlowDensity_opticalTimeShift (τ:ℝ)(z:Plane):
    infiniteLapseFlowDensity σ U V Y (φ∘opticalTimeShift τ) z=infiniteLapseFlowDensity σ U V Y φ (opticalTimeShift τ z):=by
  unfold infiniteLapseFlowDensity
  rw [planeD_opticalTimeShift]
  rfl

theorem infiniteLapseFlowSquaredSpeed_opticalTimeShift (τ:ℝ)(z:Plane):
    infiniteLapseFlowSquaredSpeed σ U V Y (φ∘opticalTimeShift τ) z=infiniteLapseFlowSquaredSpeed σ U V Y φ (opticalTimeShift τ z):=by
  unfold infiniteLapseFlowSquaredSpeed squaredMeridianSpeed
  rw [planeD_opticalTimeShift]
  rfl

theorem infiniteLapseFlowMean_opticalTimeShift (τ:ℝ)(z:Plane):
    infiniteLapseFlowMean σ U V Y (φ∘opticalTimeShift τ) z=infiniteLapseFlowMean σ U V Y φ (opticalTimeShift τ z):=by
  unfold infiniteLapseFlowMean infiniteLapseFlowExpansion
  rw [show infiniteLapseFlowSquaredSpeed σ U V Y (φ∘opticalTimeShift τ)=
    (infiniteLapseFlowSquaredSpeed σ U V Y φ)∘opticalTimeShift τ from
    funext (infiniteLapseFlowSquaredSpeed_opticalTimeShift (σ:=σ) (U:=U) (V:=V) (Y:=Y) (φ:=φ) τ),
    orbitD_opticalTimeShift]
  rfl

/-- The actual endpoint leaf yields a true short translated family
of the very same map, with the global optical representative used
only for its verified native acceleration and axis reflection.
Actual equality of the germs on the closed strip transfers the
result to the unextended physical fields. -/
theorem infiniteLapseFlow_shifted_optical_family {τ ε D:ℝ}{J:Set ℝ}
    (A:InfiniteLapseEndpointLeaf σ U V Y φ J τ D)
    (Jo:IsOpen J)(Jsub:K⊆J)(hε:0<ε)
    (φs:ContDiffOn ℝ ∞ φ (J×ˢIoo (τ-ε) (τ+ε)))
    {b₀:Plane→ℝ}(bs:ContDiff ℝ ∞ b₀)
    (even0:∀x y:ℝ,b₀ (x,-y)=b₀ (x,y))
    (evenπ:∀x y:ℝ,b₀ (x,2*Real.pi-y)=b₀ (x,y))
    (germ:∀p∈infiniteAreaStrip,b₀=ᶠ[𝓝 p] b)
    (acc:∀z∈J×ˢIoo (τ-ε) (τ+ε),
      planeD 1 (planeD 1 φ) z=conformalAcceleration 1 b₀ (φ z) (planeD 1 φ z)):
    ∃δ:ℝ,0<δ∧δ≤ε∧InfiniteStripOpticalFamily b (fun s=>φ (s,τ)) (φ∘opticalTimeShift τ) δ:=by
  let β:=fun s=>φ (s,τ)
  let I:=Ioo (-ε) ε
  let W:=J×ˢI
  have Wo:IsOpen W:=Jo.prod isOpen_Ioo
  have t0:(0:ℝ)∈I:=⟨neg_lt_zero.mpr hε,hε⟩
  have map(z:Plane)(hz:z∈W):opticalTimeShift τ z∈J×ˢIoo (τ-ε) (τ+ε):=
    ⟨hz.1,by change τ-ε<τ+z.2 ∧ τ+z.2<τ+ε; exact ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩
  have reg:ContDiffOn ℝ 3 (φ∘opticalTimeShift τ) W:=(φs.comp (opticalTimeShift_smooth τ).contDiffOn map).of_le (by simp)
  have geo(z:Plane)(hz:z∈W):planeD 1 (planeD 1 (φ∘opticalTimeShift τ)) z=conformalAcceleration 1 b₀ ((φ∘opticalTimeShift τ) z) (planeD 1 (φ∘opticalTimeShift τ) z):=by
    rw [planeDD_opticalTimeShift,planeD_opticalTimeShift]
    exact acc _ (map z hz)
  have at0(s:ℝ):opticalTimeShift τ (s,0)=(s,τ):=by simp [opticalTimeShift]
  have init(s:ℝ)(hs:s∈J):(φ∘opticalTimeShift τ) (s,0)=β s∧planeD 0 (φ∘opticalTimeShift τ) (s,0)=deriv β s:=by
    have diff:ContDiffAt ℝ 3 (φ∘opticalTimeShift τ) (s,0):=reg.contDiffAt (Wo.mem_nhds ⟨hs,t0⟩)
    have eq:(fun r=>(φ∘opticalTimeShift τ) (r,0))=β:=funext (fun r=>congrArg φ (at0 r))
    refine ⟨congrArg φ (at0 s),?_⟩
    exact ((eq ▸ planeD_space_section (diff.differentiableAt (by norm_num)) :
      HasDerivAt β (planeD 0 (φ∘opticalTimeShift τ) (s,0)) s).deriv).symm
  have N0:(planeD 1 (φ∘opticalTimeShift τ) (0,0)).2=0:=by rw [planeD_opticalTimeShift,at0];exact A.vertical_zero.1
  have N1:(planeD 1 (φ∘opticalTimeShift τ) (1,0)).2=0:=by rw [planeD_opticalTimeShift,at0];exact A.vertical_zero.2
  have iniU(s:ℝ)(hs:s∈K):conformalAreaPair 1 b₀ ((φ∘opticalTimeShift τ) (s,0)) (planeD 1 (φ∘opticalTimeShift τ) (s,0)) (planeD 1 (φ∘opticalTimeShift τ) (s,0))=1:=by
    rw [planeD_opticalTimeShift,show (φ∘opticalTimeShift τ) (s,0)=φ (s,τ) from congrArg φ (at0 s),at0]
    unfold conformalAreaPair
    rw [(germ _ (A.closedImage hs)).self_of_nhds]
    exact A.unit s hs
  have iniO(s:ℝ)(hs:s∈K):conformalAreaPair 1 b₀ ((φ∘opticalTimeShift τ) (s,0)) (planeD 0 (φ∘opticalTimeShift τ) (s,0)) (planeD 1 (φ∘opticalTimeShift τ) (s,0))=0:=by
    rw [planeD_opticalTimeShift,planeD_opticalTimeShift,show (φ∘opticalTimeShift τ) (s,0)=φ (s,τ) from congrArg φ (at0 s),at0]
    unfold conformalAreaPair
    rw [(germ _ (A.closedImage hs)).self_of_nhds]
    exact A.orth s hs
  obtain ⟨unit,orth⟩:=optical_pairs_from_time_zero bs Jo Jsub hε reg geo iniU iniO
  have e0:(fun p:Plane=>b₀ (p.1,2*0-p.2))=ᶠ[𝓝 (β 0)] b₀:=
    Eventually.of_forall (fun p=>by simpa using even0 p.1 p.2)
  have e1:(fun p:Plane=>b₀ (p.1,2*Real.pi-p.2))=ᶠ[𝓝 (β 1)] b₀:=
    Eventually.of_forall (fun p=>evenπ p.1 p.2)
  obtain ⟨δ,d0,dε,axes,closed,inner,_,nz⟩:=shrink_optical_infinite_strip_horizontal_endpoints
    (μ:=1) hε bs Jo Jsub isOpen_univ (fun _ _=>mem_univ _) A.interiorImage A.axisEndpoints.1 A.axisEndpoints.2
      e0 e1 A.transverse.2.1 A.transverse.2.2.2 A.tangent_nonzero reg init N0 N1 geo
  have sub:Icc (0:ℝ) 1×ˢIoo (-δ) δ⊆W:=fun z hz=>⟨Jsub hz.1,
    ⟨(neg_le_neg dε).trans_lt hz.2.1,hz.2.2.trans_le dε⟩⟩
  have short:Icc (0:ℝ) 1×ˢIoo (-δ) δ⊆K×ˢI:=fun z hz=>⟨hz.1,(sub hz).2⟩
  refine ⟨δ,d0,dε,⟨d0,fun z hz=>reg.contDiffAt (Wo.mem_nhds (sub hz)),closed,inner,axes,nz,
    fun s hs=>init s (Jsub hs),?_,?_,?_⟩⟩
  · intro z hz
    have H:=unit z (short hz)
    unfold conformalAreaPair at H ⊢
    rw [(germ _ (closed hz)).self_of_nhds] at H
    exact H
  · intro z hz
    have H:=orth z (short hz)
    unfold conformalAreaPair at H ⊢
    rw [(germ _ (closed hz)).self_of_nhds] at H
    exact H
  · intro z hz
    exact (geo z (sub hz)).trans (conformal_acceleration_congr (germ _ (closed hz)) _ _)

end Fields
end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
