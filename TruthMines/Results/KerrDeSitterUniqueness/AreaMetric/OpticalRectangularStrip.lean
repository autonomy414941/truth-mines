module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalAxisInvariance
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # One genuine short rectangular optical strip

Both initial endpoints stay on their own axes by the actual
normal geodesic equation. Positive initial transverse derivatives
at the endpoints and compactness of the middle meridian give one
common interval of normal time on which every varied curve lies
in the genuine closed rectangle and every interior point is
regular. The whole strip remains in the optical extension band
and keeps its nonzero tangential velocity. -/
@[expose] public noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))

private theorem compact_time_strip {l r:ℝ}{W:Set Plane}(Wo:IsOpen W)
    (inc:Icc l r×ˢ({0}:Set ℝ)⊆W):
    ∃δ:ℝ,0<δ∧Icc l r×ˢIoo (-δ) δ⊆W := by
  obtain ⟨V,T,Vo,To,KV,T0,VT⟩:=generalized_tube_lemma isCompact_Icc isCompact_singleton Wo inc
  obtain ⟨δ,d0,D⟩:=Metric.mem_nhds_iff.mp (To.mem_nhds (T0 (mem_singleton 0)))
  refine ⟨δ,d0,fun z hz=>VT ⟨KV hz.1,D ?_⟩⟩
  rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
  exact hz.2

theorem shrink_optical_rectangular_strip {μ σ ε:ℝ}(ε0:0<ε){b:Plane→ℝ}
    (bs:ContDiff ℝ ∞ b)
    (even0:∀x y:ℝ,b (x,-y)=b (x,y))
    (evenπ:∀x y:ℝ,b (x,2*Real.pi-y)=b (x,y))
    {β:ℝ→Plane}{φ:Plane→Plane}{O:Set Plane} {J:Set ℝ}
    (Jo:IsOpen J)(sub:Icc (0:ℝ) 1⊆J)(Oo:IsOpen O)
    (Osub:O⊆Ioo (0:ℝ) Real.pi×ˢ(univ:Set ℝ))
    (Oim:MapsTo β (Icc 0 1) O)(inner:MapsTo β (Ioo 0 1) Ωπ)
    (β0:(β 0).2=0)(β1:(β 1).2=Real.pi)
    (dx0:(deriv β 0).1=0)(dy0:0<(deriv β 0).2)
    (dx1:(deriv β 1).1=0)(dy1:0<(deriv β 1).2)
    (nz:∀s∈Icc 0 1,deriv β s≠0)
    (φs:ContDiffOn ℝ 3 φ (J×ˢIoo (-ε) ε))
    (init:∀s∈J,φ (s,0)=β s∧planeD 0 φ (s,0)=deriv β s∧
      planeD 1 φ (s,0)=opticalNormalVelocity μ σ b β s)
    (acc:∀z∈J×ˢIoo (-ε) ε,
      planeD 1 (planeD 1 φ) z=conformalAcceleration μ b (φ z) (planeD 1 φ z)):
    ∃δ:ℝ,0<δ∧δ≤ε∧
      (∀t∈Ioo (-δ) δ,(φ (0,t)).2=0∧(φ (1,t)).2=Real.pi)∧
      MapsTo φ (Icc 0 1×ˢIoo (-δ) δ) Dπ∧
      MapsTo φ (Ioo 0 1×ˢIoo (-δ) δ) Ωπ∧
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
  have N0:(planeD 1 φ (0,0)).2=0:=by
    rw [(init 0 j0).2.2]
    simp [opticalNormalVelocity,rotateTangent,dx0]
  have N1:(planeD 1 φ (1,0)).2=0:=by
    rw [(init 1 j1).2.2]
    simp [opticalNormalVelocity,rotateTangent,dx1]
  have Y0:(φ (0,0)).2=0:=by rw [(init 0 j0).1,β0]
  have Y1:(φ (1,0)).2=Real.pi:=by rw [(init 1 j1).1,β1]
  have E0:=optical_axis_geodesic_stays bs (edge:=0) (fun x y=>by simpa using even0 x y)
    (nativeJets 0 j0) Y0 N0
  have E1:=optical_axis_geodesic_stays bs evenπ (nativeJets 1 j1) Y1 N1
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
      rw [zE,(init z.1 zs).2.1]
      exact nz z.1 hz.1
  obtain ⟨ηx,ηx0,hx⟩:=compact_time_strip V'o K
  have D0:(planeD 0 φ (0,0)).2>0:=by rw [(init 0 j0).2.1];exact dy0
  have D1:(planeD 0 φ (1,0)).2>0:=by rw [(init 1 j1).2.1];exact dy1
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
    exact ⟨Ioo_subset_Icc_self (Osub (hor z.1 z.2 hz.1 hz.2).1).1,Yclosed z.1 z.2 hz.1 hz.2⟩
  · intro z hz
    exact ⟨(Osub (hor z.1 z.2 (Ioo_subset_Icc_self hz.1) hz.2).1).1,Yin z.1 z.2 hz.1 hz.2⟩
  · exact fun z hz=>(hor z.1 z.2 hz.1 hz.2).1
  · exact fun z hz=>(hor z.1 z.2 hz.1 hz.2).2

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
