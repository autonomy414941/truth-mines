module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.RodCoordinateCalibration
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.NativeAxisProfiles
import Mathlib.Tactic

/-! # The true nearest-axis geodesic for interior estimates

The metric completion is the genuine finite-chain area distance.
Nearest-axis minimizers have regular height and cannot touch a
horizon in their open segment. Scalar tests recover endpoint
continuity without assuming the quotient topology. The distance
to the union of the axes is exactly the affine distance parameter
along this geodesic, including when the starting point is on the
distance bisector. -/
@[expose] public noncomputable section
open Set Filter Metric
open scoped ENNReal Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))

def lowerRodDistance (μ:ℝ)(F:Fields)(p:Plane):ℝ:=
  finiteAreaDistance μ F Dπ (0,0) p

def upperRodDistance (μ:ℝ)(F:Fields)(p:Plane):ℝ:=
  finiteAreaDistance μ F Dπ (0,Real.pi) p

def nearestRodDistance (μ:ℝ)(F:Fields)(p:Plane):ℝ:=
  min (lowerRodDistance μ F p) (upperRodDistance μ F p)

theorem nearestRodDistance_continuous (μ:ℝ)(F:Fields)
    (hF:ContinuousOn (completionDensity F) Dπ):ContinuousOn (nearestRodDistance μ F) Dπ:=by
  have hD:Convex ℝ Dπ:=(convex_Icc _ _).prod (convex_Icc _ _)
  have hK:IsCompact Dπ:=isCompact_Icc.prod isCompact_Icc
  have a:ContinuousOn (lowerRodDistance μ F) Dπ:=continuous_finiteAreaDistance hD hK hF
    (show ((0,0):Plane)∈Dπ from ⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩)
  have b:ContinuousOn (upperRodDistance μ F) Dπ:=continuous_finiteAreaDistance hD hK hF
    (show ((0,Real.pi):Plane)∈Dπ from ⟨⟨le_rfl,Real.pi_pos.le⟩,⟨Real.pi_pos.le,le_rfl⟩⟩)
  have Q:ContinuousOn (fun p=> (lowerRodDistance μ F p+upperRodDistance μ F p-
    |lowerRodDistance μ F p-upperRodDistance μ F p|)/2) Dπ:=((a.add b).sub (a.sub b).abs).div_const 2
  refine Q.congr fun p hp=>?_
  unfold nearestRodDistance
  dsimp only
  by_cases e:lowerRodDistance μ F p≤upperRodDistance μ F p
  · rw [min_eq_left e,abs_of_nonpos (sub_nonpos.mpr e)];ring
  · have z:=le_of_not_ge e
    rw [min_eq_right z,abs_of_nonneg (sub_nonneg.mpr z)];ring

theorem rod_distance_symmetric (μ:ℝ)(F:Fields)(p q:Plane):
    finiteAreaDistance μ F Dπ p q=finiteAreaDistance μ F Dπ q p:=by
  unfold finiteAreaDistance;rw [areaDistance_symm]

private theorem axis_collapse {μ:ℝ}{F:Fields}{p q:Plane}{y:ℝ}
    (hp:p∈Dπ)(hq:q∈Dπ)(py:p.2=y)(qy:q.2=y)
    (vanish:∀z∈Dπ,z.2=y→F.axial z=0):
    finiteAreaDistance μ F Dπ p q=0:=by
  have cv:Convex ℝ Dπ:=(convex_Icc _ _).prod (convex_Icc _ _)
  let A:=Dπ∩{z:Plane|z.2=y}
  have V:∀z∈A,F.axial z=0:=fun z h=>vanish z h.1 h.2
  have E:=axis_distanceTo_eq_point (μ:=μ) (F:=F) cv rfl V q (show p∈A from ⟨hp,py⟩)
  have E':=axis_distanceTo_eq_point (μ:=μ) (F:=F) cv rfl V q (show q∈A from ⟨hq,qy⟩)
  rw [E',areaDistance_self hq,areaDistance_symm] at E
  unfold finiteAreaDistance;rw [←E];rfl

theorem lower_axis_minimizer {μ C:ℝ}{F:Fields}(hm:0<μ)(C0:0<C)
    (cont:Continuous (completionDensity F))
    (density:∀p∈Dπ,Real.sin p.2≤C*|completionDensity F p|)
    (kreg:ContDiffOn ℝ ∞ F.k ((univ:Set ℝ)×ˢIoo 0 Real.pi))
    (pos:∀q∈Icc (0:ℝ) Real.pi×ˢIoo 0 Real.pi,0<F.axial q)
    (edge0:∀q∈Dπ,q.2=0→F.axial q=0)(edgeπ:∀q∈Dπ,q.2=Real.pi→F.axial q=0)
    (left:∀x y:ℝ,y∈Ioo 0 Real.pi→F.k (2*0-x,y)=F.k (x,y))
    (right:∀x y:ℝ,y∈Ioo 0 Real.pi→F.k (2*Real.pi-x,y)=F.k (x,y))
    {p:Plane}(hp:p∈Ωπ)(near:lowerRodDistance μ F p≤upperRodDistance μ F p):
    let L:=lowerRodDistance μ F p
    0<L∧∃γ:ℝ→Plane,γ L=p∧MapsTo γ (Icc 0 L) Dπ∧
      (γ 0).2=0∧ContinuousOn (fun t=>(γ t).2) (Icc 0 L)∧ContinuousOn γ (Ioc 0 L)∧
      MapsTo γ (Ioo 0 L) Ωπ∧
      (∀t∈Icc 0 L,lowerRodDistance μ F (γ t)=t∧
        finiteAreaDistance μ F Dπ (γ t) p=L-t∧nearestRodDistance μ F (γ t)=t)∧
      (∀s∈Icc 0 L,∀t∈Icc 0 L,finiteAreaDistance μ F Dπ (γ s) (γ t)=|s-t|)∧
      ∀t∈Ioo 0 L,ContDiffAt ℝ ∞ γ t∧
        areaMetric μ F (γ t) (deriv γ t) (deriv γ t)=1∧
        HasDerivAt (deriv γ)
          (-(2*directional (deriv γ t) F.k (γ t))•deriv γ t+
            (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)•
            (μ⁻¹^2*orbitD 0 F.k (γ t),orbitD 1 F.k (γ t))) t := by
  dsimp only
  let L:=lowerRodDistance μ F p
  let D:=Dπ
  let A:Plane:=(0,0)
  let B:Plane:=(0,Real.pi)
  have hD:Convex ℝ D:=(convex_Icc _ _).prod (convex_Icc _ _)
  have hK:IsCompact D:=isCompact_Icc.prod isCompact_Icc
  have hF:=cont.continuousOn (s:=D)
  have hA:A∈D:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩
  have hB:B∈D:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨Real.pi_pos.le,le_rfl⟩⟩
  have pD:p∈D:=⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
  have L0:0<L:=by
    have nn:0≤L:=ENNReal.toReal_nonneg
    by_contra! bad
    have eq:L=0:=le_antisymm bad nn
    have P:=rod_distance_separates_regular hm C0 cont density pD hA hp.2
      ((rod_distance_symmetric μ F p A).trans eq)
    have E:=congrArg Prod.snd P
    exact hp.2.1.ne' E
  have pM:(⟨p,pD⟩:D)∈minimalLocus μ F D A p:=by
    change finiteAreaDistance μ F D A p+finiteAreaDistance μ F D p p=finiteAreaDistance μ F D A p
    have e:finiteAreaDistance μ F D p p=0:=by unfold finiteAreaDistance;rw [areaDistance_self pD];rfl
    rw [e,add_zero]
  obtain ⟨g,gp,gd,gi⟩:=minimizing_geodesic_through hD hK hF ⟨A,hA⟩ ⟨p,pD⟩ ⟨p,pD⟩ pM
  let γ:=fun t:ℝ=>(g t).val
  have endp:γ L=p:=congrArg Subtype.val gp
  have img(t:ℝ):γ t∈D:=(g t).property
  have data(t:ℝ)(ht:t∈Icc 0 L):
      lowerRodDistance μ F (γ t)=t∧finiteAreaDistance μ F D (γ t) p=L-t:=gd t ht
  have iso(s:ℝ)(hs:s∈Icc 0 L)(t:ℝ)(ht:t∈Icc 0 L):
      finiteAreaDistance μ F D (γ s) (γ t)=|s-t|:=gi s hs t ht
  let y:=fun t:ℝ=>(γ t).2
  have y0:y 0=0:=by
    have H:=height_calibration (μ:=μ) Real.pi_pos.le C0 cont density hA (img 0)
    change |Real.cos (y 0)-Real.cos A.2|≤C*lowerRodDistance μ F (γ 0) at H
    rw [(data 0 ⟨le_rfl,L0.le⟩).1,mul_zero,abs_nonpos_iff] at H
    exact Real.strictAntiOn_cos.injOn (img 0).2 hA.2 (sub_eq_zero.mp H)
  have nearest(t:ℝ)(ht:t∈Icc 0 L):nearestRodDistance μ F (γ t)=t:=by
    have E:=finiteAreaDistance_triangle (μ:=μ) hD hK hF hB (img t) pD
    change upperRodDistance μ F p≤upperRodDistance μ F (γ t)+finiteAreaDistance μ F D (γ t) p at E
    rw [(data t ht).2] at E
    have N:t≤upperRodDistance μ F (γ t):=by
      change L≤upperRodDistance μ F p at near
      linarith only [near,E]
    unfold nearestRodDistance;rw [(data t ht).1,min_eq_left N]
  have yc:ContinuousOn y (Icc 0 L):=by
    have lips:LipschitzOnWith ⟨C,C0.le⟩ (fun t=>Real.cos (y t)) (Icc 0 L):=
      LipschitzOnWith.of_dist_le_mul fun s hs t ht=>by
        have H:=height_calibration (μ:=μ) Real.pi_pos.le C0 cont density (img t) (img s)
        change |Real.cos (y s)-Real.cos (y t)|≤C*finiteAreaDistance μ F D (γ t) (γ s) at H
        rw [iso t ht s hs,abs_sub_comm t s] at H
        exact H
    refine (Real.continuous_arccos.comp_continuousOn lips.continuousOn).congr ?_
    intro t ht;exact (Real.arccos_cos (img t).2.1 (img t).2.2).symm
  have yreg(t:ℝ)(ht:t∈Ioc 0 L):y t∈Ioo 0 Real.pi:=by
    have H:=nearest t ⟨ht.1.le,ht.2⟩
    constructor
    · by_contra! bad
      have Z:=axis_collapse (μ:=μ) (F:=F) hA (img t) rfl (le_antisymm bad (img t).2.1) edge0
      have Q:= (data t ⟨ht.1.le,ht.2⟩).1
      change lowerRodDistance μ F (γ t)=0 at Z
      linarith only [Z,Q,ht.1]
    · by_contra! bad
      have Z:=axis_collapse (μ:=μ) (F:=F) hB (img t) rfl (le_antisymm (img t).2.2 bad) edgeπ
      change upperRodDistance μ F (γ t)=0 at Z
      have E:=min_le_right (lowerRodDistance μ F (γ t)) (upperRodDistance μ F (γ t))
      change nearestRodDistance μ F (γ t)≤upperRodDistance μ F (γ t) at E
      rw [H,Z] at E
      exact ht.1.not_ge E
  let C':= (μ⁻¹+2*Real.pi)*C
  have C'0:0≤C':=by dsimp [C'];positivity
  have Hc:ContinuousOn (fun t=>horizontalRodTest (γ t)) (Icc 0 L):=by
    have Li:LipschitzOnWith ⟨C',C'0⟩ (fun t=>horizontalRodTest (γ t)) (Icc 0 L):=
      LipschitzOnWith.of_dist_le_mul fun s hs t ht=>by
        have Q:=horizontal_rod_calibration hm C0 cont density (img t) (img s)
        change |horizontalRodTest (γ s)-horizontalRodTest (γ t)|≤C'*finiteAreaDistance μ F D (γ t) (γ s) at Q
        rw [iso t ht s hs,abs_sub_comm t s] at Q
        exact Q
    exact Li.continuousOn
  have yc':ContinuousOn y (Ioc 0 L):=yc.mono (fun t ht=>⟨ht.1.le,ht.2⟩)
  have xc:ContinuousOn (fun t=>(γ t).1) (Ioc 0 L):=by
    have V(t:ℝ)(ht:t∈Ioc 0 L):(Real.sin (y t))^2≠0:=
      pow_ne_zero _ (Real.sin_pos_of_pos_of_lt_pi (yreg t ht).1 (yreg t ht).2).ne'
    refine ((Hc.mono (fun t ht=>⟨ht.1.le,ht.2⟩)).div ((Real.continuous_sin.comp_continuousOn yc').pow 2) V).congr ?_
    intro t ht;unfold horizontalRodTest
    exact (mul_div_cancel_right₀ _ (V t ht)).symm
  have γc:ContinuousOn γ (Ioc 0 L):=xc.prodMk yc'
  have jet(t:ℝ)(ht:t∈Ioo 0 L):ContDiffAt ℝ ∞ γ t∧
      areaMetric μ F (γ t) (deriv γ t) (deriv γ t)=1∧
      HasDerivAt (deriv γ)
        (-(2*directional (deriv γ t) F.k (γ t))•deriv γ t+
          (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)•
          (μ⁻¹^2*orbitD 0 F.k (γ t),orbitD 1 F.k (γ t))) t:=
    rectangular_regular_geodesic hm Real.pi_pos Real.pi_pos isOpen_Ioo hF kreg pos left right
      (fun t _=>img t) (fun s hs t ht=>iso s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht)) ht (yreg t ⟨ht.1,ht.2.le⟩)
  have smooth:ContDiffOn ℝ ∞ γ (Ioo 0 L):=fun t ht=>(jet t ht).1.contDiffWithinAt
  have notedge(a:ℝ)(all:∀t∈Ioo 0 L,(γ t).1=a):p.1=a:=by
    have win:∀ᶠ t in 𝓝[<] L,t∈Ioo 0 L:=
      inter_mem ((eventually_gt_nhds L0).filter_mono nhdsWithin_le_nhds) self_mem_nhdsWithin
    have T:Tendsto id (𝓝[<] L) (𝓝[Ioc 0 L] L):=
      tendsto_nhdsWithin_iff.mpr ⟨continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds,
        win.mono fun t ht=>⟨ht.1,ht.2.le⟩⟩
    have Xt:=((xc L ⟨L0,le_rfl⟩).tendsto.comp T)
    have Xp:Tendsto (fun t=>(γ t).1) (𝓝[<] L) (𝓝 p.1):=by simpa only [Function.comp_id,endp] using Xt
    have Ax:(fun t=>(γ t).1)=ᶠ[𝓝[<] L] fun _=>a:=win.mono all
    exact tendsto_nhds_unique (Xp.congr' Ax) tendsto_const_nhds
  have xreg(t:ℝ)(ht:t∈Ioo 0 L):(γ t).1∈Ioo 0 Real.pi:=by
    constructor
    · by_contra! bad
      have E: (γ t).1=0:=le_antisymm bad (img t).1.1
      have H:=reflected_horizon_coordinate_rigid kreg left isOpen_Ioo (convex_Ioo 0 L).isPreconnected
        smooth (fun s hs=>yreg s ⟨hs.1,hs.2.le⟩) (fun s hs=>(jet s hs).2.2)
        (Or.inl (fun s hs=>(img s).1.1)) ht E
      exact hp.1.1.ne' (notedge 0 H)
    · by_contra! bad
      have E:(γ t).1=Real.pi:=le_antisymm (img t).1.2 bad
      have H:=reflected_horizon_coordinate_rigid kreg right isOpen_Ioo (convex_Ioo 0 L).isPreconnected
        smooth (fun s hs=>yreg s ⟨hs.1,hs.2.le⟩) (fun s hs=>(jet s hs).2.2)
        (Or.inr (fun s hs=>(img s).1.2)) ht E
      exact hp.1.2.ne (notedge Real.pi H)
  exact ⟨L0,γ,endp,fun t _=>img t,y0,yc,γc,fun t ht=>⟨xreg t ht,yreg t ⟨ht.1,ht.2.le⟩⟩,
    fun t ht=>⟨(data t ht).1,(data t ht).2,nearest t ht⟩,iso,jet⟩

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
