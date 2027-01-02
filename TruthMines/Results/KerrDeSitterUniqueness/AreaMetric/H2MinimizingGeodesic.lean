module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.H2GeodesicTrap
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ClosedRegularSegment
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.MinimalBridgeThrough
import Mathlib.Tactic

/-! # Genuine minimizing geodesics of the nondegenerate orbit metric.
Their interior avoids all four reflecting edges, including the corners.
The geodesic obtained by compact length minimization is the one used in
the subsequent comparison, not an assumed smooth minimizing curve. -/
@[expose] public noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Optical
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))

theorem orbit_h2_minimizing_geodesic {μ:ℝ}(hm:0<μ){a:Plane→ℝ}(ha:ContDiff ℝ ∞ a)
    (even:∀x y,a (-x,y)=a (x,y)∧a (2*Real.pi-x,y)=a (x,y)∧
      a (x,-y)=a (x,y)∧a (x,2*Real.pi-y)=a (x,y))
    {p q:Plane}(hp:p∈Ωπ)(hq:q∈Ωπ)
    (r0:0<finiteAreaDistance μ (orbitMetricFields a) Dπ p q):
    let F:=orbitMetricFields a;let r:=finiteAreaDistance μ F Dπ p q
    ∃(γ:ℝ→Plane)(J:Set ℝ),IsOpen J∧Icc 0 r⊆J∧ContDiffOn ℝ ∞ γ J∧γ 0=p∧γ r=q∧
      MapsTo γ (Icc 0 r) Ωπ∧
      (∀s∈Icc 0 r,∀t∈Icc 0 r,finiteAreaDistance μ F Dπ (γ s) (γ t)=|s-t|)∧
      (∀t∈Icc 0 r,areaMetric μ F (γ t) (deriv γ t) (deriv γ t)=1)∧
      ∀t∈Icc 0 r,HasDerivAt (deriv γ) (conformalAcceleration μ a (γ t) (deriv γ t)) t:=by
  let F:=orbitMetricFields a
  let r:=finiteAreaDistance μ F Dπ p q
  have cv:Convex ℝ Dπ:=(convex_Icc _ _).prod (convex_Icc _ _)
  have cp:IsCompact Dπ:=isCompact_Icc.prod isCompact_Icc
  have hC:Continuous (completionDensity F):=by
    change Continuous (completionDensity (orbitMetricFields a))
    rw [funext (orbitMetricFields_density a)];exact Real.continuous_exp.comp ha.continuous
  have hF:=hC.continuousOn (s:=Dπ)
  have pD:p∈Dπ:=⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
  have qD:q∈Dπ:=⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩
  have reg(z:Plane):completionDensity F z≠0:=by change completionDensity (orbitMetricFields a) z≠0;rw [orbitMetricFields_density];exact Real.exp_ne_zero _
  have M:(⟨q,qD⟩:Dπ)∈minimalLocus μ F Dπ p q:=by
    have E:finiteAreaDistance μ F Dπ q q=0:=by unfold finiteAreaDistance;rw [areaDistance_self qD];rfl
    change r+finiteAreaDistance μ F Dπ q q=r
    rw [E,add_zero]
  obtain ⟨g,gp,gd,gi⟩:=minimizing_geodesic_through cv cp hF ⟨p,pD⟩ ⟨q,qD⟩ ⟨q,qD⟩ M
  let γ:=fun t:ℝ=>(g t).val
  have img(t:ℝ):γ t∈Dπ:=(g t).property
  have ds(t:ℝ)(ht:t∈Icc 0 r):finiteAreaDistance μ F Dπ p (γ t)=t:=(gd t ht).1
  have γ0:γ 0=p:=by
    obtain ⟨δ,K,δ0,K0,H⟩:=regular_areaDistance_controls_coordinates hm cv cp hF pD (reg p)
    have E:=H (γ 0) (img 0) (by rw [ds 0 ⟨le_rfl,r0.le⟩];exact δ0)
    rw [ds 0 ⟨le_rfl,r0.le⟩,mul_zero] at E
    exact (dist_eq_zero.mp (le_antisymm E dist_nonneg)).symm
  have γr:γ r=q:=congrArg Subtype.val gp
  have iso(s:ℝ)(hs:s∈Icc 0 r)(t:ℝ)(ht:t∈Icc 0 r):
      finiteAreaDistance μ F Dπ (γ s) (γ t)=|s-t|:=gi s hs t ht
  have γc:ContinuousOn γ (Icc 0 r):=by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε ε0
    obtain ⟨δ,K,δ0,K0,H⟩:=regular_areaDistance_controls_coordinates hm cv cp hF (img t) (reg (γ t))
    refine ⟨min δ (ε/K),lt_min δ0 (div_pos ε0 K0),?_⟩
    intro s hs hb
    have D:finiteAreaDistance μ F Dπ (γ t) (γ s)<min δ (ε/K):=by
      rw [iso t ht s hs,abs_sub_comm]
      simpa only [Real.dist_eq] using hb
    have E:=H (γ s) (img s) (D.trans_le (min_le_left _ _))
    rw [dist_comm] at E
    exact E.trans_lt (by
      have G:= (lt_div_iff₀ K0).mp (D.trans_le (min_le_right _ _))
      simpa only [mul_comm] using G)
  have same:EqOn a F.k (univ:Set Plane):=fun z _=>by change a z=(orbitMetricFields a).k z;rw [orbitMetricFields_k]
  have jets(t:ℝ)(ht:t∈Ioo 0 r):
      ContDiffAt ℝ ∞ γ t∧areaMetric μ F (γ t) (deriv γ t) (deriv γ t)=1∧
      HasDerivAt (deriv γ)
        (-(2*directional (deriv γ t) a (γ t))•deriv γ t+
          (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)•
          (μ⁻¹^2*orbitD 0 a (γ t),orbitD 1 a (γ t))) t:=by
    obtain ⟨N⟩:=exists_conformalNormalChart hm.ne' a ha (γ t)
    have H:=N.isometric_path_regular_acceleration hm cv cp hF isOpen_univ ⟨mem_univ _,img t⟩
      (fun z _=>by norm_num [F,orbitMetricFields]) same
      (fun z hz=>orbit_rectangle_radial hm ha even hz.2) isOpen_Ioo
      (fun s hs=>img s) (fun s hs t ht=>iso s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht)) ht rfl
    simpa only [F,orbitMetricFields_k] using H
  have γs:ContDiffOn ℝ ∞ γ (Ioo 0 r):=fun t ht=>(jets t ht).1.contDiffWithinAt
  have stay(i:OrbitSlot)(e:ℝ)(h:(e=0∨e=Real.pi)):
      ∀t∈Ioo 0 r,planeCoordinate i (γ t)≠e:=by
    have even':∀z:Plane,a (reflectCoordinate i e z)=a z:=by
      intro z
      rcases h with rfl|rfl
      · fin_cases i
        · simpa [reflectCoordinate] using (even z.1 z.2).1
        · simpa [reflectCoordinate] using (even z.1 z.2).2.2.1
      · fin_cases i
        · simpa [reflectCoordinate] using (even z.1 z.2).2.1
        · simpa [reflectCoordinate] using (even z.1 z.2).2.2.2
    have side:(∀t∈Ioo 0 r,e≤planeCoordinate i (γ t))∨(∀t∈Ioo 0 r,planeCoordinate i (γ t)≤e):=by
      rcases h with rfl|rfl
      · left;intro t ht;fin_cases i
        · simpa [planeCoordinate] using (img t).1.1
        · simpa [planeCoordinate] using (img t).2.1
      · right;intro t ht;fin_cases i
        · simpa [planeCoordinate] using (img t).1.2
        · simpa [planeCoordinate] using (img t).2.2
    intro t ht touch
    have trap:=reflected_coordinate_rigid ha i even' isOpen_Ioo (convex_Ioo 0 r).isPreconnected γs
      (fun s hs=>(jets s hs).2.2) side ht touch
    have C:EqOn (fun t=>planeCoordinate i (γ t)) (fun _=>e) (Icc 0 r):=
      (show EqOn (fun t=>planeCoordinate i (γ t)) (fun _=>e) (Ioo 0 r) from trap).of_subset_closure
        ((planeCoordinate i).continuous.comp_continuousOn γc) continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo r0.ne])
    have P:=C ⟨le_rfl,r0.le⟩
    change planeCoordinate i (γ 0)=e at P
    rw [γ0] at P
    rcases h with rfl|rfl
    · fin_cases i
      · exact hp.1.1.ne' (by simpa [planeCoordinate] using P)
      · exact hp.2.1.ne' (by simpa [planeCoordinate] using P)
    · fin_cases i
      · exact hp.1.2.ne (by simpa [planeCoordinate] using P)
      · exact hp.2.2.ne (by simpa [planeCoordinate] using P)
  have γint(t:ℝ)(ht:t∈Icc 0 r):γ t∈Ωπ:=by
    rcases eq_or_lt_of_le ht.1 with e|e
    · rw [←e,γ0];exact hp
    · rcases lt_or_eq_of_le ht.2 with l|l
      · have H:t∈Ioo 0 r:=⟨e,l⟩
        have L0:=stay 0 0 (Or.inl rfl) t H
        have L1:=stay 0 Real.pi (Or.inr rfl) t H
        have R0:=stay 1 0 (Or.inl rfl) t H
        have R1:=stay 1 Real.pi (Or.inr rfl) t H
        have Z:=img t
        exact ⟨⟨lt_of_le_of_ne Z.1.1 (Ne.symm (by simpa [planeCoordinate] using L0)),
          lt_of_le_of_ne Z.1.2 (by simpa [planeCoordinate] using L1)⟩,
          ⟨lt_of_le_of_ne Z.2.1 (Ne.symm (by simpa [planeCoordinate] using R0)),
          lt_of_le_of_ne Z.2.2 (by simpa [planeCoordinate] using R1)⟩⟩
      · rw [l,γr];exact hq
  have kreg:ContDiffOn ℝ ∞ F.k ((univ:Set ℝ)×ˢIoo 0 Real.pi):=by change ContDiffOn ℝ ∞ (orbitMetricFields a).k _;rw [orbitMetricFields_k];exact ha.contDiffOn
  have left(x y:ℝ)(_ :y∈Ioo 0 Real.pi):F.k (2*0-x,y)=F.k (x,y):=by
    change (orbitMetricFields a).k (2*0-x,y)=(orbitMetricFields a).k (x,y)
    rw [orbitMetricFields_k];simpa using (even x y).1
  have right(x y:ℝ)(_ :y∈Ioo 0 Real.pi):F.k (2*Real.pi-x,y)=F.k (x,y):=by
    change (orbitMetricFields a).k (2*Real.pi-x,y)=(orbitMetricFields a).k (x,y)
    rw [orbitMetricFields_k];exact (even x y).2.1
  obtain ⟨η,J,Jo,inc,es,E,unit,acc⟩:=rectangular_closed_segment_extension hm Real.pi_pos Real.pi_pos r0 hF kreg
    (fun _ _=>by norm_num [F,orbitMetricFields]) left right (fun t ht=>img t) iso (fun t ht=>(γint t ht).2)
  refine ⟨η,J,Jo,inc,es,(E ⟨le_rfl,r0.le⟩).trans γ0,(E ⟨r0.le,le_rfl⟩).trans γr,?_,?_,unit,?_⟩
  · intro t ht;rw [E ht];exact γint t ht
  · intro s hs t ht;rw [E hs,E ht];exact iso s hs t ht
  · intro t ht
    simpa only [F,orbitMetricFields_k] using acc t ht

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
