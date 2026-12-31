module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ClosedRegularSegment
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NearestAxisGeodesic
import Mathlib.Tactic

/-! # True minimizing segments in balls that avoid the collapsed axes.

Distance to either axis bounds the permitted radius. The genuine
compact chain distance admits a distance isometry; throughout the
segment the triangle inequality keeps it away from the collapsed
axes. Reflection rigidity excludes a horizon touch except possibly
at the terminal point. The closed-segment extension supplies the
smooth actual energy-support jet even at a cut-locus point. -/
@[expose] public noncomputable section
open Set Filter Metric
open scoped ENNReal Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Optical
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))

theorem regular_ball_minimizer {μ C:ℝ}{F:Fields}(hm:0<μ)(C0:0<C)
    (cont:Continuous (completionDensity F))
    (density:∀p∈Dπ,Real.sin p.2≤C*|completionDensity F p|)
    (kreg:ContDiffOn ℝ ∞ F.k ((univ:Set ℝ)×ˢIoo 0 Real.pi))
    (pos:∀q∈Icc (0:ℝ) Real.pi×ˢIoo 0 Real.pi,0<F.axial q)
    (edge0:∀q∈Dπ,q.2=0→F.axial q=0)(edgeπ:∀q∈Dπ,q.2=Real.pi→F.axial q=0)
    (left:∀x y:ℝ,y∈Ioo 0 Real.pi→F.k (2*0-x,y)=F.k (x,y))
    (right:∀x y:ℝ,y∈Ioo 0 Real.pi→F.k (2*Real.pi-x,y)=F.k (x,y))
    {p z:Plane}(hp:p∈Ωπ)(hz:z∈Dπ)
    (r0:0<finiteAreaDistance μ F Dπ p z)(near:finiteAreaDistance μ F Dπ p z<nearestRodDistance μ F p):
    let r:=finiteAreaDistance μ F Dπ p z
    ∃(γ:ℝ→Plane)(J:Set ℝ),IsOpen J∧Icc 0 r⊆J∧ContDiffOn ℝ ∞ γ J∧γ 0=p∧γ r=z∧
      MapsTo γ (Icc 0 r) Dπ∧(∀t∈Icc 0 r,(γ t).2∈Ioo 0 Real.pi)∧
      MapsTo γ (Ico 0 r) Ωπ∧
      (∀s∈Icc 0 r,∀t∈Icc 0 r,finiteAreaDistance μ F Dπ (γ s) (γ t)=|s-t|)∧
      (∀t∈Icc 0 r,areaMetric μ F (γ t) (deriv γ t) (deriv γ t)=1)∧
      ∀t∈Icc 0 r,HasDerivAt (deriv γ) (conformalAcceleration μ F.k (γ t) (deriv γ t)) t := by
  dsimp only
  let r:=finiteAreaDistance μ F Dπ p z
  have cv:Convex ℝ Dπ:=(convex_Icc _ _).prod (convex_Icc _ _)
  have cp:IsCompact Dπ:=isCompact_Icc.prod isCompact_Icc
  have hF:=cont.continuousOn (s:=Dπ)
  have hpD:p∈Dπ:=⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
  have aD:((0,0):Plane)∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩
  have bD:((0,Real.pi):Plane)∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨Real.pi_pos.le,le_rfl⟩⟩
  have M:(⟨z,hz⟩:Dπ)∈minimalLocus μ F Dπ p z:=by
    have E:finiteAreaDistance μ F Dπ z z=0:=by unfold finiteAreaDistance;rw [areaDistance_self hz];rfl
    change r+finiteAreaDistance μ F Dπ z z=r
    rw [E,add_zero]
  obtain ⟨g,gp,gd,gi⟩:=minimizing_geodesic_through cv cp hF ⟨p,hpD⟩ ⟨z,hz⟩ ⟨z,hz⟩ M
  let q:=fun t:ℝ=>(g t).val
  have qimg(t:ℝ):q t∈Dπ:=(g t).property
  have d(t:ℝ)(ht:t∈Icc 0 r):finiteAreaDistance μ F Dπ p (q t)=t:=(gd t ht).1
  have q0:q 0=p:=(rod_distance_separates_regular hm C0 cont density hpD (qimg 0) hp.2 (d 0 ⟨le_rfl,r0.le⟩)).symm
  have qr:q r=z:=congrArg Subtype.val gp
  have pd:0<nearestRodDistance μ F p:=r0.trans near
  have Q(t:ℝ)(ht:t∈Icc 0 r):0<nearestRodDistance μ F (q t):=by
    have X:=finiteAreaDistance_triangle (μ:=μ) cv cp hF aD (qimg t) hpD
    have Y:=finiteAreaDistance_triangle (μ:=μ) cv cp hF bD (qimg t) hpD
    rw [rod_distance_symmetric μ F (q t) p,d t ht] at X Y
    change lowerRodDistance μ F p≤lowerRodDistance μ F (q t)+t at X
    change upperRodDistance μ F p≤upperRodDistance μ F (q t)+t at Y
    have L:=near.trans_le (min_le_left (lowerRodDistance μ F p) (upperRodDistance μ F p))
    have U:=near.trans_le (min_le_right (lowerRodDistance μ F p) (upperRodDistance μ F p))
    exact lt_min ((by linarith only [X,L,ht.2]):0<lowerRodDistance μ F (q t))
      ((by linarith only [Y,U,ht.2]):0<upperRodDistance μ F (q t))
  have zero(y:ℝ){x w:Plane}(hx:x∈Dπ)(hw:w∈Dπ)(ex:x.2=y)(ew:w.2=y)
      (axis:∀u∈Dπ,u.2=y→F.axial u=0):finiteAreaDistance μ F Dπ x w=0:=by
    let A:=Dπ∩{u:Plane|u.2=y}
    have va(u:Plane)(hu:u∈A):F.axial u=0:=axis u hu.1 hu.2
    have E:=axis_distanceTo_eq_point (μ:=μ) (F:=F) cv rfl va w (show x∈A from ⟨hx,ex⟩)
    have E':=axis_distanceTo_eq_point (μ:=μ) (F:=F) cv rfl va w (show w∈A from ⟨hw,ew⟩)
    rw [E',areaDistance_self hw,areaDistance_symm] at E
    unfold finiteAreaDistance;rw [←E];rfl
  have yreg(t:ℝ)(ht:t∈Icc 0 r):(q t).2∈Ioo 0 Real.pi:=by
    constructor
    · by_contra! bad
      have E:=zero 0 aD (qimg t) rfl (le_antisymm bad (qimg t).2.1) edge0
      have H:= (min_le_left (lowerRodDistance μ F (q t)) (upperRodDistance μ F (q t)))
      change lowerRodDistance μ F (q t)=0 at E
      change nearestRodDistance μ F (q t)≤_ at H
      have H':nearestRodDistance μ F (q t)≤0:=by
        unfold nearestRodDistance at H ⊢
        rw [E] at H ⊢
        exact H
      exact (Q t ht).not_ge H'
    · by_contra! bad
      have E:=zero Real.pi bD (qimg t) rfl (le_antisymm (qimg t).2.2 bad) edgeπ
      have H:=min_le_right (lowerRodDistance μ F (q t)) (upperRodDistance μ F (q t))
      change upperRodDistance μ F (q t)=0 at E
      change nearestRodDistance μ F (q t)≤_ at H
      have H':nearestRodDistance μ F (q t)≤0:=by
        unfold nearestRodDistance at H ⊢
        rw [E] at H ⊢
        exact H
      exact (Q t ht).not_ge H'
  obtain ⟨γ,J,Jo,inc,gs,E,unit,acc⟩:=rectangular_closed_segment_extension hm Real.pi_pos Real.pi_pos r0 hF kreg pos left right
    (fun t ht=>qimg t) (fun s hs t ht=>gi s hs t ht) yreg
  have γ0:γ 0=p:=(E ⟨le_rfl,r0.le⟩).trans q0
  have γr:γ r=z:=(E ⟨r0.le,le_rfl⟩).trans qr
  have γimg(t:ℝ)(ht:t∈Icc 0 r):γ t∈Dπ:=by rw [E ht];exact qimg t
  have y(t:ℝ)(ht:t∈Icc 0 r):(γ t).2∈Ioo 0 Real.pi:=by rw [E ht];exact yreg t ht
  have γiso(s:ℝ)(hs:s∈Icc 0 r)(t:ℝ)(ht:t∈Icc 0 r):finiteAreaDistance μ F Dπ (γ s) (γ t)=|s-t|:=by rw [E hs,E ht];exact gi s hs t ht
  have nH(edge:ℝ)(all:∀t∈Ioo 0 r,(γ t).1=edge):p.1=edge:=by
    have ec:EqOn (fun t=>(γ t).1) (fun _=>edge) (Ioo 0 r):=all
    have H:EqOn (fun t=>(γ t).1) (fun _=>edge) (Icc 0 r):=ec.of_subset_closure
      (gs.continuousOn.fst.mono inc) continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo r0.ne])
    simpa only [γ0] using H ⟨le_rfl,r0.le⟩
  have int(t:ℝ)(ht:t∈Ioo 0 r):(γ t).1∈Ioo 0 Real.pi:=by
    have I:=Ioo_subset_Icc_self ht
    constructor
    · by_contra! no
      have E':(γ t).1=0:=le_antisymm no (γimg t I).1.1
      have H:=reflected_horizon_coordinate_rigid kreg left isOpen_Ioo (convex_Ioo 0 r).isPreconnected
        (gs.mono fun t ht=>inc (Ioo_subset_Icc_self ht)) (fun s hs=>y s (Ioo_subset_Icc_self hs))
        (fun s hs=>acc s (Ioo_subset_Icc_self hs))
        (Or.inl (fun s hs=>(γimg s (Ioo_subset_Icc_self hs)).1.1)) ht E'
      exact hp.1.1.ne' (nH 0 H)
    · by_contra! no
      have E':(γ t).1=Real.pi:=le_antisymm (γimg t I).1.2 no
      have H:=reflected_horizon_coordinate_rigid kreg right isOpen_Ioo (convex_Ioo 0 r).isPreconnected
        (gs.mono fun t ht=>inc (Ioo_subset_Icc_self ht)) (fun s hs=>y s (Ioo_subset_Icc_self hs))
        (fun s hs=>acc s (Ioo_subset_Icc_self hs))
        (Or.inr (fun s hs=>(γimg s (Ioo_subset_Icc_self hs)).1.2)) ht E'
      exact hp.1.2.ne (nH Real.pi H)
  refine ⟨γ,J,Jo,inc,gs,γ0,γr,γimg,y,?_,γiso,unit,acc⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with e|e
  · subst t;rw [γ0];exact hp
  · exact ⟨int t ⟨e,ht.2⟩,y t ⟨e.le,ht.2.le⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
