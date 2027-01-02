/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticEndpointCoordinates

/-! # Unique trajectories with the same actual horizon label -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian.ManifoldFlow

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
variable (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
local notation "C" => StaticEigenlineCover S hgap
local notation "A" => StaticInterior C
local notation "F" => interiorFlow S hgap
local notation "D" => timeDomain S hgap
local notation "ι" => (StaticInterior.val (N:=C))

def timeNearEndpoint (p : A) (upper : Bool) (h : ℝ) :=
  endpointTime S hgap p upper+(if upper then -h else h)

theorem timeNearEndpoint_mem (p : A) (upper : Bool) {h : ℝ}
    (hh : 0<h) (hL : h<travelLength S hgap p) :
    timeNearEndpoint S hgap p upper h∈D p := by
  rw [(timeDomain_bounds S hgap p).2.2]
  unfold travelLength at hL
  cases upper
  · change pastTime S hgap p+h∈Ioo (pastTime S hgap p) (futureTime S hgap p)
    exact ⟨by linarith,by linarith⟩
  · change futureTime S hgap p+(-h)∈Ioo (pastTime S hgap p) (futureTime S hgap p)
    exact ⟨by linarith,by linarith⟩

theorem timeNearEndpoint_tendsto (p : A) (upper : Bool) :
    Tendsto (timeNearEndpoint S hgap p upper) (𝓝[>] (0:ℝ))
      (𝓝[D p] (endpointTime S hgap p upper)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hC : Continuous (timeNearEndpoint S hgap p upper) := by
      cases upper
      · exact continuous_const.add continuous_id
      · exact continuous_const.add continuous_id.neg
    have hh := (hC.continuousAt (x:=0)).tendsto
    have h0 : timeNearEndpoint S hgap p upper 0=endpointTime S hgap p upper := by
      cases upper <;> simp [timeNearEndpoint]
    rw [h0] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (travelLength_pos S hgap p)] with h hh
    exact timeNearEndpoint_mem S hgap p upper hh.1 hh.2

/-- Any two trajectories sharing a horizon endpoint agree after moving
    each to the same small positive distance from that endpoint. -/
theorem same_endpoint_synchronized (p q : A) (upper : Bool)
    (he : boundaryEnd S hgap p upper=boundaryEnd S hgap q upper) :
    ∃ s t : ℝ, s∈D p ∧ t∈D q ∧ (F).flow s p=(F).flow t q ∧
      endpointTime S hgap p upper-s=endpointTime S hgap q upper-t := by
  let z := boundaryEnd S hgap p upper
  let B := Classical.choice (exists_endpoint_collar S hgap p upper)
  obtain ⟨r,hr,_,hrect⟩ := B.exists_rect
  let W := B.neighborhood∩B.coord ⁻¹' ball (0,B.b) r
  have hW : IsOpen W := B.coord_continuousOn.isOpen_inter_preimage B.neighborhood_open isOpen_ball
  have hzW : z∈W := ⟨B.neighborhood_center,by
    change B.coord z∈ball (0,B.b) r
    rw [B.coord_center]; exact mem_ball_self hr⟩
  have hP : Tendsto (coverTrajectory S hgap p ∘ timeNearEndpoint S hgap p upper) (𝓝[>] (0:ℝ)) (𝓝 z) :=
    (boundaryEnd_spec S hgap p upper).2.2.comp (timeNearEndpoint_tendsto S hgap p upper)
  have hQ : Tendsto (coverTrajectory S hgap q ∘ timeNearEndpoint S hgap q upper) (𝓝[>] (0:ℝ)) (𝓝 z) := by
    change Tendsto _ _ (𝓝 (boundaryEnd S hgap p upper))
    rw [he]
    exact (boundaryEnd_spec S hgap q upper).2.2.comp (timeNearEndpoint_tendsto S hgap q upper)
  have hWP : ∀ᶠ h in 𝓝[>] (0:ℝ),
      coverTrajectory S hgap p (timeNearEndpoint S hgap p upper h)∈W :=
    hP (hW.mem_nhds hzW)
  have hWQ : ∀ᶠ h in 𝓝[>] (0:ℝ),
      coverTrajectory S hgap q (timeNearEndpoint S hgap q upper h)∈W :=
    hQ (hW.mem_nhds hzW)
  have hL : 0<min (travelLength S hgap p) (travelLength S hgap q) :=
    lt_min (travelLength_pos S hgap p) (travelLength_pos S hgap q)
  obtain ⟨h,hhP,hhQ,hhL⟩ := (hWP.and (hWQ.and (Ioo_mem_nhdsGT hL))).exists
  let s := timeNearEndpoint S hgap p upper h
  let t := timeNearEndpoint S hgap q upper h
  have hs : s∈D p := timeNearEndpoint_mem S hgap p upper hhL.1 (hhL.2.trans_le (min_le_left _ _))
  have ht : t∈D q := timeNearEndpoint_mem S hgap q upper hhL.1 (hhL.2.trans_le (min_le_right _ _))
  let p' := (F).flow s p
  let q' := (F).flow t q
  have hhP' : ι p'∈W := hhP
  have hhQ' : ι q'∈W := hhQ
  have hpz : boundaryEnd S hgap p' upper=z := boundaryEnd_shift S hgap p s hs upper
  have hqz : boundaryEnd S hgap q' upper=z := (boundaryEnd_shift S hgap q t ht upper).trans he.symm
  have hPe : endpointTime S hgap p' upper=if upper then h else -h := by
    rw [show endpointTime S hgap p' upper=endpointTime S hgap p upper-s from
      endpointTime_shift S hgap p s hs upper]
    cases upper <;> dsimp [s,timeNearEndpoint] <;> ring
  have hQe : endpointTime S hgap q' upper=if upper then h else -h := by
    rw [show endpointTime S hgap q' upper=endpointTime S hgap q upper-t from
      endpointTime_shift S hgap q t ht upper]
    cases upper <;> dsimp [t,timeNearEndpoint] <;> ring
  have hcoord (v : A) (hv : ι v∈W) (hvz : boundaryEnd S hgap v upper=z)
      (hve : endpointTime S hgap v upper=if upper then h else -h) : B.coord (ι v)=(h,B.b) := by
    let c := B.coord (ι v)
    have hc : c∈B.domain := B.coord_mem _ hv.1
    have hv' : ι v=B.point c := (B.point_coord _ hv.1).symm
    have hc0 : 0<c.1 := (B.point_interior_iff c hc).mp (hv' ▸ StaticInterior.val_mem v)
    have hcR : c∈ball (0,B.b) r := hv.2
    rw [mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hc0,max_lt_iff] at hcR
    have hl := collar_local_endpoint_label S hgap B hr hrect hcR.2 hc0 hcR.1 v hv'
    have hc1 : c.1=h := by
      have hh := hl.1
      rw [hve] at hh
      cases upper
      · change -h=-c.1 at hh; linarith
      · change h=c.1 at hh; linarith
    have hcF : (0,c.2)∈B.domain := ⟨hrect (by
      simpa only [mem_ball,dist_prod_same_left] using hcR.2),le_rfl,mem_univ _⟩
    have hh := B.coord_point (0,c.2) hcF
    rw [←hl.2,hvz,B.coord_center] at hh
    exact Prod.ext hc1 (congrArg Prod.snd hh).symm
  have hpC := hcoord p' hhP' hpz hPe
  have hqC := hcoord q' hhQ' hqz hQe
  have hEq : p'=q' := by
    apply StaticInterior.val_injective
    rw [←B.point_coord _ hhP'.1,←B.point_coord _ hhQ'.1,hpC,hqC]
  exact ⟨s,t,hs,ht,hEq,
    (endpointTime_shift S hgap p s hs upper).symm.trans (hPe.trans (hQe.symm.trans
      (endpointTime_shift S hgap q t ht upper)))⟩

theorem same_endpoint_travelLength (p q : A) (upper : Bool)
    (he : boundaryEnd S hgap p upper=boundaryEnd S hgap q upper) :
    travelLength S hgap p=travelLength S hgap q := by
  obtain ⟨s,t,hs,ht,hEq,_⟩ := same_endpoint_synchronized S hgap p q upper he
  rw [←travelLength_shift S hgap p s hs,hEq,travelLength_shift S hgap q t ht]

theorem same_endpoint_time_unique (p q : A) (upper : Bool)
    (he : boundaryEnd S hgap p upper=boundaryEnd S hgap q upper)
    (hTime : endpointTime S hgap p upper=endpointTime S hgap q upper) : p=q := by
  obtain ⟨s,t,hs,ht,hEq,hT⟩ := same_endpoint_synchronized S hgap p q upper he
  rw [hTime] at hT
  have hst : s=t := by linarith
  subst t
  have hs' : (-s,(F).flow s p)∈(F).domain := ((F).add_domain hs).mpr (by
    rw [add_neg_cancel]; exact (F).zero_mem p)
  have ht' : (-s,(F).flow s q)∈(F).domain := ((F).add_domain ht).mpr (by
    rw [add_neg_cancel]; exact (F).zero_mem q)
  have hp := (F).add_value hs hs'
  have hq := (F).add_value ht ht'
  rw [add_neg_cancel,(F).initial] at hp hq
  exact hp.trans (by rw [hEq,←hq])

/-- Each actual incoming boundary point has an interior orbit with that
    initial label; likewise for every outgoing boundary point. -/
theorem exists_trajectory_of_signed_boundary (z : C) (upper : Bool)
    (hzb : z∈I3.boundary C)
    (hs : z=boundarySection S hgap (!upper) (proj S hgap z)) :
    ∃ p : A, boundaryEnd S hgap p upper=z := by
  obtain ⟨s,hz,Bn⟩ := exists_cover_boundary_collar S hgap z hzb
  have hp : proj S hgap z∈I3.boundary M := by rw [cover_boundary_eq] at hzb; exact hzb
  have hsu : s= !upper := by
    by_contra hn
    have hh := hz.symm.trans hs
    cases s <;> cases upper
    · exact boundarySection_ne S hgap hp hh.symm
    · exact hn rfl
    · exact hn rfl
    · exact boundarySection_ne S hgap hp hh
  subst s
  let B := Classical.choice Bn
  obtain ⟨r,hr,_,hrect⟩ := B.exists_rect
  have ha : 0<r/2 := half_pos hr
  have har : r/2<r := by linarith
  have hzD : (r/2,B.b)∈B.domain := ⟨hrect (by
    rw [mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ha,dist_self,max_lt_iff]
    exact ⟨har,hr⟩),ha.le,mem_univ _⟩
  let p : A := ⟨B.point (r/2,B.b),(B.point_interior_iff _ hzD).mpr ha⟩
  have h := collar_local_endpoint_label S hgap B hr hrect (mem_ball_self hr) ha har p rfl
  exact ⟨p,h.2.trans B.point_center⟩

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
