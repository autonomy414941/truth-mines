/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticFiniteTimeInterval
import Mathlib.Topology.Compactness.Compact

/-! # Actual boundary limits at both finite interior endpoints

Compactness supplies a cluster point of the actual trajectory. An
interior cluster point contradicts the maximal flow's open domain
and group law. At a boundary cluster point the actual signed collar
identifies the correct endpoint, and its limit is along the entire
maximal interval. This does not assume a global product. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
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

def endpointTime (p : A) (upper : Bool) : ℝ :=
  if upper then futureTime S hgap p else pastTime S hgap p

theorem endpointTime_not_mem (p : A) (upper : Bool) : endpointTime S hgap p upper∉D p := by
  rw [(timeDomain_bounds S hgap p).2.2]
  cases upper <;> simp [endpointTime]

theorem endpointTime_neBot (p : A) (upper : Bool) :
    NeBot (𝓝[D p] (endpointTime S hgap p upper)) := by
  have hd := timeDomain_bounds S hgap p
  rw [hd.2.2]
  cases upper
  · exact left_nhdsWithin_Ioo_neBot (hd.1.trans hd.2.1)
  · exact right_nhdsWithin_Ioo_neBot (hd.1.trans hd.2.1)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- No interior point can be an actual cluster point at a missing finite
    time. This uses the true open domain and the autonomous group law. -/
theorem no_interior_cluster_missing_time (p : A) {e : ℝ} (he : e∉D p) {q : C}
    (hq : MapClusterPt q (𝓝[D p] e) (coverTrajectory S hgap p)) :
    q∉I3.interior C := by
  intro hqi
  let x : A := ⟨q,hqi⟩
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp
    ((F).open_domain.mem_nhds ((F).zero_mem x))
  have hv : ι '' V∈𝓝 q := by
    have hh : IsOpenEmbedding ι := (I3.isOpen_interior (n:=∞) (by simp)).isOpenEmbedding_subtypeVal
    rw [←show map ι (𝓝 x)=𝓝 q from hh.map_nhds_eq x]
    exact image_mem_map hV
  have hFreq := hq.frequently hv
  have hΔ : ∀ᶠ t in 𝓝[D p] e, e-t∈U := mem_nhdsWithin_of_mem_nhds (by
    have hc : Continuous (fun t : ℝ=>e-t) := continuous_const.sub continuous_id
    exact hc.continuousAt.preimage_mem_nhds (by rwa [sub_self]))
  have hEvt : ∀ᶠ t in 𝓝[D p] e, t∈D p := self_mem_nhdsWithin
  obtain ⟨t,htV,htD,htU⟩ :=
    (hFreq.and_eventually (hEvt.and hΔ)).exists
  have hVt : (F).flow t p∈V := by
    obtain ⟨v,hv,heq⟩ := htV
    exact (StaticInterior.val_injective heq) ▸ hv
  have hmem : (e-t,(F).flow t p)∈(F).domain := hUV ⟨htU,hVt⟩
  have h' := ((F).add_domain htD).mp hmem
  rw [show t+(e-t)=e by ring] at h'
  exact he h'

theorem actual_endpoint_boundary (p : A) (upper : Bool) :
    ∃ q : C, q∈I3.boundary C ∧
      q=boundarySection S hgap (!upper) (proj S hgap q) ∧
      Tendsto (coverTrajectory S hgap p)
        (𝓝[D p] (endpointTime S hgap p upper)) (𝓝 q) := by
  let e := endpointTime S hgap p upper
  have hD := timeDomain_bounds S hgap p
  have he : e∉D p := endpointTime_not_mem S hgap p upper
  have : NeBot (𝓝[D p] e) := endpointTime_neBot S hgap p upper
  have : CompactSpace C := compactSpace S hgap
  obtain ⟨q,_,hq⟩ := (isCompact_univ : IsCompact (univ : Set C)).exists_mapClusterPt
    (f:=𝓝[D p] e) (u:=coverTrajectory S hgap p) (by simp)
  have hqb : q∈I3.boundary C := by
    rw [←I3.compl_interior,mem_compl_iff]
    exact no_interior_cluster_missing_time S hgap p he hq
  obtain ⟨s,hs,Bn⟩ := exists_cover_boundary_collar S hgap q hqb
  let B := Classical.choice Bn
  obtain ⟨r,hr,hrcap,hrect⟩ := B.exists_rect
  let W := B.neighborhood∩ B.coord ⁻¹' ball (0,B.b) (r/4)
  have hW : IsOpen W := B.coord_continuousOn.isOpen_inter_preimage B.neighborhood_open isOpen_ball
  have hqW : q∈W := ⟨B.neighborhood_center,by
    change B.coord q∈ball (0,B.b) (r/4)
    rw [B.coord_center]; exact mem_ball_self (by positivity)⟩
  have hFreq := hq.frequently (hW.mem_nhds hqW)
  have hNear : ∀ᶠ t in 𝓝[D p] e, |e-t|<r/4 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds e (show 0<r/4 by positivity))] with t ht
    rw [mem_ball,Real.dist_eq,abs_sub_comm] at ht
    exact ht
  have hEvt : ∀ᶠ t in 𝓝[D p] e, t∈D p := self_mem_nhdsWithin
  obtain ⟨t,htW,htD,htNear⟩ :=
    (hFreq.and_eventually (hEvt.and hNear)).exists
  let p' := (F).flow t p
  let z := B.coord (ι p')
  let a := z.1
  let y := z.2
  have hz : z∈B.domain := B.coord_mem _ htW.1
  have hp' : ι p'=B.point (a,y) := (B.point_coord _ htW.1).symm
  have ha : 0<a := (B.point_interior_iff z hz).mp (hp' ▸ StaticInterior.val_mem p')
  have hsmall : z∈ball (0,B.b) (r/4) := htW.2
  have haSmall : a<r/4 := by
    rw [mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] at hsmall
    exact (le_abs_self a).trans_lt hsmall.1
  have hy : y∈ball B.b r := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at hsmall
    exact lt_trans hsmall.2 (by linarith)
  have har : a<r := haSmall.trans (by linarith)
  have hlocal := collar_native_flow_agrees S hgap B hr hrect hy ha har p' hp'
  have hEnd := collar_native_flow_endpoint S hgap B hr hrect hy ha har p' hp'
  have htd := htD
  rw [hD.2.2] at htd
  have hSign : s = !upper := by
    by_contra hn
    have hpos : 0<collarShift s a (e-t) ∧ collarShift s a (e-t)<r := by
      cases upper <;> cases s
      · change 0<a-(pastTime S hgap p-t) ∧ a-(pastTime S hgap p-t)<r
        rcases abs_lt.mp htNear with ⟨hl,hu⟩
        change -(r/4)<pastTime S hgap p-t at hl
        change pastTime S hgap p-t<r/4 at hu
        exact ⟨by linarith [htd.1],by linarith⟩
      · simp at hn
      · simp at hn
      · change 0<a+(futureTime S hgap p-t) ∧ a+(futureTime S hgap p-t)<r
        rcases abs_lt.mp htNear with ⟨hl,hu⟩
        change -(r/4)<futureTime S hgap p-t at hl
        change futureTime S hgap p-t<r/4 at hu
        exact ⟨by linarith [htd.2],by linarith⟩
    have h' := (hlocal (e-t) ((mem_collarShiftInterval s a r _).mpr hpos)).1
    have hh := ((F).add_domain htD).mp h'
    rw [show t+(e-t)=e by ring] at hh
    exact he hh
  have hFace : collarFaceTime s a=e-t := by
    have hshift := timeDomain_shift S hgap p t htD
    calc
      _=(if s then pastTime S hgap p' else futureTime S hgap p') := hEnd.1.symm
      _=e-t := by
        rw [hSign]
        cases upper <;> simp [e,endpointTime,p',hshift.1,hshift.2]
  have hL := hEnd.2
  rw [hFace] at hL
  have hShiftLim : Tendsto (fun v : ℝ=>v-t) (𝓝[D p] e) (𝓝[D p'] (e-t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.sub continuous_const).continuousAt.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    apply ((F).add_domain htD).mpr
    rwa [show t+(v-t)=v by ring]
  have hEq : coverTrajectory S hgap p=ᶠ[𝓝[D p] e]
      (coverTrajectory S hgap p' ∘ fun v=>v-t) := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hmem : v-t∈D p' := ((F).add_domain htD).mpr (by rwa [show t+(v-t)=v by ring])
    have hh := (F).add_value htD hmem
    rw [show t+(v-t)=v by ring] at hh
    exact congrArg ι hh
  have hlim := (hL.comp hShiftLim).congr' hEq.symm
  have heq : q=B.point (0,y) := by
    by_contra hn
    obtain ⟨U,V,hU,hV,hqU,hzV,hd⟩ := t2_separation hn
    have hf := hq.frequently (hU.mem_nhds hqU)
    obtain ⟨w,hw1,hw2⟩ := (hf.and_eventually (hlim (hV.mem_nhds hzV))).exists
    exact Set.disjoint_left.mp hd hw1 hw2
  refine ⟨q,hqb,?_,?_⟩
  · rw [←hSign]; exact hs
  · rw [heq]; exact hlim

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
