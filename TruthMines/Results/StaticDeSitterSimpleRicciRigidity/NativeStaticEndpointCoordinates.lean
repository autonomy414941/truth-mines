/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticActualBoundaryEndpoints

/-! # Actual endpoint labels and their local coordinate descriptions -/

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

def boundaryEnd (p : A) (upper : Bool) : C :=
  Classical.choose (actual_endpoint_boundary S hgap p upper)

theorem boundaryEnd_spec (p : A) (upper : Bool) :
    boundaryEnd S hgap p upper∈I3.boundary C ∧
    boundaryEnd S hgap p upper=boundarySection S hgap (!upper)
      (proj S hgap (boundaryEnd S hgap p upper)) ∧
    Tendsto (coverTrajectory S hgap p) (𝓝[D p] (endpointTime S hgap p upper))
      (𝓝 (boundaryEnd S hgap p upper)) :=
  Classical.choose_spec (actual_endpoint_boundary S hgap p upper)

theorem boundaryEnd_unique (p : A) (upper : Bool) {q : C}
    (hq : Tendsto (coverTrajectory S hgap p) (𝓝[D p] (endpointTime S hgap p upper)) (𝓝 q)) :
    boundaryEnd S hgap p upper=q := by
  have : NeBot (𝓝[D p] (endpointTime S hgap p upper)) := endpointTime_neBot S hgap p upper
  exact tendsto_nhds_unique (boundaryEnd_spec S hgap p upper).2.2 hq

theorem endpointTime_shift (p : A) (t : ℝ) (ht : t∈D p) (upper : Bool) :
    endpointTime S hgap ((F).flow t p) upper=endpointTime S hgap p upper-t := by
  have h := timeDomain_shift S hgap p t ht
  cases upper
  · exact h.1
  · exact h.2

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem coverTrajectory_shift (p : A) {s t : ℝ} (hs : s∈D p) (ht : t∈D p) :
    coverTrajectory S hgap p t=coverTrajectory S hgap ((F).flow s p) (t-s) := by
  have ht' : t-s∈D ((F).flow s p) :=
    ((F).add_domain hs).mpr (by rwa [show s+(t-s)=t by ring])
  have h := (F).add_value hs ht'
  rw [show s+(t-s)=t by ring] at h
  exact congrArg ι h

theorem boundaryEnd_shift (p : A) (t : ℝ) (ht : t∈D p) (upper : Bool) :
    boundaryEnd S hgap ((F).flow t p) upper=boundaryEnd S hgap p upper := by
  let p' := (F).flow t p
  let e := endpointTime S hgap p upper
  have he := endpointTime_shift S hgap p t ht upper
  have hT : Tendsto (fun v : ℝ=>v+t) (𝓝[D p'] (endpointTime S hgap p' upper)) (𝓝[D p] e) := by
    rw [show endpointTime S hgap p' upper=e-t from he]
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hC : Continuous (fun v : ℝ=>v+t) := continuous_id.add continuous_const
      have h := hC.continuousAt (x:=e-t)
      change Tendsto (fun v : ℝ=>v+t) (𝓝 (e-t)) (𝓝 (e-t+t)) at h
      rw [show e-t+t=e by ring] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      have h := ((F).add_domain ht).mp hv
      rwa [add_comm] at h
  have hEq : (coverTrajectory S hgap p ∘ fun v=>v+t) =ᶠ[𝓝[D p'] (endpointTime S hgap p' upper)]
      coverTrajectory S hgap p' := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hh := (F).add_value ht hv
    rw [add_comm] at hh
    exact congrArg ι hh
  exact boundaryEnd_unique S hgap p' upper
    (((boundaryEnd_spec S hgap p upper).2.2.comp hT).congr' hEq)

def travelLength (p : A) : ℝ := futureTime S hgap p-pastTime S hgap p

theorem travelLength_pos (p : A) : 0<travelLength S hgap p := by
  have h := timeDomain_bounds S hgap p
  unfold travelLength
  linarith [h.1,h.2.1]

theorem travelLength_shift (p : A) (t : ℝ) (ht : t∈D p) :
    travelLength S hgap ((F).flow t p)=travelLength S hgap p := by
  have h := timeDomain_shift S hgap p t ht
  unfold travelLength
  rw [h.1,h.2]
  ring

theorem collar_local_endpoint_label {z : C} {upper : Bool}
    (B : NativeBoundaryCollar z (inwardLine S hgap (!upper))) {r a : ℝ}
    (hr : 0<r) (hrect : ball (0,B.b) r⊆B.model.source) {y : HalfSpaceTangentialEuc}
    (hy : y∈ball B.b r) (ha : 0<a) (har : a<r) (p : A) (hp : ι p=B.point (a,y)) :
    endpointTime S hgap p upper=collarFaceTime (!upper) a ∧
      boundaryEnd S hgap p upper=B.point (0,y) := by
  have h := collar_native_flow_endpoint S hgap B hr hrect hy ha har p hp
  have he : endpointTime S hgap p upper=collarFaceTime (!upper) a := by
    cases upper <;> exact h.1
  refine ⟨he,boundaryEnd_unique S hgap p upper ?_⟩
  rw [he]
  exact h.2

/-- Actual endpoint sign selects the corresponding boundary collar, not
    an independently chosen orientation. -/
theorem exists_endpoint_collar (p : A) (upper : Bool) :
    Nonempty (NativeBoundaryCollar (boundaryEnd S hgap p upper) (inwardLine S hgap (!upper))) := by
  let q := boundaryEnd S hgap p upper
  have hq := boundaryEnd_spec S hgap p upper
  obtain ⟨s,hs,B⟩ := exists_cover_boundary_collar S hgap q hq.1
  have hp : proj S hgap q∈I3.boundary M := by
    have hz := hq.1
    rw [cover_boundary_eq] at hz
    exact hz
  have hs' : s = !upper := by
    by_contra hn
    have hh : boundarySection S hgap s (proj S hgap q)=
        boundarySection S hgap (!upper) (proj S hgap q) := hs.symm.trans hq.2.1
    cases s <;> cases upper
    · exact boundarySection_ne S hgap hp hh.symm
    · exact hn rfl
    · exact hn rfl
    · exact boundarySection_ne S hgap hp hh
  subst s
  exact B

/-- Each finite endpoint is described near a suitably shifted interior
    point by the normal time and face point of a true local collar. -/
theorem endpoint_local_coordinates (p : A) (upper : Bool) :
    ∃ (B : NativeBoundaryCollar (boundaryEnd S hgap p upper) (inwardLine S hgap (!upper)))
      (r t : ℝ), 0<r ∧ ball (0,B.b) r⊆B.model.source ∧ t∈D p ∧
      ι ((F).flow t p)∈B.neighborhood ∧
      B.coord (ι ((F).flow t p))∈ball (0,B.b) r := by
  let q := boundaryEnd S hgap p upper
  let B := Classical.choice (exists_endpoint_collar S hgap p upper)
  obtain ⟨r,hr,_,hrect⟩ := B.exists_rect
  let W := B.neighborhood∩B.coord ⁻¹' ball (0,B.b) r
  have hW : IsOpen W := B.coord_continuousOn.isOpen_inter_preimage B.neighborhood_open isOpen_ball
  have hqW : q∈W := ⟨B.neighborhood_center,by
    change B.coord q∈ball (0,B.b) r
    rw [B.coord_center]; exact mem_ball_self hr⟩
  have : NeBot (𝓝[D p] (endpointTime S hgap p upper)) := endpointTime_neBot S hgap p upper
  have hh : ∀ᶠ t in 𝓝[D p] (endpointTime S hgap p upper), coverTrajectory S hgap p t∈W :=
    (boundaryEnd_spec S hgap p upper).2.2 (hW.mem_nhds hqW)
  have hD : ∀ᶠ t in 𝓝[D p] (endpointTime S hgap p upper), t∈D p := self_mem_nhdsWithin
  obtain ⟨t,htW,htD⟩ := (hh.and hD).exists
  exact ⟨B,r,t,hr,hrect,htD,htW.1,htW.2⟩

theorem endpointTime_boundaryEnd_continuousAt (p : A) (upper : Bool) :
    ContinuousAt (fun p=>endpointTime S hgap p upper) p ∧
    ContinuousAt (fun p=>boundaryEnd S hgap p upper) p := by
  obtain ⟨B,r,t,hr,hrect,ht,hN,hZ⟩ := endpoint_local_coordinates S hgap p upper
  let φ : A→C := fun p=>ι ((F).flow t p)
  let k : A→CollarCoord := B.coord ∘ φ
  have hflowD : (fun q : A=>(t,q)) ⁻¹' (F).domain∈𝓝 p :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds ((F).open_domain.mem_nhds ht)
  have hφ : ContinuousAt φ p := by
    have hF := ((F).smooth.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun q hq=>hq)).contMDiffAt hflowD
    exact StaticInterior.val_continuous.continuousAt.comp hF.continuousAt
  have hφN : ∀ᶠ q in 𝓝 p, φ q∈B.neighborhood :=
    hφ.preimage_mem_nhds (B.neighborhood_open.mem_nhds hN)
  have hk : ContinuousAt k p := by
    have hcB : ContinuousAt B.coord (φ p) :=
      B.coord_continuousOn.continuousAt (B.neighborhood_open.mem_nhds hN)
    exact hcB.comp hφ
  have hK : ∀ᶠ q in 𝓝 p, k q∈ball (0,B.b) r :=
    hk.preimage_mem_nhds (isOpen_ball.mem_nhds hZ)
  have hev : ∀ᶠ q in 𝓝 p,
      endpointTime S hgap q upper=t+collarFaceTime (!upper) (k q).1 ∧
      boundaryEnd S hgap q upper=B.point (0,(k q).2) := by
    filter_upwards [hflowD,hφN,hK] with q hq hqn hqk
    let q' := (F).flow t q
    let z := k q
    have hz : z∈B.domain := B.coord_mem (φ q) hqn
    have hq' : ι q'=B.point z := (B.point_coord (φ q) hqn).symm
    have ha : 0<z.1 := (B.point_interior_iff z hz).mp (hq' ▸ StaticInterior.val_mem q')
    have hzR : z∈ball (0,B.b) r := hqk
    rw [mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ha,max_lt_iff] at hzR
    have hcl := collar_local_endpoint_label S hgap B hr hrect hzR.2 ha hzR.1 q' hq'
    refine ⟨?_,?_⟩
    · have hh := endpointTime_shift S hgap q t hq upper
      change endpointTime S hgap q' upper=endpointTime S hgap q upper-t at hh
      linarith [hcl.1,hh]
    · rw [←boundaryEnd_shift S hgap q t hq upper]
      exact hcl.2
  have hc : ContinuousAt (fun q=>t+collarFaceTime (!upper) (k q).1) p := by
    cases upper
    · exact continuous_const.continuousAt.add (continuous_fst.continuousAt.comp hk).neg
    · exact continuous_const.continuousAt.add (continuous_fst.continuousAt.comp hk)
  have hpFace : (0,(k p).2)∈B.domain := by
    have hzR : k p∈ball (0,B.b) r := hZ
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at hzR
    refine ⟨hrect ?_,le_rfl,mem_univ _⟩
    simpa only [mem_ball,dist_prod_same_left] using hzR.2
  have hfaceMap : ContinuousAt (fun q : A=>((0:ℝ),(k q).2)) p :=
    continuousAt_const.prodMk (continuous_snd.continuousAt.comp hk)
  have hm : ∀ᶠ q in 𝓝 p, (0,(k q).2)∈B.domain := by
    filter_upwards [hK] with q hq
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at hq
    refine ⟨hrect ?_,le_rfl,mem_univ _⟩
    simpa only [mem_ball,dist_prod_same_left] using hq.2
  have hB : ContinuousAt (fun q=>B.point (0,(k q).2)) p :=
    (B.point_continuousOn _ hpFace).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hfaceMap.tendsto,hm⟩)
  exact ⟨hc.congr (hev.mono fun _ h=>h.1.symm),hB.congr (hev.mono fun _ h=>h.2.symm)⟩

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
