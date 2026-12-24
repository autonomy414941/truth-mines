module

public import TruthMines.Core.Geometry.Lorentzian.ManifoldFlow.Composition

/-! # Openness and joint smoothness of the whole maximal domain

A time is called good when it is defined for all nearby starting
events and depends smoothly on them. Genuine uniformly defined local
flows extend any good time in both directions. Good times are therefore
relatively closed as well as open along the connected maximal
interval: near a limit time the same local manifold flow applies to a
nearby good time. This is the continuation step of the fundamental
theorem on flows, with no global chart or completeness hypothesis.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.ManifoldFlow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Iₚ" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E))
variable {X : (p : M) → TangentSpace 𝓘(ℝ,E) p}
variable (hX : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (X p)))

include hX

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Every local smooth flow is the restriction of the unique maximal
flow, by its actual integral curve evidence. -/
theorem LocalFlowAt.agrees {z : M} (F : LocalFlowAt X z) {t : ℝ} {q : M}
    (ht : t ∈ Ioo (-F.radius) F.radius) (hq : q ∈ F.neighborhood) :
    t ∈ timeDomain X q ∧ maximalFlow X t q = F.flow t q := by
  have hz : (0:ℝ) ∈ Ioo (-F.radius) F.radius := ⟨by linarith [F.radius_pos],F.radius_pos⟩
  have w := witness_of_curve hz (F.zero q hq) (F.integral q hq) ht
  exact ⟨⟨_,w⟩,flow_eq_of_witness hX w⟩

/-- The true maximal flow domain in time times the manifold. -/
def maximalFlowDomain (X : (p : M) → TangentSpace I₀ p) : Set (ℝ × M) :=
  {z | z.1 ∈ timeDomain X z.2}

/-- A time for which the maximal flow is defined and smooth on an open
neighborhood of the specified initial point. -/
def goodTimes (X : (p : M) → TangentSpace I₀ p) (p : M) : Set ℝ :=
  {t | ∃ W : Set M, IsOpen W ∧ p ∈ W ∧
    (∀ q ∈ W, t ∈ timeDomain X q) ∧ ContMDiffOn I₀ I₀ ∞ (maximalFlow X t) W}

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Composition with a genuine local parameter-dependent flow extends
smoothness of the fixed-time slice from one good time to all sufficiently
nearby times. -/
theorem goodTime_extend {p z : M} {s t : ℝ} (hs : s ∈ goodTimes X p)
    (F : LocalFlowAt X z) (hx : maximalFlow X s p ∈ F.neighborhood)
    (ht : t ∈ Ioo (-F.radius) F.radius) : s+t ∈ goodTimes X p := by
  obtain ⟨W,oW,hp,dom,sm⟩ := hs
  let U := W ∩ maximalFlow X s ⁻¹' F.neighborhood
  have oU : IsOpen U := sm.continuousOn.isOpen_inter_preimage oW F.open_neighborhood
  have sub : U ⊆ W := inter_subset_left
  have hU : p ∈ U := ⟨hp,hx⟩
  have ev (q : M) (hq : q ∈ U) : s+t ∈ timeDomain X q ∧
      maximalFlow X (s+t) q = F.flow t (maximalFlow X s q) := by
    have a := F.agrees hX ht hq.2
    have b := flow_add_forward hX (dom q hq.1) a.1
    exact ⟨b.1,b.2.trans a.2⟩
  have hsm : ContMDiffOn I₀ I₀ ∞ (fun q => F.flow t (maximalFlow X s q)) U :=
    F.smooth.comp (contMDiff_const.contMDiffOn.prodMk (sm.mono sub)) (fun _ hq => ⟨ht,hq.2⟩)
  exact ⟨U,oU,hU,fun q hq => (ev q hq).1,hsm.congr (fun q hq => (ev q hq).2)⟩

/-- The good times form an open subset of the real parameter line. -/
theorem goodTimes_isOpen (p : M) : IsOpen (goodTimes X p) := by
  apply isOpen_iff_mem_nhds.2
  intro s hs
  obtain ⟨F⟩ := exists_localFlowAt X hX (maximalFlow X s p)
  have h : s ∈ Ioo (s-F.radius) (s+F.radius) :=
    ⟨by linarith [F.radius_pos],by linarith [F.radius_pos]⟩
  apply Filter.mem_of_superset (isOpen_Ioo.mem_nhds h)
  intro t ht
  have step : t-s ∈ Ioo (-F.radius) F.radius := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have e := goodTime_extend hX hs F F.point_mem step
  rw [show s+(t-s)=t by ring] at e
  exact e

/-- Every maximal time is good. The closure step uses continuity
of its actual integral curve and the already established uniformly
defined local manifold flow around the limit event. -/
theorem all_goodTimes (p : M) : timeDomain X p ⊆ goodTimes X p := by
  have pre : IsPreconnected (timeDomain X p) := (timeDomain_ordConnected p).isPreconnected
  have zero : (0:ℝ) ∈ goodTimes X p := by
    refine ⟨univ,isOpen_univ,mem_univ _,fun q _ => zero_mem_timeDomain hX q,?_⟩
    exact contMDiff_id.contMDiffOn.congr (fun q _ => flow_zero hX q)
  apply pre.subset_of_closure_inter_subset (goodTimes_isOpen hX p)
    ⟨0,zero_mem_timeDomain hX p,zero⟩
  rintro t ⟨cl,ht⟩
  obtain ⟨F⟩ := exists_localFlowAt X hX (maximalFlow X t p)
  have ct : ContinuousAt (fun s => maximalFlow X s p) t :=
    (flow_integral hX p).continuousOn.continuousAt ((timeDomain_isOpen p).mem_nhds ht)
  have near : {s | maximalFlow X s p ∈ F.neighborhood} ∈ 𝓝 t :=
    ct.preimage_mem_nhds (F.open_neighborhood.mem_nhds F.point_mem)
  have tt : t ∈ Ioo (t-F.radius) (t+F.radius) :=
    ⟨by linarith [F.radius_pos],by linarith [F.radius_pos]⟩
  obtain ⟨s,⟨hs,hw⟩,good⟩ := mem_closure_iff_nhds.1 cl _
    (inter_mem (isOpen_Ioo.mem_nhds tt) near)
  have step : t-s ∈ Ioo (-F.radius) F.radius := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have e := goodTime_extend hX good F hw step
  rw [show s+(t-s)=t by ring] at e
  exact e

/-- At every point of the maximal flow domain there is a genuine open
rectangle on which the jointly smooth local-flow formula applies. -/
theorem maximalFlow_neighborhood {z : ℝ × M} (hz : z ∈ maximalFlowDomain X) :
    ∃ U : Set (ℝ × M), IsOpen U ∧ z ∈ U ∧ U ⊆ maximalFlowDomain X ∧
      ContMDiffOn Iₚ I₀ ∞ (fun w : ℝ × M => maximalFlow X w.1 w.2) U := by
  rcases z with ⟨s,p⟩
  obtain ⟨W,oW,hp,dom,sm⟩ := all_goodTimes hX p hz
  obtain ⟨F⟩ := exists_localFlowAt X hX (maximalFlow X s p)
  let V := W ∩ maximalFlow X s ⁻¹' F.neighborhood
  have oV : IsOpen V := sm.continuousOn.isOpen_inter_preimage oW F.open_neighborhood
  have pv : p ∈ V := ⟨hp,F.point_mem⟩
  let J := Ioo (s-F.radius) (s+F.radius)
  have sJ : s ∈ J := ⟨by linarith [F.radius_pos],by linarith [F.radius_pos]⟩
  let U := J ×ˢ V
  have oU : IsOpen U := isOpen_Ioo.prod oV
  have step (t : ℝ) (ht : t ∈ J) : t-s ∈ Ioo (-F.radius) F.radius :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have ev (w : ℝ × M) (hw : w ∈ U) :
      w ∈ maximalFlowDomain X ∧
      maximalFlow X w.1 w.2 = F.flow (w.1-s) (maximalFlow X s w.2) := by
    have a := F.agrees hX (step w.1 hw.1) hw.2.2
    have b := flow_add_forward hX (dom w.2 hw.2.1) a.1
    rw [show s+(w.1-s)=w.1 by ring] at b
    exact ⟨b.1,b.2.trans a.2⟩
  have shift : ContMDiff Iₚ 𝓘(ℝ,ℝ) ∞ (fun w : ℝ × M => w.1-s) :=
    ((contDiff_id.sub contDiff_const).contMDiff).comp contMDiff_fst
  have pair : ContMDiffOn Iₚ Iₚ ∞ (fun w : ℝ × M => (w.1-s,maximalFlow X s w.2)) U :=
    shift.contMDiffOn.prodMk
      (sm.comp contMDiff_snd.contMDiffOn (fun _ hw => hw.2.1))
  have cs : ContMDiffOn Iₚ I₀ ∞ (fun w : ℝ × M => F.flow (w.1-s) (maximalFlow X s w.2)) U :=
    F.smooth.comp pair (fun w hw => ⟨step w.1 hw.1,hw.2.2⟩)
  exact ⟨U,oU,⟨sJ,pv⟩,fun w hw => (ev w hw).1,cs.congr (fun w hw => (ev w hw).2)⟩

/-- The entire maximal domain is open in the actual product manifold. -/
theorem maximalFlowDomain_isOpen : IsOpen (maximalFlowDomain X) := by
  apply isOpen_iff_mem_nhds.2
  intro z hz
  obtain ⟨U,oU,mem,sub,_⟩ := maximalFlow_neighborhood hX hz
  exact Filter.mem_of_superset (oU.mem_nhds mem) sub

/-- The actual maximal flow is jointly smooth in time and initial point
on its whole domain. -/
theorem maximalFlow_smooth : ContMDiffOn Iₚ I₀ ∞ (fun z : ℝ × M => maximalFlow X z.1 z.2)
    (maximalFlowDomain X) := by
  intro z hz
  obtain ⟨U,oU,mem,_,sm⟩ := maximalFlow_neighborhood hX hz
  exact (sm.contMDiffAt (oU.mem_nhds mem)).contMDiffWithinAt

end TruthMines.Core.Geometry.Lorentzian.ManifoldFlow
