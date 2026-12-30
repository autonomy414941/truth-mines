module
public import WCCResearch.MarkedOrder

/-!
# Front membership using a single endpoint and a crossing bracket

At a positive affine time, absence of a timelike competitor tests the
entire earlier part of the generator. A later point in the closed causal
future of the inner cut certifies a crossing after affine time zero.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship

namespace Weighted

open TruthMines.Core.Geometry.Lorentzian.MGHD
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TopologicalSpace

namespace Rays

variable {a : Data} (D : Development a)
variable {x v : Space} {S : Set Space} {r t : ℝ}

abbrev zone (U : Set Space) := D.orient.causalFuture (D.marking.map '' U)
abbrev earlier (U : Set Space) := D.orient.chronologicalFuture (D.marking.map '' U)

theorem at_time (hs : x ∈ closure S) (hu : unitLabel a x v)
    (ht : t ∈ valid D x v) (hp : 0 < t) :
    onFront D (lateral D S) x v t ↔ affine D x v t ∉ earlier D S :=
  ⟨fun h => (front_shadow D hs (affine_from D hu ht hp.le)
     (above_slice D hu ht hp)).mp h.2,
   fun h => ⟨ht, (front_shadow D hs (affine_from D hu ht hp.le)
     (above_slice D hu ht hp)).mpr h⟩⟩

theorem prior (hs : x ∈ closure S) (hu : unitLabel a x v)
    (ht : t ∈ valid D x v) (h : affine D x v t ∉ earlier D S)
    (hr : 0 < r) (hrt : r ≤ t) : onFront D (lateral D S) x v r := by
  have hm := valid_between D ht ⟨hr.le,hrt⟩
  rw [at_time D hs hu hm hr]
  rintro ⟨p,hp,hpr⟩
  exact h ⟨p,hp,hpr.trans_causal (affine_order D hu hm ht hrt)⟩

theorem zone_future {p q : D.M} (hp : p ∈ closure (zone D S))
    (hc : D.orient.Causal p q) : q ∈ closure (zone D S) := by
  have sub : {w | D.orient.Chronological q w} ⊆ zone D S := by
    intro w hw
    have hmem : p ∈ D.orient.chronologicalPast {w} :=
      ⟨w,rfl,hc.trans_chronological hw⟩
    obtain ⟨z,⟨u,hu,hzu⟩,b,hb,hbz⟩ := mem_closure_iff_nhds.mp hp _
      ((D.orient.isOpen_chronologicalPast {w}).mem_nhds hmem)
    change u = w at hu
    subst u
    exact ⟨b,hb,hbz.trans hzu.causal⟩
  exact closure_mono sub (D.orient.self_mem_closure_chronological q).1

theorem initial_gap (hk : IsCompact (closure S)) (hx : x ∉ closure S) :
    D.marking.map x ∉ closure (zone D S) := by
  let A := D.marking.map '' closure S
  let P := {z : D.M × D.M | D.orient.Causal z.1 z.2}
  have hA : IsCompact A := hk.image D.marking.embedded.contMDiff.continuous
  have hP : IsClosed P := globallyHyperbolic_isClosed_causal D.stronglyCausal D.compactDiamonds
  have hdis : A ×ˢ {D.marking.map x} ⊆ Pᶜ := by
    rintro ⟨p,q⟩ ⟨⟨y,hy,rfl⟩,hq⟩ hc
    change q = D.marking.map x at hq
    subst q
    have he := marked_acausal D (mem_range_self y) (mem_range_self x) hc
    exact hx ((D.marking.embedded.isEmbedding.injective he) ▸ hy)
  obtain ⟨U,V,_,ho,hu,hv,h⟩ := generalized_tube_lemma hA isCompact_singleton
    hP.isOpen_compl hdis
  intro hc
  obtain ⟨z,hz,p,⟨y,hy,rfl⟩,he⟩ :=
    mem_closure_iff_nhds.mp hc _ (ho.mem_nhds (hv rfl))
  exact h (show (D.marking.map y,z) ∈ U ×ˢ V from
    ⟨hu (mem_image_of_mem _ (subset_closure hy)),hz⟩) he

theorem meet {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y} {A : Set Y}
    (ht : 0 ≤ t) (hf : ContinuousOn f (Icc 0 t))
    (ho : f 0 ∉ closure A) (hi : f t ∈ closure A) :
    ∃ s ∈ Ioc 0 t, f s ∈ frontier A := by
  by_contra! h
  have ht' : f t ∈ interior A := by
    by_contra hn
    have hpos : 0 < t := ht.lt_of_ne (by intro he; subst t; exact ho hi)
    exact h t ⟨hpos,le_rfl⟩ ⟨hi,hn⟩
  have sub : f '' Icc 0 t ⊆ interior A ∪ (closure A)ᶜ := by
    rintro _ ⟨s,hs,rfl⟩
    by_cases hm : f s ∈ closure A
    · left
      have hp : 0 < s := hs.1.lt_of_ne (by intro he; subst s; exact ho hm)
      exact of_not_not (fun hn => h s ⟨hp,hs.2⟩ ⟨hm,hn⟩)
    · exact Or.inr hm
  obtain ⟨z, _, hi', ho'⟩ := isPreconnected_Icc.image f hf _ _
    isOpen_interior isClosed_closure.isOpen_compl sub
    ⟨_,mem_image_of_mem f (right_mem_Icc.mpr ht),ht'⟩
    ⟨_,mem_image_of_mem f (left_mem_Icc.mpr ht),ho⟩
  exact ho' (subset_closure (interior_subset hi'))

theorem bracket (hk : IsCompact (closure S)) (hx : x ∉ closure S)
    (hu : unitLabel a x v) (ht : t ∈ valid D x v) (hp : 0 ≤ t)
    (he : affine D x v t ∈ closure (zone D S)) :
    ∃ s ∈ Ioc 0 t, onFront D (lateral D S) x v s := by
  have hf : ContinuousOn (affine D x v) (Icc 0 t) :=
    (maximalGeodesic_spec (Transfer.conn D) (Transfer.reg D)
      (phase D x v)).1.1.continuousOn.mono (fun _ hs => valid_between D ht hs)
  obtain ⟨s,hs,h⟩ := meet hp hf (by rw [affine_zero]; exact initial_gap D hk hx) he
  have hm := valid_between D ht (Ioc_subset_Icc_self hs)
  exact ⟨s,hs,hm,above_slice D hu hm hs.1,h⟩

end Rays


end Weighted
end TruthMines.Results.WeakCosmicCensorship
