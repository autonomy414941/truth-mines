module
public import WCCResearch.DefiningJets

/-!
# Describing connected smooth bounded domains by countably many tests

Connectivity on the negative set can be tested on pairs in any fixed countable
dense family. A compact connected witness to a connection survives small changes
of the function. The endpoints are only tested if both are strictly negative.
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

namespace Domains

open TopologicalSpace Metric

def negative (f : Scalar) : Set Space := {x | value f x < 0}

theorem negative_open (f : Scalar) : IsOpen (negative f) :=
  isOpen_lt (smooth f).continuous continuous_const

theorem value_at (x : Space) : Continuous (fun f : Scalar => value f x) :=
  eval_joint.comp (continuous_id.prodMk continuous_const)

/-- Compact universal quantification preserves openness. -/
theorem compact_open {A : Type*} [TopologicalSpace A] {P : A → Space → Prop}
    (hP : IsOpen {z : A × Space | P z.1 z.2}) {K : Set Space} (hk : IsCompact K) :
    IsOpen {a : A | ∀ x ∈ K, P a x} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro a ha
  have h : ({a} : Set A) ×ˢ K ⊆ {z : A × Space | P z.1 z.2} := by
    rintro ⟨b,x⟩ ⟨hb,hx⟩
    change b = a at hb
    exact hb.symm ▸ ha x hx
  obtain ⟨U,V,hu,_,hau,hkv,hs⟩ := generalized_tube_lemma isCompact_singleton hk hP h
  exact ⟨U,fun b hb x hx => @hs (b,x) ⟨hb,hkv hx⟩,hu,hau rfl⟩

def linked (x y : Space) : Set Scalar :=
  {f | ∃ K : Set Space, IsCompact K ∧ IsPreconnected K ∧
      x ∈ K ∧ y ∈ K ∧ K ⊆ negative f}

theorem linked_open (x y : Space) : IsOpen (linked x y) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro f ⟨K,hk,hc,hx,hy,hs⟩
  exact ⟨{g | ∀ z ∈ K, value g z < 0},
    fun g hg => ⟨K,hk,hc,hx,hy,fun z hz => hg z hz⟩,
    compact_open (P := fun g z => value g z < 0) (isOpen_lt eval_joint continuous_const) hk,
    fun z hz => hs hz⟩

theorem linked_of_connected {f : Scalar} (hf : IsConnected (negative f))
    {x y : Space} (hx : x ∈ negative f) (hy : y ∈ negative f) :
    f ∈ linked x y := by
  have hp := (negative_open f).isConnected_iff_isPathConnected.mp hf
  obtain ⟨p,hp'⟩ := hp.joinedIn x hx y hy
  refine ⟨range p,isCompact_range p.continuous,(isConnected_range p.continuous).2,
    ⟨0,p.source⟩,⟨1,p.target⟩,?_⟩
  rintro _ ⟨t,rfl⟩
  exact hp' t

theorem connected_by_dense {D : Set Space} (hd : Dense D) (f : Scalar) :
    IsConnected (negative f) ↔ (negative f).Nonempty ∧
      ∀ x ∈ D, ∀ y ∈ D, x ∈ negative f → y ∈ negative f → f ∈ linked x y := by
  constructor
  · exact fun h => ⟨h.1, fun _ _ _ _ hx hy => linked_of_connected h hx hy⟩
  rintro ⟨hne,h⟩
  refine ⟨hne,?_⟩
  intro U V hu hv hs hnu hnv
  obtain ⟨x,⟨hx,hxu⟩,hxd⟩ := hd.inter_open_nonempty _ ((negative_open f).inter hu) hnu
  obtain ⟨y,⟨hy,hyv⟩,hyd⟩ := hd.inter_open_nonempty _ ((negative_open f).inter hv) hnv
  obtain ⟨K,_,hk,hxk,hyk,hkn⟩ := h x hxd y hyd hx hy
  obtain ⟨z,hz,hz'⟩ := hk U V hu hv (hkn.trans hs) ⟨x,hxk,hxu⟩ ⟨y,hyk,hyv⟩
  exact ⟨z,hkn hz,hz'⟩

theorem negative_nonempty_open : IsOpen {f : Scalar | (negative f).Nonempty} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro f ⟨x,hx⟩
  exact ⟨{g | value g x < 0}, fun _ h => ⟨x,h⟩, isOpen_lt (value_at x) continuous_const,hx⟩

theorem connected_gdelta : IsGδ {f : Scalar | IsConnected (negative f)} := by
  let _ := smooth_polish
  obtain ⟨D,hc,hd⟩ := exists_countable_dense Space
  let F (x : Space) := {f : Scalar | 0 ≤ value f x}
  have hf (x : Space) : IsClosed (F x) := isClosed_le continuous_const (value_at x)
  have e : {f : Scalar | IsConnected (negative f)} =
      {f : Scalar | (negative f).Nonempty} ∩
        ⋂ x ∈ D, ⋂ y ∈ D, F x ∪ F y ∪ linked x y := by
    ext f
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_union,connected_by_dense hd]
    refine and_congr_right fun _ => forall_congr' fun x => forall_congr' fun _ =>
      forall_congr' fun y => forall_congr' fun _ => ?_
    change (value f x < 0 → value f y < 0 → f ∈ linked x y) ↔
      (0 ≤ value f x ∨ 0 ≤ value f y) ∨ f ∈ linked x y
    by_cases hx : value f x < 0
    · by_cases hy : value f y < 0
      · simp [hx,hy,not_le.mpr hx,not_le.mpr hy]
      · simp [hy,le_of_not_gt hy]
    · simp [hx,le_of_not_gt hx]
  rw [e]
  exact negative_nonempty_open.isGδ.inter (IsGδ.biInter hc fun x _ =>
    IsGδ.biInter hc fun y _ => ((hf x).union (hf y)).isGδ.union (linked_open x y).isGδ)

end Domains

end Weighted
end TruthMines.Results.WeakCosmicCensorship
