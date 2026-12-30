module
public import WCCResearch.LabelEvents

/-!
# Strict and continuous crossing times on whole families

The time of hitting the inner front is unique and continuous where
the generator reaches it. No nonfocality or transversality of a smooth
cone is required. The set of labels that hit is relatively open.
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

variable {a : Data} {D : Development a} {S : Set Space}
variable {z : Label} {s t : ℝ}

def contact (D : Development a) (S : Set Space) (z : Label) (s : ℝ) : Prop :=
  0 < s ∧ onFront D (lateral D S) z.1 z.2 s

theorem contact_after (h : contact D S z s) (ht : t ∈ valid D z.1 z.2)
    (hu : unitLabel a z.1 z.2) (he : affine D z.1 z.2 t ∈ earlier D S) :
    s < t := by
  by_contra! hc
  obtain ⟨p,hp,hq⟩ := he
  have hb := hq.trans_causal (affine_order D hu ht h.2.1 hc)
  have hi : affine D z.1 z.2 s ∈ earlier D S := ⟨p,hp,hb⟩
  rw [earlier,D.orient.chronologicalFuture_eq_interior_causalFuture] at hi
  exact h.2.2.2.2 hi

theorem contact_before (h : contact D S z s) (ht : t ∈ valid D z.1 z.2)
    (hu : unitLabel a z.1 z.2) (he : affine D z.1 z.2 t ∉ closure (zone D S)) :
    t < s := by
  by_contra! hc
  exact he (zone_future D h.2.2.2.1 (affine_order D hu h.2.1 ht hc))

theorem contact_unique (hk : IsCompact (closure S)) (hgap : z.1 ∉ closure S)
    (hu : unitLabel a z.1 z.2) (h : contact D S z s) (h' : contact D S z t) : s = t := by
  rcases lt_trichotomy s t with hst|hst|hst
  · have he := strict_entry D hk hgap hu h.2.1 h'.2.1 h.1 hst h.2.2.2.1
    exact (lt_irrefl _ (contact_after h' h'.2.1 hu he)).elim
  · exact hst
  · have he := strict_entry D hk hgap hu h'.2.1 h.2.1 h'.1 hst h'.2.2.2.1
    exact (lt_irrefl _ (contact_after h h.2.1 hu he)).elim

theorem valid_observation (c : Exhaustion (phaseDomain D))
    (ht : t ∈ valid D z.1 z.2) (hp : 0 ≤ t) {U : Set D.M} (ho : IsOpen U)
    (he : affine D z.1 z.2 t ∈ U) :
    ∀ᶠ y : Label in 𝓝 z, t ∈ valid D y.1 y.2 ∧ affine D y.1 y.2 t ∈ U := by
  obtain ⟨k,hk⟩ := c.cofinal z t ht
  have hobs : observe c k t z ∈ U := by rwa [observe_eq c hk.le]
  filter_upwards [(c.continuous k).continuousAt.eventually (lt_mem_nhds hk),
    (observe_continuous c k hp).continuousAt.preimage_mem_nhds
      (ho.mem_nhds hobs)] with y hy h
  change t < c.time k y at hy
  change observe c k t y ∈ U at h
  rw [observe_eq c hy.le] at h
  exact ⟨time_valid c k y ⟨hp,hy.le⟩,h⟩

variable {X : Type*} [TopologicalSpace X] {l : X → Label}

theorem contact_right (c : Exhaustion (phaseDomain D))
    (hk : IsCompact (closure S)) (hgap : z.1 ∉ closure S)
    (hu : unitLabel a z.1 z.2) (h : contact D S z s) (b : ℝ) (hb : s < b) :
    ∃ t < b, 0 < t ∧ ∀ᶠ y : Label in 𝓝 z,
      t ∈ valid D y.1 y.2 ∧ affine D y.1 y.2 t ∈ earlier D S := by
  obtain ⟨k,hk'⟩ := c.cofinal z s h.2.1
  obtain ⟨t, ht, htb⟩ := exists_between (lt_min hb hk')
  have hp := h.1.trans ht
  have hv : t ∈ valid D z.1 z.2 :=
    time_valid c k z ⟨hp.le,(lt_min_iff.mp htb).2.le⟩
  have he := strict_entry D hk hgap hu h.2.1 hv h.1 ht h.2.2.2.1
  exact ⟨t,(lt_min_iff.mp htb).1,hp,valid_observation c hv hp.le
    (D.orient.isOpen_chronologicalFuture _) he⟩

theorem contact_left (c : Exhaustion (phaseDomain D))
    (hk : IsCompact (closure S)) (hgap : z.1 ∉ closure S)
    (hu : unitLabel a z.1 z.2) (h : contact D S z s) (b : ℝ) (hb : b < s) :
    ∃ t > b, ∀ᶠ y : Label in 𝓝 z,
      t ∈ valid D y.1 y.2 ∧ affine D y.1 y.2 t ∉ closure (zone D S) := by
  obtain ⟨t, ht, hts⟩ := exists_between (max_lt h.1 hb)
  have hp := (max_lt_iff.mp ht).1
  have hv := valid_between D h.2.1 ⟨hp.le,hts.le⟩
  have he : affine D z.1 z.2 t ∉ closure (zone D S) := by
    intro hc
    have hi := strict_entry D hk hgap hu hv h.2.1 hp hts hc
    exact lt_irrefl _ (contact_after h h.2.1 hu hi)
  exact ⟨t,(max_lt_iff.mp ht).2,
    valid_observation c hv hp.le isClosed_closure.isOpen_compl he⟩

theorem contact_open (hk : IsCompact (closure S)) (hl : Continuous l)
    (hgap : ∀ x, (l x).1 ∉ closure S) (hu : ∀ x, unitLabel a (l x).1 (l x).2) :
    IsOpen {x | ∃ s, contact D S (l x) s} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨s,hs⟩
  obtain ⟨t,_,hp,he⟩ := contact_right (phaseClock D) hk (hgap x) (hu x) hs _ (lt_add_one s)
  filter_upwards [hl.continuousAt.eventually he] with y hy
  obtain ⟨p,hp',hq⟩ := hy.2
  obtain ⟨r,hr,hc⟩ := bracket D hk (hgap y) (hu y) hy.1 hp.le
    (subset_closure ⟨p,hp',hq.causal⟩)
  exact ⟨r,hr.1,hc⟩

theorem contact_continuous (hk : IsCompact (closure S)) (hl : Continuous l)
    (hgap : ∀ x, (l x).1 ∉ closure S) (hu : ∀ x, unitLabel a (l x).1 (l x).2)
    {f : X → ℝ} (h : ∀ x, contact D S (l x) (f x)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨r,hr,he⟩ := contact_left (phaseClock D) hk (hgap x) (hu x) (h x) b hb
    filter_upwards [hl.continuousAt.eventually he] with y hy
    exact hr.trans (contact_before (h y) hy.1 (hu y) hy.2)
  · intro b hb
    obtain ⟨r,hr,_,he⟩ := contact_right (phaseClock D) hk (hgap x) (hu x) (h x) b hb
    filter_upwards [hl.continuousAt.eventually he] with y hy
    exact (contact_after (h y) hy.1 (hu y) hy.2).trans hr

end Rays


end Weighted
end TruthMines.Results.WeakCosmicCensorship
