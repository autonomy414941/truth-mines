module
public import WCCResearch.ContactTimes
public import WCCResearch.RimLabels

/-!
# Uniform finite budgets on compact label families

The compactness bound applies to each separate test and to any continuous
cofinal clock. Crossing times for the incoming test are selected on the
entire rim and their continuity is a theorem.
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

variable {a : Data} {D : Development a} (c : Exhaustion (phaseDomain D))

theorem compact_budget {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {l : X → Label} (hl : Continuous l) {f : X → ℝ} (hf : Continuous f)
    (h : ∀ x, f x ∈ valid D (l x).1 (l x).2) :
    ∃ k : ℕ, ∀ x, f x < (k : ℝ) ∧ f x < c.time k (l x) := by
  let U (k : ℕ) : Set X := {x | f x < (k : ℝ) ∧ f x < c.time k (l x)}
  have ho (k : ℕ) : IsOpen (U k) :=
    (isOpen_lt hf continuous_const).inter (isOpen_lt hf ((c.continuous k).comp hl))
  have hm : Monotone U := by
    intro j k hjk x hx
    exact ⟨hx.1.trans_le (Nat.cast_le.mpr hjk),
      hx.2.trans_le ((c.strict (l x)).monotone hjk)⟩
  have hu : univ ⊆ ⋃ k, U k := by
    intro x _
    obtain ⟨j,hj⟩ := exists_nat_gt (f x)
    obtain ⟨k,hk⟩ := c.cofinal (l x) (f x) (h x)
    refine mem_iUnion.mpr ⟨max j k,hj.trans_le (Nat.cast_le.mpr (le_max_left _ _)),?_⟩
    exact hk.trans_le ((c.strict (l x)).monotone (le_max_right _ _))
  obtain ⟨k,hk⟩ := isCompact_univ.elim_directed_cover U ho hu hm.directed_le
  exact ⟨k,fun x => hk (mem_univ x)⟩

/-- Only watch the first k positive integers. -/
def window (R B : Cut a) (n k : ℕ) : Set Label :=
  ⋃ j ∈ Icc 1 k, crossingSet c R.region j k ∩ endSet c B.regionᶜ ((j : ℝ)+(n+1)) k

theorem window_closed (R B : Cut a) (n k : ℕ) : IsClosed (window c R B n k) :=
  (finite_Icc 1 k).isClosed_biUnion (fun j _ =>
    (crossingSet_closed c R.region j k).inter (endSet_closed c _ (by positivity) _))

theorem window_iff {R B : Cut a} {n k : ℕ} {z : Label} :
    z ∈ window c R B n k ↔ ∃ j : ℕ, 0 < j ∧ j ≤ k ∧
      affine D z.1 z.2 j ∈ closure (zone D R.region) ∧
      z ∈ endSet c B.regionᶜ ((j : ℝ)+(n+1)) k := by
  constructor
  · intro h
    obtain ⟨j,hj,⟨_,hi⟩,he⟩ := mem_iUnion₂.mp h
    exact ⟨j,hj.1,hj.2,hi,he⟩
  · rintro ⟨j,hj,hk,hi,he⟩
    exact mem_iUnion₂.mpr ⟨j,⟨hj,hk⟩,⟨(le_add_of_nonneg_right (by positivity)).trans
      he.1,hi⟩,he⟩

theorem endSet_mono {U : Set Space} {t : ℝ} {k m : ℕ} (h : k ≤ m) :
    endSet c U t k ⊆ endSet c U t m := by
  intro z hz
  exact ⟨hz.1.trans ((c.strict z).monotone h),hz.2⟩

theorem window_mono {R B : Cut a} {n k m : ℕ} (h : k ≤ m) :
    window c R B n k ⊆ window c R B n m := by
  intro z hz
  obtain ⟨j,hj,hk,hi,he⟩ := (window_iff c).mp hz
  exact (window_iff c).mpr ⟨j,hj,hk.trans h,hi,endSet_mono c h he⟩

variable {R B : Cut a} {n : ℕ}

theorem outgoing_budget
    (ho : ∀ x ∈ frontier R.region, ∀ t ∈ Ioo (0 : ℝ) (((n+2 : ℕ) : ℝ)+1),
      onFront D (outgoingFront D R) x (R.normal x) t) :
    ∃ k, ∀ x : Rim R, outwardLabel R x ∈ endSet c R.region ((n : ℝ)+1) k := by
  let := rim_compact R
  have hp : 0 < (n : ℝ)+1 := by positivity
  have he (x : Rim R) := ho x x.property _ (show (n : ℝ)+1 ∈ Ioo 0 (((n+2 : ℕ) : ℝ)+1)
    from ⟨hp,by push_cast; linarith⟩)
  obtain ⟨k,hk⟩ := compact_budget c (outward_continuous R)
    (continuous_const (y := (n : ℝ)+1)) (fun x => (he x).1)
  exact ⟨k,fun x => ⟨(hk x).2.le,(at_time D (frontier_subset_closure x.property)
    (outward_unit R x.property) (he x).1 hp).mp (he x)⟩⟩

theorem incoming_budget (h : reachesLength D R B (((n+2 : ℕ) : ℝ)+1)) :
    ∃ k, ∀ x : Rim B, inwardLabel B x ∈ window c R B n k := by
  let := rim_compact B
  choose f hf ht using (fun x : Rim B => show ∃ s, contact D R.region (inwardLabel B x) s ∧
    ∀ t ∈ Ioo 0 (s+(((n+2 : ℕ) : ℝ)+1)),
      onFront D (incomingFront D B) x (-B.normal x) t from by
        obtain ⟨s,hs,hs',hh⟩ := h.2 x x.property
        exact ⟨s,⟨hs,hs'⟩,hh⟩)
  have hfc := contact_continuous R.compact (inward_continuous B)
    (fun x => gap_of_nested h.1 x.property) (fun x => inward_unit B x.property) hf
  let L (x : Rim B) := f x+1+((n : ℝ)+1)
  have hc : Continuous L := (hfc.add continuous_const).add continuous_const
  have hv (x : Rim B) : L x ∈ valid D x (-B.normal x) := by
    have hp := (hf x).1
    exact (ht x (L x) ⟨by unfold L; positivity,by unfold L; push_cast; linarith⟩).1
  obtain ⟨k,hk⟩ := compact_budget c (inward_continuous B) hc hv
  refine ⟨k,fun x => ?_⟩
  let j := ⌊f x⌋₊ + 1
  have hjs : f x < (j : ℝ) := by simpa [j] using Nat.lt_floor_add_one (f x)
  have hsj : (j : ℝ) ≤ f x + 1 := by
    simpa [j] using add_le_add_left (Nat.floor_le (hf x).1.le) (1 : ℝ)
  have hjL : (j : ℝ) + ((n : ℝ)+1) ≤ L x := add_le_add_left hsj _
  have hj' : (j : ℝ) ≤ L x :=
    (le_add_of_nonneg_right (by positivity)).trans hjL
  have hjk : j ≤ k := Nat.cast_le (α := ℝ) |>.mp (hj'.trans (hk x).1.le)
  have hu := inward_unit B x.property
  have hjv := valid_between D (hv x) ⟨Nat.cast_nonneg j,hj'⟩
  have hp : 0 < (j : ℝ) + ((n : ℝ)+1) := by positivity
  have he := ht x _ (show (j : ℝ) + ((n : ℝ)+1) ∈
    Ioo 0 (f x+(((n+2 : ℕ) : ℝ)+1)) from ⟨hp,by push_cast; linarith⟩)
  exact (window_iff c).mpr ⟨j,Nat.succ_pos _,hjk,zone_future D (hf x).2.2.2.1
    (affine_order D hu (hf x).2.1 hjv hjs.le),hjL.trans (hk x).2.le,
    (at_time D (rim_complement x.property) hu he.1 hp).mp he⟩

end Rays


end Weighted
end TruthMines.Results.WeakCosmicCensorship
