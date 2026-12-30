module
public import WCCResearch.FrontEndpoints

/-!
# Integer endpoint tests for the exact completeness assertion

A test looks at the two incoming events at times j and j+n+1. No crossing
time has to be supplied. The time j is allowed to vary along the rim. The
two-unit margin in the reverse implication permits the integer rounding.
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

variable {a : Data} {D : Development a}

theorem outward_unit (B : Cut a) {x : Space} (hx : x ∈ frontier B.region) :
    unitLabel a x (B.normal x) := (B.outward x hx).1

theorem inward_unit (B : Cut a) {x : Space} (hx : x ∈ frontier B.region) :
    unitLabel a x (-B.normal x) := by
  unfold unitLabel
  simp [map_neg, (B.outward x hx).1]

theorem rim_complement {B : Cut a} {x : Space} (hx : x ∈ frontier B.region) :
    x ∈ closure B.regionᶜ := by
  exact frontier_subset_closure (show x ∈ frontier B.regionᶜ by rwa [frontier_compl])

theorem gap_of_nested {R B : Cut a} (hn : closure R.region ⊆ B.region)
    {x : Space} (hx : x ∈ frontier B.region) : x ∉ closure R.region := by
  intro h
  have hb := hn h
  rw [B.inside] at hb
  rw [B.boundary] at hx
  exact (show B.defining x < 0 from hb).ne hx

/-- The clock cost and the causal comparison are both checked at one endpoint. -/
def safeEnd (D : Development a) (c : Exhaustion (phaseDomain D))
    (U : Set Space) (x v : Space) (t : ℝ) : Prop :=
  (∃ k, t ≤ c.time k (x,v)) ∧ affine D x v t ∉ earlier D U

theorem safeEnd_iff (c : Exhaustion (phaseDomain D)) {U : Set Space}
    {x v : Space} {t : ℝ} (hu : unitLabel a x v) (hx : x ∈ closure U) (ht : 0 < t) :
    safeEnd D c U x v t ↔ onFront D (lateral D U) x v t := by
  constructor
  · rintro ⟨⟨k,hk⟩,he⟩
    have hm : t ∈ valid D x v := time_valid c k (x,v) ⟨ht.le,hk⟩
    exact (at_time D hx hu hm ht).mpr he
  · intro h
    obtain ⟨k,hk⟩ := c.cofinal (x,v) t h.1
    exact ⟨⟨k,hk.le⟩,(at_time D hx hu h.1 ht).mp h⟩

/-- The integer at the first incoming event is not an affine renormalization. -/
def integerTrial (D : Development a) (c : Exhaustion (phaseDomain D))
    (R : Cut a) (n : ℕ) : Prop :=
  (∀ x ∈ frontier R.region,
    safeEnd D c R.region x (R.normal x) ((n : ℝ)+1)) ∧
  ∃ B : Cut a, closure R.region ⊆ B.region ∧
    ∀ x ∈ frontier B.region, ∃ j : ℕ, 0 < j ∧
      affine D x (-B.normal x) j ∈ closure (zone D R.region) ∧
      safeEnd D c B.regionᶜ x (-B.normal x) ((j : ℝ)+((n : ℝ)+1))

theorem trial_of_integer (c : Exhaustion (phaseDomain D)) {R : Cut a} {n : ℕ}
    (h : integerTrial D c R n) : trial D R n := by
  obtain ⟨ho,B,hn,hi⟩ := h
  refine ⟨?_,B,hn,?_⟩
  · intro x hx t ht
    obtain ⟨⟨k,hk⟩,he⟩ := ho x hx
    exact prior D (frontier_subset_closure hx) (outward_unit R hx)
      (time_valid c k (x,R.normal x) ⟨by positivity,hk⟩) he ht.1 ht.2.le
  · intro x hx
    obtain ⟨j,hj,hz,⟨k,hk⟩,he⟩ := hi x hx
    have hu := inward_unit B hx
    have hm : (j : ℝ)+((n : ℝ)+1) ∈ valid D x (-B.normal x) :=
      time_valid c k (x,-B.normal x) ⟨by positivity,hk⟩
    have hjm : (j : ℝ) ∈ valid D x (-B.normal x) :=
      valid_between D hm ⟨by positivity, le_add_of_nonneg_right (by positivity)⟩
    obtain ⟨s,hs,hs'⟩ := bracket D R.compact (gap_of_nested hn hx)
      hu hjm (by positivity) hz
    refine ⟨s,hs.1,hs',?_⟩
    intro t ht
    exact prior D (rim_complement hx) hu hm he ht.1
      (ht.2.le.trans (add_le_add_left hs.2 _))

theorem integer_of_trial (c : Exhaustion (phaseDomain D)) {R : Cut a} {n : ℕ}
    (h : trial D R (n+2)) : integerTrial D c R n := by
  obtain ⟨ho,B,hn,hi⟩ := h
  refine ⟨?_,B,hn,?_⟩
  · intro x hx
    exact (safeEnd_iff c (outward_unit R hx) (frontier_subset_closure hx)
      (by positivity)).mpr (ho x hx _ ⟨by positivity,by push_cast; linarith⟩)
  · intro x hx
    obtain ⟨s,hs,hz,ht⟩ := hi x hx
    let j := ⌊s⌋₊ + 1
    have hjs : s < (j : ℝ) := by
      simpa [j] using Nat.lt_floor_add_one s
    have hsj : (j : ℝ) ≤ s + 1 := by
      simpa [j] using add_le_add_left (Nat.floor_le hs.le) (1 : ℝ)
    have hpos : 0 < (j : ℝ)+((n : ℝ)+1) := by positivity
    have hfinal := ht _ (show (j : ℝ)+((n : ℝ)+1) ∈
        Ioo 0 (s+(((n+2 : ℕ) : ℝ)+1)) from
        ⟨hpos, by push_cast; linarith⟩)
    have hu := inward_unit B hx
    have hjm : (j : ℝ) ∈ valid D x (-B.normal x) :=
      valid_between D hfinal.1 ⟨(hs.trans hjs).le,le_add_of_nonneg_right (by positivity)⟩
    exact ⟨j, Nat.succ_pos _, zone_future D hz.2.2.1
      (affine_order D hu hz.1 hjm hjs.le),
      (safeEnd_iff c hu (rim_complement hx) hpos).mpr hfinal⟩

theorem complete_iff_integer (c : Exhaustion (phaseDomain D)) :
    completeFutureNullInfinity D ↔ ∃ R : Cut a, ∀ n : ℕ, integerTrial D c R n := by
  rw [complete_iff_trials]
  exact ⟨fun ⟨R,h⟩ => ⟨R,fun n => integer_of_trial c (h (n+2))⟩,
    fun ⟨R,h⟩ => ⟨R,fun n => trial_of_integer c (h n)⟩⟩

/-- The original claim, including all representatives of the MGHD. -/
theorem claim_iff_integer :
    Claim.weakCosmicCensorship ↔
      ∀ᶠ a in residual Data, ∃ R : Cut a, ∀ n : ℕ, ∃ D : Development a,
        integerTrial D (phaseClock D) R n := by
  rw [claim_iff_native]
  apply eventually_congr
  filter_upwards with a
  constructor
  · rintro ⟨R,h⟩
    refine ⟨R,fun n => ?_⟩
    obtain ⟨D,hD⟩ := h (n+2)
    exact ⟨D,integer_of_trial (phaseClock D) hD⟩
  · rintro ⟨R,h⟩
    refine ⟨R,fun n => ?_⟩
    obtain ⟨D,hD⟩ := h n
    exact ⟨D,trial_of_integer (phaseClock D) hD⟩

end Rays


end Weighted
end TruthMines.Results.WeakCosmicCensorship
