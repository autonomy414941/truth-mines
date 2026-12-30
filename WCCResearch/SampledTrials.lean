module
public import WCCResearch.RimBudgets

/-!
# Exact sampled tests with one finite integer budget

All labels on each of two compact rims can be replaced by fixed dense
sequences. The positive integers watched on the incoming rim and the
exhaustion times used on both rims have one common finite upper bound.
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
variable {R B : Cut a} {n k : ℕ}

/-- Test only the first m labels of each fixed sample. -/
def finiteTable (R B : Cut a) (n k m : ℕ) : Prop :=
  ∀ i < m, outwardLabel R (sample R i) ∈ endSet c R.region ((n : ℝ)+1) k ∧
    inwardLabel B (sample B i) ∈ window c R B n k

theorem all_samples :
    (∀ m, finiteTable c R B n k m) ↔
    (∀ x : Rim R, outwardLabel R x ∈ endSet c R.region ((n : ℝ)+1) k) ∧
    (∀ y : Rim B, inwardLabel B y ∈ window c R B n k) := by
  constructor
  · intro h
    constructor
    · intro x
      apply (sample_dense R).induction_on (p := fun z =>
        outwardLabel R z ∈ endSet c R.region ((n : ℝ)+1) k) x
      · exact (endSet_closed c R.region (by positivity) k).preimage (outward_continuous R)
      exact fun i => (h (i+1) i (Nat.lt_succ_self i)).1
    · intro y
      apply (sample_dense B).induction_on (p := fun z =>
        inwardLabel B z ∈ window c R B n k) y
      · exact (window_closed c R B n k).preimage (inward_continuous B)
      exact fun i => (h (i+1) i (Nat.lt_succ_self i)).2
  · rintro ⟨ho,hi⟩ m i _
    exact ⟨ho _,hi _⟩

def sampledTrial (R : Cut a) (n : ℕ) : Prop :=
  ∃ B : Cut a, closure R.region ⊆ B.region ∧
    ∃ k : ℕ, ∀ m : ℕ, finiteTable c R B n k m

theorem trial_of_sampled (h : sampledTrial c R n) : trial D R n := by
  obtain ⟨B,hn,k,hs⟩ := h
  obtain ⟨ho,hi⟩ := (all_samples c).mp hs
  apply trial_of_integer c
  refine ⟨?_,B,hn,?_⟩
  · intro x hx
    have he := ho ⟨x,hx⟩
    exact ⟨⟨k,he.1⟩,he.2⟩
  · intro y hy
    obtain ⟨j,hj,_,hz,ht,he⟩ := (window_iff c).mp (hi ⟨y,hy⟩)
    exact ⟨j,hj,hz,⟨k,ht⟩,he⟩

theorem sampled_of_trial (h : trial D R (n+2)) : sampledTrial c R n := by
  obtain ⟨ho,B,hi⟩ := h
  obtain ⟨k,hk⟩ := outgoing_budget c ho
  obtain ⟨r,hr⟩ := incoming_budget c hi
  exact ⟨B,hi.1,max k r,(all_samples c).mpr
    ⟨fun x => endSet_mono c (le_max_left _ _) (hk x),
      fun y => window_mono c (le_max_right _ _) (hr y)⟩⟩

theorem complete_iff_sampled :
    completeFutureNullInfinity D ↔ ∃ R : Cut a, ∀ n : ℕ, sampledTrial c R n := by
  rw [complete_iff_trials]
  exact ⟨fun ⟨R,h⟩ => ⟨R,fun n => sampled_of_trial c (h (n+2))⟩,
    fun ⟨R,h⟩ => ⟨R,fun n => trial_of_sampled c (h n)⟩⟩

/-- The order of the cut, integer budget and sample count is essential. -/
theorem claim_iff_sampled :
    Claim.weakCosmicCensorship ↔
      ∀ᶠ a in residual Data, ∃ R : Cut a, ∀ n : ℕ, ∃ D : Development a,
        ∃ B : Cut a, closure R.region ⊆ B.region ∧
          ∃ k : ℕ, ∀ m : ℕ, finiteTable (phaseClock D) R B n k m := by
  rw [claim_iff_native]
  apply eventually_congr
  filter_upwards with a
  constructor
  · rintro ⟨R,h⟩
    refine ⟨R,fun n => ?_⟩
    obtain ⟨D,hD⟩ := h (n+2)
    exact ⟨D,sampled_of_trial (phaseClock D) hD⟩
  · rintro ⟨R,h⟩
    refine ⟨R,fun n => ?_⟩
    obtain ⟨D,hD⟩ := h n
    exact ⟨D,trial_of_sampled (phaseClock D) hD⟩

end Rays


end Weighted
end TruthMines.Results.WeakCosmicCensorship
