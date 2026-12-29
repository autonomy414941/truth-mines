module
public import WCCResearch.DataBaire

/-!
# Finite tests for the actual affine claim

The same reference cut is used at every integer. The incoming cut can change.
All intervals use the maximal affine flow and the true causal boundaries.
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
variable {a : Data} {D : Development a}

theorem reachesLength_mono {R B : Cut a} {A A' : ℝ} (h : reachesLength D R B A)
    (hAA : A' ≤ A) : reachesLength D R B A' := by
  refine ⟨h.1,?_⟩
  intro x hx
  obtain ⟨s,hs,ho,hf⟩ := h.2 x hx
  refine ⟨s,hs,ho,?_⟩
  intro t ht
  exact hf t ⟨ht.1,ht.2.trans_le (add_le_add_right hAA _)⟩

/-- A test on one development. Both lengths are finite and equal to n+1. -/
def trial (D : Development a) (R : Cut a) (n : ℕ) : Prop :=
  (∀ x ∈ frontier R.region, ∀ t ∈ Ioo (0 : ℝ) ((n : ℝ)+1),
     onFront D (outgoingFront D R) x (R.normal x) t) ∧
  ∃ B : Cut a, reachesLength D R B ((n : ℝ)+1)

theorem trial_antitone (D : Development a) (R : Cut a) :
    Antitone (trial D R) := by
  intro n m hnm h
  have le : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := add_le_add_left (Nat.cast_le.mpr hnm) _
  obtain ⟨B,hB⟩ := h.2
  exact ⟨fun x hx t ht => h.1 x hx t ⟨ht.1,ht.2.trans_le le⟩,B,reachesLength_mono hB le⟩

theorem complete_iff_trials (D : Development a) :
    completeFutureNullInfinity D ↔ ∃ R : Cut a, ∀ n : ℕ, trial D R n := by
  constructor
  · rintro ⟨R,hR,h⟩
    refine ⟨R,fun n => ⟨fun x hx t ht => hR x hx t ht.1, h _ ?_⟩⟩
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
  · rintro ⟨R,h⟩
    refine ⟨R,?_,?_⟩
    · intro x hx t ht
      obtain ⟨n,hn⟩ := exists_nat_gt t
      exact (h n).1 x hx t ⟨ht,hn.trans (lt_add_one _)⟩
    · intro A _
      obtain ⟨n,hn⟩ := exists_nat_gt A
      obtain ⟨B,hB⟩ := (h n).2
      exact ⟨B,reachesLength_mono hB (hn.trans (lt_add_one _)).le⟩

/-- One reference for each datum, independent of the test and of representatives. -/
def verifiedTrial (a : Data) (R : Cut a) (n : ℕ) : Prop :=
  (∃ D : Development a, IsMaximalDevelopment.{0,0,0,0,0} D) ∧
  ∀ D : Development a, IsMaximalDevelopment.{0,0,0,0,0} D → trial D R n

theorem verifiedTrial_antitone (a : Data) (R : Cut a) :
    Antitone (verifiedTrial a R) := by
  intro n m hnm h
  exact ⟨h.1,fun D hd => trial_antitone D R hnm (h.2 D hd)⟩

theorem censored_of_trials (a : Data) (R : Cut a) (h : ∀ n, verifiedTrial a R n) :
    censored a := by
  refine ⟨(h 0).1,?_⟩
  intro D hd
  exact (complete_iff_trials D).mpr ⟨R,fun n => (h n).2 D hd⟩

theorem censored_iff_per_development :
    censored a ↔ (∃ D : Development a, IsMaximalDevelopment.{0,0,0,0,0} D) ∧
      ∀ D : Development a, IsMaximalDevelopment.{0,0,0,0,0} D →
        ∃ R : Cut a, ∀ n : ℕ, trial D R n := by
  simp only [censored, complete_iff_trials]


end Weighted
end TruthMines.Results.WeakCosmicCensorship
