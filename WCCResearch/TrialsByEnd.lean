module
public import WCCResearch.OpenTrials
public import WCCResearch.TailClass
public import WCCResearch.AffineTrials

/-!
# Testing the affine assertion by compact changes of prescribed exteriors

For any countable menu of reference rules this gives a sufficient condition for
the actual claim, and an obstruction if that claim fails. All continuity needed
for the reduction is encoded by the interior of each finite test. No evolution
bound or density of this interior is postulated as a theorem.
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

open OpenTests

abbrev References := ℕ → (a : Data) → Cut a

def stableTrial (R : References) (i n : ℕ) : Set Data :=
  interior {a | verifiedTrial a (R i a) n}

theorem stableTrial_open (R : References) (i n : ℕ) : IsOpen (stableTrial R i n) :=
  isOpen_interior

theorem stableTrial_antitone (R : References) (i : ℕ) : Antitone (stableTrial R i) := by
  intro m n h
  exact interior_mono (fun a ha => verifiedTrial_antitone a (R i a) h ha)

theorem success_censored (R : References) :
    success (stableTrial R) ⊆ {a | censored a} := by
  rintro a ⟨i,h⟩
  exact censored_of_trials a (R i a) (fun n =>
    (interior_subset : interior {b | verifiedTrial b (R i b) n} ⊆
      {b | verifiedTrial b (R i b) n}) (h n))

theorem claim_of_covered (R : References) (h : Dense (covered (stableTrial R))) :
    Claim.weakCosmicCensorship :=
  claim_iff_residual.mpr (mem_of_superset (residual_success _ (stableTrial_open R) h)
    (success_censored R))

/-- A menu with failure of the claim admits a nonempty open set on which
each requested finite sublist has a uniform obstruction on a smaller open set.
The numerical bound, as well as the smaller open set, may depend on the sublist. -/
theorem obstruction_of_failure (R : References) (h : ¬ Claim.weakCosmicCensorship) :
    ∃ O : Set Data, IsOpen O ∧ O.Nonempty ∧ obstructed (stableTrial R) O := by
  apply obstruction _ (stableTrial_open R) (stableTrial_antitone R)
  exact fun hs => h (claim_iff_residual.mpr (mem_of_superset hs (success_censored R)))

/-- Take the union of compact changes of the specified exact ends. -/
def exactPool (S : Set Data) : Set Data := {a | ∃ b ∈ S, SameEnd a b}

/-- Take the corresponding union of leading-tail classes. -/
def tailPool (S : Set Data) : Set Data := {a | ∃ b ∈ S, SameTail a b}

theorem exactPool_sub_tailPool (S : Set Data) : exactPool S ⊆ tailPool S := by
  rintro a ⟨b,hb,h⟩
  exact ⟨b,hb,sameEnd_sameTail h⟩

/-- The nontrivial direction of exact end gluing is an explicit hypothesis here. -/
theorem dense_exactPool_of_gluing (S : Set Data) (hd : Dense (tailPool S))
    (glue : ∀ b ∈ S, tailClass b ⊆ closure {a | SameEnd a b}) :
    Dense (exactPool S) := by
  have h : tailPool S ⊆ closure (exactPool S) := by
    rintro a ⟨b,hb,ha⟩
    have sub : {y | SameEnd y b} ⊆ exactPool S := fun _ hy => ⟨b,hb,hy⟩
    exact closure_mono sub (glue b hb ha)
  exact fun a => closure_minimal h isClosed_closure (hd a)

theorem closure_inter_dense {X : Type} [TopologicalSpace X] {V Z : Set X}
    (hv : IsOpen V) (hz : Dense Z) : closure (V ∩ Z) = closure V := by
  apply Subset.antisymm (closure_mono inter_subset_left)
  apply closure_minimal _ isClosed_closure
  intro x hx
  apply mem_closure_iff.mpr
  intro U hu hux
  obtain ⟨y,⟨hy,hv'⟩,hz'⟩ := hz.inter_open_nonempty (U ∩ V) (hu.inter hv) ⟨x,hux,hx⟩
  exact ⟨y,hy,hv',hz'⟩

def byEnd (R : References) (S : Set Data) (i n : ℕ) : Set Data :=
  stableTrial R i n ∩ exactPool S

theorem covered_byEnd (R : References) (S : Set Data) (hd : Dense (exactPool S)) :
    covered (byEnd R S) = covered (stableTrial R) := by
  unfold covered zone byEnd
  simp_rw [fun i n => closure_inter_dense (stableTrial_open R i n) hd]

/-- For any dense pool of exact ends, testing only its centers gives an exact
characterization of residual success for the chosen countable menu. -/
theorem residual_success_iff_byEnd (R : References) (S : Set Data) (hd : Dense (exactPool S)) :
    success (stableTrial R) ∈ residual Data ↔ Dense (covered (byEnd R S)) := by
  rw [covered_byEnd R S hd]
  exact success_iff _ (stableTrial_open R)

/-- The actual censorship claim follows from the local approximation condition.
This implication needs no density theorem for the end pool. -/
theorem claim_of_byEnd (R : References) (S : Set Data)
    (h : Dense (covered (byEnd R S))) : Claim.weakCosmicCensorship := by
  apply claim_of_covered R
  apply h.mono
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  refine mem_iUnion.mpr ⟨i,interior_mono (subset_iInter fun n => ?_) hi⟩
  exact (iInter_subset _ n).trans (closure_mono inter_subset_left)


end Weighted
end TruthMines.Results.WeakCosmicCensorship
