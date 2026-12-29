module
public import WCCResearch.NestedTrials

/-!
# Pools fixed before the reference menu

For each leading class and each prescribed end in it, one countable set
of compact changes works simultaneously for all systems of open tests.
A separate sufficient direction needs only openness of the class map.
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

open TopologicalSpace Slices

variable {U : Set Data} {Y : Type} [MetricSpace Y]

abbrev Pools (U : Set Data) := ∀ t : TailRange U, Set (ClassData U t)
abbrev Models (U : Set Data) := ∀ t : TailRange U, ClassData U t

def Samples (D : Pools U) (a : Models U) : Prop :=
  ∀ t, (D t).Countable ∧ Dense (D t) ∧
    ∀ z ∈ D t, SameEnd z.val.val (a t).val.val

theorem models_exist (U : Set Data) : Nonempty (Models U) := by
  choose a h using classMap_surjective U
  exact ⟨fun t => ⟨a t, h t⟩⟩

theorem samples_exist (glue : ExactLift U) (a : Models U) :
    ∃ D, Samples D a := by
  have aux (t : TailRange U) : ∃ D : Set (ClassData U t), D.Countable ∧ Dense D ∧
      ∀ z ∈ D, SameEnd z.val.val (a t).val.val := by
    let _ := classMap_fiber_second t
    obtain ⟨D,hs,hc,hd⟩ := (dense_sameEnd_in_class glue t (a t)).exists_countable_dense_subset
    exact ⟨D,hc,hd,fun _ hz => hs hz⟩
  choose D h using aux
  exact ⟨D,h⟩

def SampleTests (D : Pools U) (R : Menu U Y) (b : ℕ → Set Y) : Prop :=
  ∀ᶠ t in residual (TailRange U), OpenPatches (D t) b (classTrial R t)

variable [CompleteSpace Y] [SecondCountableTopology Y]

theorem residual_of_samples (hu : IsOpen U) (hop : IsOpenMap (classMap U))
    (D : Pools U) (R : Menu U Y) {b : ℕ → Set Y} (h : SampleTests D R b) :
    meetsAll (menuTrial R) ∈ residual U := by
  let _ := hu.baireSpace
  let _ := (IsOpenQuotientMap.mk (classMap_surjective U)
    (continuous_classMap U) hop).baireSpace
  have hf (t : TailRange U) : SeparableSpace (ClassData U t) := by
    let _ := classMap_fiber_second t
    infer_instance
  have hb (t : TailRange U) : BaireSpace (ClassData U t) := by
    let _ := classMap_fiber_polish hu.isGδ t
    infer_instance
  apply (residual_iff_fibers (continuous_classMap U) hop hf hb
    (meetsAll_baire (menuTrial_open R))).mpr
  filter_upwards [h] with t ht
  exact meetsAll_of_patches ht

/-- Sufficient with arbitrary pools, without a gluing hypothesis,
representation hypothesis, or a finite stability hypothesis. -/
theorem claim_of_samples (hu : IsOpen U) (hd : Dense U) (hop : IsOpenMap (classMap U))
    (D : Pools U) (R : Menu U Y) {b : ℕ → Set Y} (h : SampleTests D R b) :
    Claim.weakCosmicCensorship := by
  apply claim_iff_residual.mpr
  apply (residual_iff_patch hu hd _).mpr
  exact mem_of_superset (residual_of_samples hu hop D R h) (meetsAll_censored R)

theorem samples_iff_allTests (hu : IsOpen U) (glue : ExactLift U)
    {D : Pools U} (hD : ∀ t, Dense (D t)) (R : Menu U Y)
    {b : ℕ → Set Y} (hb : IsTopologicalBasis (range b)) :
    SampleTests D R b ↔ meetsAll (menuTrial R) ∈ residual U := by
  refine ⟨residual_of_samples hu (classMap_open glue) D R,?_⟩
  intro h
  filter_upwards [(allTests_by_class hu glue R).mp h] with t ht
  let _ := classMap_fiber_polish hu.isGδ t
  exact patches_of_meetsAll (hD t) hb (classTrial_open R t) ht

theorem claim_iff_samples (hu : IsOpen U) (hd : Dense U) (glue : ExactLift U)
    {D : Pools U} {a : Models U} (hsamp : Samples D a) {R : Menu U Y} (hr : Represents R)
    (hs : StableAtComplete R) {b : ℕ → Set Y} (hb : IsTopologicalBasis (range b)) :
    Claim.weakCosmicCensorship ↔ SampleTests D R b := by
  rw [samples_iff_allTests hu glue (fun t => (hsamp t).2.1) R hb,
    meetsAll_eq_censored hr hs, claim_iff_residual]
  exact residual_iff_patch hu hd _


end Weighted
end TruthMines.Results.WeakCosmicCensorship
