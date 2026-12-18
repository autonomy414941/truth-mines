module

public import TruthMines.Pestov.Greatest
public import TruthMines.Pestov.Matching
public import TruthMines.Pestov.Envelope

/-! # A minimal flow that recovers the greatest ambit

If a compact flow maps onto the flow of orderings, the same extension
property holds for its enveloping ambit. Choose one lift of each
ordering once and for all. Evaluation at these fixed points is
continuous for the topology of pointwise convergence, even though
the section is just a function of sets. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Set Filter Topology
namespace TruthMines.Pestov

universe v

def ordering : Action Tree Orders where
  act := pull
  unit := pull_one
  mul := pull_mul
  cont := pull_continuous

theorem ordering_minimal : ordering.IsMinimal := ⟨⟨base⟩, pull_dense⟩

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem envelope_of_factor (a : Action Tree X) (f : X → Orders) (hf : a.Hom ordering f)
    (hs : Function.Surjective f) :
    Action.Greatest.{v} a.envelopeAction (a.embed 1) := by
  obtain ⟨j, hj⟩ := hs.hasRightInverse
  let r : a.Envelope → Orders → Orders := fun u x => f (u.val (j x))
  have hr : Continuous r := by
    apply continuous_pi
    intro x
    exact hf.1.comp ((continuous_apply (j x)).comp continuous_subtype_val)
  refine greatest_of_readout _ _ a.envelope_ambit r hr ?_
  intro g
  rw [a.orbit_embed]
  funext x
  change f (a.act (j x) g) = pull x g
  rw [hf.2, hj x]
  rfl

theorem ordering_greatest :
    Action.Greatest.{v} ordering.envelopeAction (ordering.embed 1) :=
  envelope_of_factor ordering id ⟨continuous_id, fun _ _ => rfl⟩ Function.surjective_id

theorem universal_greatest (a : Action Tree X) (ha : Action.UniversalMinimal.{0} a) :
    Action.Greatest.{v} a.envelopeAction (a.embed 1) := by
  obtain ⟨f, hf, hs⟩ := ha.2 ordering ordering_minimal
  exact envelope_of_factor a f hf hs

end TruthMines.Pestov
