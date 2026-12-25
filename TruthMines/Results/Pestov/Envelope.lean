module

public import TruthMines.Results.Pestov.Dynamics

/-! # Properties of the enveloping ambit of a compact flow -/

@[expose] public noncomputable section

open scoped Classical
open Finset Set Filter Topology
namespace TruthMines.Results.Pestov

variable {G X Y : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace Y]

namespace Action

variable (a : Action G X)

instance [CompactSpace X] : CompactSpace a.Envelope :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

theorem embed_dense : DenseRange a.embed := by
  intro p
  apply closure_subtype.mpr
  refine closure_mono ?_ p.property
  rintro _ ⟨g, rfl⟩
  exact ⟨a.embed g, Set.mem_range_self g, rfl⟩

theorem embed_one : (a.embed 1).val = id := funext a.unit

theorem post_mem (q : a.Envelope) (g : G) :
    (fun x => a.act (q.val x) g) ∈ closure (Set.range a.shift) :=
  (a.envelopeAction.act q g).property

theorem embed_mul (g h : G) :
    a.envelopeAction.act (a.embed g) h = a.embed (g * h) :=
  Subtype.ext (funext fun x => (a.mul x g h).symm)

theorem orbit_embed (g : G) : a.envelopeAction.act (a.embed 1) g = a.embed g := by
  rw [embed_mul, one_mul]

theorem envelope_ambit : DenseRange (a.envelopeAction.act (a.embed 1)) := by
  rw [funext a.orbit_embed]
  exact a.embed_dense

end Action

end TruthMines.Results.Pestov
