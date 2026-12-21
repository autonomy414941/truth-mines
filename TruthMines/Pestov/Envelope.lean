module

public import TruthMines.Pestov.Dynamics

/-! # The enveloping ambit of a compact flow

Its points are functions, with the topology of pointwise convergence.
No continuity requirement is imposed on a limit function. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Set Filter Topology
namespace TruthMines.Pestov

variable {G X Y : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace Y]

namespace Action

variable (a : Action G X)

/-- Right translation by g. -/
def shift (g : G) : X → X := fun x => a.act x g

abbrev Envelope := ↥(closure (Set.range a.shift))

instance [CompactSpace X] : CompactSpace a.Envelope :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

def embed (g : G) : a.Envelope := ⟨a.shift g, subset_closure (Set.mem_range_self g)⟩

theorem embed_dense : DenseRange a.embed := by
  intro p
  apply closure_subtype.mpr
  refine closure_mono ?_ p.property
  rintro _ ⟨g, rfl⟩
  exact ⟨a.embed g, Set.mem_range_self g, rfl⟩

theorem embed_one : (a.embed 1).val = id := funext a.unit

theorem post_mem (q : a.Envelope) (g : G) :
    (fun x => a.act (q.val x) g) ∈ closure (Set.range a.shift) := by
  let f : (X → X) → X → X := fun u x => a.act (u x) g
  have hc : Continuous f :=
    continuous_pi fun x => (a.cont_at_group g).comp (continuous_apply x)
  have he : f '' Set.range a.shift ⊆ Set.range a.shift := by
    rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨h*g, funext (fun x => a.mul x h g)⟩
  exact closure_mono he (image_closure_subset_closure_image hc ⟨q.val, q.property, rfl⟩)

def envelopeAction : Action G a.Envelope where
  act q g := ⟨_, a.post_mem q g⟩
  unit q := Subtype.ext (funext fun x => a.unit (q.val x))
  mul q g h := Subtype.ext (funext fun x => a.mul (q.val x) g h)
  cont := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro x
    have h₁ : Continuous fun p : a.Envelope × G => p.1.val :=
      continuous_subtype_val.comp continuous_fst
    exact a.cont.comp (((continuous_apply x).comp h₁).prodMk continuous_snd)

theorem embed_mul (g h : G) :
    a.envelopeAction.act (a.embed g) h = a.embed (g*h) :=
  Subtype.ext (funext fun x => (a.mul x g h).symm)

theorem orbit_embed (g : G) : a.envelopeAction.act (a.embed 1) g = a.embed g := by
  rw [embed_mul, one_mul]

theorem envelope_ambit : DenseRange (a.envelopeAction.act (a.embed 1)) := by
  rw [funext a.orbit_embed]
  exact a.embed_dense

end Action

end TruthMines.Pestov
