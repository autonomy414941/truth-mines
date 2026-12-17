module

public import TruthMines.Pestov.Readout

/-! # The canonical map is an isomorphism

For any choice of greatest ambit and universal minimal flow, obtain
both directions from the universal properties and use density on
the distinguished orbit. In particular this concerns the pointed map
induced by the group translations themselves. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Set Filter Topology
namespace TruthMines.Pestov

universe u w

variable {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]

def Canonical (a : Action Tree X) (s : X) (b : Action Tree Y) (F : X → b.Envelope) : Prop :=
  a.Hom b.envelopeAction F ∧ F s = b.embed 1

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
theorem on_orbit {a : Action Tree X} {s : X} {b : Action Tree Y}
    {F : X → b.Envelope} (hf : Canonical a s b F) (g : Tree) : F (a.act s g) = b.embed g := by
  rw [hf.1.2, hf.2, b.orbit_embed]

theorem canonical_iso {a : Action Tree X} {s : X} (ha : Action.Greatest.{w} a s)
    {b : Action Tree Y} (hb : Action.UniversalMinimal.{0} b) :
    ∃ e : X ≃ₜ b.Envelope, Canonical a s b e ∧
      ∀ F : X → b.Envelope, Canonical a s b F → F = e := by
  obtain ⟨F, hf, hfs, he⟩ := ha.2 b.envelopeAction _ b.envelope_ambit
  have hc : Canonical a s b F := ⟨hf, he⟩
  obtain ⟨J, hj, -, hj'⟩ := (universal_greatest.{u} b hb).2 a s ha.1
  have hl : J ∘ F = id := by
    refine ha.1.equalizer (hj.1.comp hf.1) continuous_id ?_
    funext g
    change J (F (a.act s g)) = a.act s g
    rw [hf.2, he, hj.2, hj']
  have hi : Function.Injective F :=
    Function.LeftInverse.injective (show Function.LeftInverse J F from fun x => congrFun hl x)
  let d : X ≃ b.Envelope := Equiv.ofBijective F ⟨hi, hfs⟩
  let e : X ≃ₜ b.Envelope := (show Continuous d from hf.1).homeoOfEquivCompactToT2
  refine ⟨e, hc, ?_⟩
  intro L hL
  change L = F
  refine ha.1.equalizer hL.1.1 hf.1 ?_
  funext g
  exact (on_orbit hL g).trans (on_orbit hc g).symm

end TruthMines.Pestov
