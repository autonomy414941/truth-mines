module

public import TruthMines.Results.Pestov.Statement

/-! # Basic lemmas for right flows -/

@[expose] public noncomputable section

open scoped Classical
open Finset Set Filter Topology
namespace TruthMines.Results.Pestov

variable {G X Y : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace Y]

namespace Action

variable (a : Action G X) (b : Action G Y)

theorem cont_at_group (g : G) : Continuous fun x => a.act x g :=
  a.cont.comp (continuous_id.prodMk continuous_const)

theorem hom_of_dense [T2Space Y] {s : X} {t : Y} (hs : DenseRange (a.act s))
    {f : X → Y} (hf : Continuous f) (ht : ∀ g, f (a.act s g) = b.act t g) :
    a.Hom b f ∧ f s = t := by
  refine ⟨⟨hf, ?_⟩, by simpa only [a.unit, b.unit] using ht 1⟩
  intro x g
  have hh : (fun y => f (a.act y g)) = fun y => b.act (f y) g := by
    refine hs.equalizer (hf.comp (a.cont_at_group g)) ((b.cont_at_group g).comp hf) ?_
    funext h
    change f (a.act (a.act s h) g) = b.act (f (a.act s h)) g
    rw [← a.mul, ht, ht, b.mul]
  exact congrFun hh x

end Action

theorem onto_of_dense [CompactSpace X] [T2Space Y] {f : X → Y} (hf : Continuous f)
    (hd : DenseRange f) : Function.Surjective f := by
  intro y
  have h : y ∈ closure (Set.range f) := hd y
  rwa [(isCompact_range hf).isClosed.closure_eq] at h

end TruthMines.Results.Pestov
