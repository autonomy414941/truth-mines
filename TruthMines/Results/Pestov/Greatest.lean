module

public import TruthMines.Results.Pestov.Graph
public import TruthMines.Results.Pestov.Coding

/-! # The extension property from tuple coding

The two limits in a putative nonsingleton graph fiber have disjoint
neighborhoods. Shrink the first so that the action of a neighborhood
of the identity keeps it disjoint from the second. Tuple coding makes
such disjointness impossible. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Set Filter Topology
namespace TruthMines.Results.Pestov

universe v

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem graph_unique (f : Tree → X) (r : X → Orders → Orders) (hr : Continuous r)
    (ht : ∀ g, r (f g) = translate g) [T2Space Y] (b : Action Tree Y) (t : Y)
    (x : X) (y z : Y) (hy : (x,y) ∈ graph f (b.act t))
    (hz : (x,z) ∈ graph f (b.act t)) : y = z := by
  by_contra hn
  obtain ⟨P, Q, hp, hq, hyP, hzQ, hd⟩ := t2_separation hn
  have hc : {p : Y × Tree | b.act p.1 p.2 ∈ P} ∈ 𝓝 (y,1) :=
    (hp.preimage b.cont).mem_nhds (show b.act y 1 ∈ P by rwa [b.unit])
  obtain ⟨V, hv, U, hu, hVU⟩ := mem_nhds_prod_iff.mp hc
  let B := b.act t ⁻¹' V
  obtain ⟨W, hw, hW⟩ := copy_near (r x) U hu B
  have hW' : r ⁻¹' W ∈ 𝓝 x := hr.continuousAt.preimage_mem_nhds hw
  obtain ⟨g, hg, hg'⟩ := visit hy hW' hv
  obtain ⟨h, hh, hh'⟩ := visit hz hW' (hq.mem_nhds hzQ)
  obtain ⟨a, ha, hau⟩ := hW g h (ht g ▸ Set.mem_preimage.mp hg)
    (ht h ▸ Set.mem_preimage.mp hh) hg'
  have hhP : b.act (b.act t a) (a⁻¹*h) ∈ P :=
    hVU (show (b.act t a, a⁻¹*h) ∈ V ×ˢ U from ⟨ha, hau⟩)
  rw [← b.mul, mul_inv_cancel_left] at hhP
  exact hd.notMem_of_mem_left hhP hh'

theorem greatest_of_readout [CompactSpace X] [T2Space X] (a : Action Tree X) (s : X)
    (hs : DenseRange (a.act s)) (r : X → Orders → Orders) (hr : Continuous r)
    (ht : ∀ g, r (a.act s g) = translate g) : Action.Greatest.{v} a s := by
  refine ⟨hs, ?_⟩
  intro Z _ _ _ b t hd
  obtain ⟨F, hF, he⟩ := extend_graph hs (graph_unique (a.act s) r hr ht b t)
  obtain ⟨hf, hst⟩ := a.hom_of_dense b hs hF he
  refine ⟨F, hf, onto_of_dense hF ?_, hst⟩
  apply DenseRange.of_comp (g := a.act s)
  rwa [show F ∘ a.act s = b.act t from funext he]

end TruthMines.Results.Pestov
