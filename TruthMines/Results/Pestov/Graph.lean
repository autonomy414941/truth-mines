module

public import TruthMines.Results.Pestov.Dynamics

/-! # Extending an orbit map by closing its graph -/

@[expose] public noncomputable section

open scoped Classical
open Finset Set Filter Topology
namespace TruthMines.Results.Pestov

variable {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def graph (f : G → X) (k : G → Y) : Set (X × Y) :=
  closure (Set.range fun g => (f g, k g))

theorem visit {f : G → X} {k : G → Y} {x : X} {y : Y} (h : (x,y) ∈ graph f k)
    {U : Set X} {V : Set Y} (hu : U ∈ 𝓝 x) (hv : V ∈ 𝓝 y) :
    ∃ g, f g ∈ U ∧ k g ∈ V := by
  obtain ⟨_, hh, g, rfl⟩ :=
    mem_closure_iff_nhds.mp h _ (mem_nhds_prod_iff.mpr ⟨U, hu, V, hv, Set.Subset.rfl⟩)
  exact ⟨g, hh⟩

theorem extend_graph [CompactSpace X] [CompactSpace Y] [T2Space X]
    {f : G → X} {k : G → Y} (hd : DenseRange f)
    (hu : ∀ x y z, (x,y) ∈ graph f k → (x,z) ∈ graph f k → y = z) :
    ∃ F : X → Y, Continuous F ∧ ∀ g, F (f g) = k g := by
  let I := graph f k
  let _ : CompactSpace ↥I := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let p : I → X := fun w => w.val.1
  let r : I → Y := fun w => w.val.2
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  have hr : Continuous r := continuous_snd.comp continuous_subtype_val
  let e : G → I := fun g => ⟨(f g, k g), subset_closure (Set.mem_range_self g)⟩
  have hb : Function.Bijective p := by
    refine ⟨?_, onto_of_dense hp (DenseRange.of_comp (g := e) hd)⟩
    rintro ⟨⟨x,y⟩, h⟩ ⟨⟨x',z⟩, h'⟩ hx
    change x = x' at hx
    subst x'
    exact Subtype.ext (Prod.ext rfl (hu x y z h h'))
  let t : I ≃ X := Equiv.ofBijective p hb
  let d : I ≃ₜ X := (show Continuous t from hp).homeoOfEquivCompactToT2
  refine ⟨r ∘ d.symm, hr.comp d.symm.continuous, ?_⟩
  intro g
  change r (d.symm (d (e g))) = _
  rw [d.symm_apply_apply]

end TruthMines.Results.Pestov
