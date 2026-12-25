module

public import TruthMines.Results.Pestov.Dynamics

/-! # Existence of a universal minimal subflow in a greatest ambit -/

@[expose] public noncomputable section

open scoped Classical
open Finset Set Filter Topology
namespace TruthMines.Results.Pestov

universe v

variable {G X Y : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace Y]

namespace Action

variable (a : Action G X)

def Invariant (S : Set X) : Prop := ∀ x ∈ S, ∀ g, a.act x g ∈ S

def restrict (S : Set X) (h : a.Invariant S) : Action G ↥S where
  act x g := ⟨_, h x.val x.property g⟩
  unit x := Subtype.ext (a.unit x.val)
  mul x g j := Subtype.ext (a.mul x.val g j)
  cont := by
    have hc : Continuous (fun p : S × G => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact (a.cont.comp (hc.prodMk continuous_snd)).subtype_mk _

theorem invariant_orbit (x : X) : a.Invariant (closure (Set.range (a.act x))) := by
  intro y hy g
  have hh : (fun t => a.act t g) '' Set.range (a.act x) ⊆ Set.range (a.act x) := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k*g, a.mul x k g⟩
  exact closure_mono hh (image_closure_subset_closure_image (a.cont_at_group g) ⟨y, hy, rfl⟩)

theorem minimal_subflow [CompactSpace X] (x : X) :
    ∃ S : Set X, IsClosed S ∧ ∃ h : a.Invariant S, (a.restrict S h).IsMinimal := by
  let L := {S : Set X | S.Nonempty ∧ IsClosed S ∧ a.Invariant S}
  have hu : Set.univ ∈ L := ⟨⟨x, trivial⟩, isClosed_univ, fun _ _ _ => trivial⟩
  obtain ⟨S, -, hs⟩ := zorn_superset_nonempty L (by
    intro C hc hc' hne
    let _ := hne.to_subtype
    have hcl : ∀ t ∈ C, IsClosed t := fun _ h => (hc h).2.1
    refine ⟨⋂₀ C, ⟨?_, isClosed_sInter hcl, ?_⟩, fun _ h => sInter_subset_of_mem h⟩
    · have hchain : IsChain (fun s t : Set X => s ⊇ t) C := hc'.symm
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        hchain.directedOn (fun _ h => (hc h).1) (fun t h => (hcl t h).isCompact) hcl
    · intro y hy g
      exact Set.mem_sInter.mpr fun t ht => (hc ht).2.2 y (Set.mem_sInter.mp hy t ht) g)
    Set.univ hu
  obtain ⟨hne, hcl, hi⟩ := hs.prop
  refine ⟨S, hcl, hi, hne.to_subtype, ?_⟩
  intro y z
  have hc : closure (Set.range (a.act y.val)) ⊆ S :=
    closure_minimal (Set.range_subset_iff.mpr (hi _ y.property)) hcl
  have hl : closure (Set.range (a.act y.val)) ∈ L :=
    ⟨(Set.range_nonempty _).closure, isClosed_closure, a.invariant_orbit _⟩
  have hz : z.val ∈ closure (Set.range (a.act y.val)) := hs.2 hl hc z.property
  apply closure_subtype.mpr
  refine closure_mono ?_ hz
  rintro _ ⟨g, rfl⟩
  exact ⟨_, Set.mem_range_self g, rfl⟩

theorem universal_subflow [CompactSpace X] {s : X} (ha : Greatest.{v} a s)
    {S : Set X} (hcl : IsClosed S) {h : a.Invariant S} (hm : (a.restrict S h).IsMinimal) :
    UniversalMinimal.{v} (a.restrict S h) := by
  let c := a.restrict S h
  let _ : CompactSpace ↥S := isCompact_iff_compactSpace.mp hcl.isCompact
  refine ⟨hm, ?_⟩
  intro Y _ _ _ b hb
  obtain ⟨y⟩ := hb.1
  obtain ⟨f, hf, -, -⟩ := ha.2 b y (hb.2 y)
  let r : S → Y := fun x => f x.val
  have hr : Hom c b r := ⟨hf.1.comp continuous_subtype_val, fun x => hf.2 x.val⟩
  refine ⟨r, hr, onto_of_dense hr.1 ?_⟩
  obtain ⟨x⟩ := hm.1
  apply DenseRange.of_comp (g := c.act x)
  rw [show r ∘ c.act x = b.act (r x) from funext (hr.2 x)]
  exact hb.2 (r x)

end Action

end TruthMines.Results.Pestov
