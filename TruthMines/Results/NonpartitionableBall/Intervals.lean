module

public import TruthMines.Results.NonpartitionableBall.Signed
public import TruthMines.Results.AmpleObstruction.Recovery

/-!
# Reading labels from interval bottoms

For each observed domain every trace belongs to one interval. Its
facet gives a row agreeing on that domain, and all colors of the lower
endpoint must be observed.
-/

@[expose] public section

namespace TruthMines.Results.NonpartitionableBall

open Finset

variable {X : Type} [DecidableEq X] [Fintype X] {C : Finset (Finset X)}

/-- On each projection, exactly one eligible row per trace. -/
def Exact (C : Finset (Finset X)) (r : Finset X → Finset X) : Prop :=
  ∀ s y, y ∈ C → ∃! x, x ∈ C ∧ r x ⊆ s ∧ s ∩ x = s ∩ y

theorem Partitionable.exact (h : Partitionable (generated univ C)) :
    ∃ r, Exact C r := by
  obtain ⟨b, hb, hp⟩ := h
  let r (x : Finset X) := (b (signed univ x)).image Prod.fst
  refine ⟨r, ?_⟩
  intro s y hy
  have hf : signed s y ∈ generated univ C := ⟨y, hy, signed_mono (subset_univ _)⟩
  have eq (x : Finset X) (hx : x ∈ C) :
      (b (signed univ x) ⊆ signed s y ∧ signed s y ⊆ signed univ x) ↔
      (r x ⊆ s ∧ s ∩ x = s ∩ y) := by
    have hu := hb _ (facet_iff.mpr ⟨x, hx, rfl⟩)
    rw [signed_sub_iff, eq_comm (a := s ∩ x), AmpleObstruction.inter_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      rw [signed_agree h₂] at h₁
      exact ⟨(sub_signed_iff hu).mp h₁, h₂⟩
    rintro ⟨h₁, h₂⟩
    rw [signed_agree h₂]
    exact ⟨(sub_signed_iff hu).mpr h₁, h₂⟩
  obtain ⟨f, ⟨hff, h₁⟩, h₂⟩ := hp _ hf
  obtain ⟨x, hx, rfl⟩ := facet_iff.mp hff
  refine ⟨x, ⟨hx, (eq x hx).mp h₁⟩, ?_⟩
  rintro z ⟨hz, h₃⟩
  exact signed_univ_inj.mp (h₂ _ ⟨facet_iff.mpr ⟨z, hz, rfl⟩, (eq z hz).mpr h₃⟩)

variable {r : Finset X → Finset X}

omit [Fintype X] in
theorem Exact.separates (h : Exact C r) {x y : Finset X}
    (hx : x ∈ C) (hy : y ∈ C) (hn : x ≠ y) :
    ∃ i ∈ r x ∪ r y, ¬(i ∈ x ↔ i ∈ y) := by
  by_contra hb
  have he : (r x ∪ r y) ∩ x = (r x ∪ r y) ∩ y :=
    AmpleObstruction.inter_iff.mpr (fun i hi => by_contra fun hne => hb ⟨i, hi, hne⟩)
  exact hn ((h _ y hy).unique ⟨hx, subset_union_left, he⟩ ⟨hy, subset_union_right, rfl⟩)

omit [Fintype X] in
theorem Exact.count (h : Exact C r) {s : Finset X} (hs : C.Shatters s) :
    (C.filter fun x => r x ∈ s.powerset).card = s.powerset.card := by
  apply card_bij fun x _ => s ∩ x
  · exact fun _ _ => mem_powerset.mpr inter_subset_left
  · intro x hx y hy he
    obtain ⟨hx, hsx⟩ := mem_filter.mp hx
    obtain ⟨hy, hsy⟩ := mem_filter.mp hy
    exact (h s y hy).unique ⟨hx, mem_powerset.mp hsx, he⟩ ⟨hy, mem_powerset.mp hsy, rfl⟩
  intro t ht
  obtain ⟨y, hy, he⟩ := hs (mem_powerset.mp ht)
  obtain ⟨x, ⟨hx, hsx, he'⟩, _⟩ := h s y hy
  exact ⟨x, mem_filter.mpr ⟨hx, mem_powerset.mpr hsx⟩, he'.trans he⟩

end TruthMines.Results.NonpartitionableBall
