module

public import TruthMines.Results.NonpartitionableBall.Signed

/-!
# Ridge degrees in a signed complex

A ridge omits exactly one color. Its only possible incident facets are
the two completions at that color. A nonempty proper subfamily of the
cube has a pair of adjacent rows on opposite sides of its boundary.
-/

@[expose] public section

namespace TruthMines.Results.NonpartitionableBall

open Finset

variable {X : Type} [DecidableEq X] [Fintype X] {C : Finset (Finset X)}

private theorem from_ridge {d : ℕ} (hn : Fintype.card X = d + 1)
    {r : Finset (X × Bool)} (hr : r ∈ generated univ C) (hc : r.card = d) :
    ∃ (x : Finset X) (i : X), r = signed (univ.erase i) x := by
  obtain ⟨x, _, hs⟩ := hr
  have he : (signed univ x).card = d + 1 := by simp [hn]
  have hlt : r ⊂ signed univ x :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hs, fun e => by rw [e, he] at hc; omega⟩
  obtain ⟨⟨i, b⟩, hi, hni⟩ := exists_of_ssubset hlt
  refine ⟨x, i, eq_of_subset_of_card_le ?_ (by simp [hc, hn])⟩
  rintro ⟨j, c⟩ hj
  obtain ⟨hj', he'⟩ := mem_signed.mp (hs hj)
  refine mem_signed.mpr ⟨mem_erase.mpr ⟨?_, hj'⟩, he'⟩
  rintro rfl
  exact hni (((mem_signed.mp hi).2.symm.trans he').symm ▸ hj)

private theorem completions {x y : Finset X} {i : X}
    (h : signed (univ.erase i) x ⊆ signed univ y) :
    y = insert i x ∨ y = x.erase i := by
  have he (j) (hj : j ≠ i) : j ∈ x ↔ j ∈ y :=
    signed_sub_iff.mp h _ (mem_erase.mpr ⟨hj, mem_univ j⟩)
  by_cases hi : i ∈ y
  · left
    ext j
    by_cases hj : j = i
    · simp [hj, hi]
    simp [hj, he j hj]
  right
  ext j
  by_cases hj : j = i
  · simp [hj, hi]
  simp [hj, he j hj]

private theorem boundary_pair (hne : C.Nonempty) (hp : C ≠ univ) :
    ∃ x ∈ C, ∃ i, insert i x ∉ C ∨ x.erase i ∉ C := by
  by_contra! h
  have hz : (∅ : Finset X) ∈ C := by
    obtain ⟨x, hx⟩ := hne
    induction x using Finset.induction_on with
    | empty => exact hx
    | @insert i t hi ih =>
      apply ih
      simpa only [erase_insert hi] using (h _ hx i).2
  apply hp
  apply eq_univ_of_forall
  intro x
  induction x using Finset.induction_on with
  | empty => exact hz
  | @insert i t _ ih => exact (h t ih i).1

theorem boundary_generated (hne : C.Nonempty) (hp : C ≠ univ)
    {d : ℕ} (hn : Fintype.card X = d + 1) :
    BoundaryIncidence d (generated univ C) := by
  constructor
  · intro r hr hr' f g h hf hg hh hrf hrg hrh
    obtain ⟨x, i, rfl⟩ := from_ridge hn hr hr'
    obtain ⟨y, _, rfl⟩ := facet_iff.mp hf
    obtain ⟨z, _, rfl⟩ := facet_iff.mp hg
    obtain ⟨w, _, rfl⟩ := facet_iff.mp hh
    rcases completions hrf with rfl | rfl <;>
      rcases completions hrg with rfl | rfl <;>
      rcases completions hrh with rfl | rfl <;> simp
  obtain ⟨x, hx, i, hi⟩ := boundary_pair hne hp
  let r := signed (univ.erase i) x
  have hr : r ⊆ signed univ x := signed_mono (erase_subset _ _)
  refine ⟨r, ⟨x, hx, hr⟩, by simp [r, hn], signed univ x,
    ⟨facet_iff.mpr ⟨x, hx, rfl⟩, hr⟩, ?_⟩
  rintro f ⟨hf, hrf⟩
  obtain ⟨y, hy, rfl⟩ := facet_iff.mp hf
  have hy' := completions hrf
  have hx' := completions hr
  rw [signed_univ_inj]
  grind

end TruthMines.Results.NonpartitionableBall
