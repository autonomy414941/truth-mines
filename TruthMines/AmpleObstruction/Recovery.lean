module

public import TruthMines.AmpleObstruction.Binary
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Recovery on projections from a representation map

We use the union non-clash definition (R1) in Chalopin, Chepoi, Moran
and Warmuth. The deductions here and in the next file prove the needed
parts of their Theorem 6.1 starting with that definition.
-/

@[expose] public section

namespace TruthMines.AmpleObstruction

open Finset

variable {X : Type} [DecidableEq X]

/-- A bijection to the shattered sets separating each pair of rows
on the union of their codes. -/
def Represents (C : Finset (Finset X)) (r : Finset X → Finset X) : Prop :=
  Set.BijOn r C C.shatterer ∧
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ i ∈ r x ∪ r y, ¬(i ∈ x ↔ i ∈ y)

variable {C : Finset (Finset X)} {r : Finset X → Finset X}

theorem Represents.unique (h : Represents C r) {x y : Finset X}
    (hx : x ∈ C) (hy : y ∈ C) {s : Finset X} (hs : r x ⊆ s) (ht : r y ⊆ s)
    (he : ∀ i ∈ s, i ∈ x ↔ i ∈ y) : x = y := by
  by_contra hn
  obtain ⟨i, hi, hne⟩ := h.2 x hx y hy hn
  exact hne (he i ((mem_union.mp hi).elim (@hs i) (@ht i)))

theorem inter_iff {s x y : Finset X} :
    s ∩ x = s ∩ y ↔ ∀ i ∈ s, i ∈ x ↔ i ∈ y := by
  constructor
  · intro h i hi
    have := Finset.ext_iff.mp h i
    simpa [hi] using this
  · intro h
    ext i
    by_cases hi : i ∈ s
    · simp [hi, h i hi]
    · simp [hi]

/-- Each observed pattern has a representative whose code lies in
the observed domain. -/
theorem Represents.recover (h : Represents C r) {y : Finset X} (hy : y ∈ C)
    (s : Finset X) : ∃ x ∈ C, r x ⊆ s ∧ ∀ i ∈ s, i ∈ x ↔ i ∈ y := by
  let P := C.image (s ∩ ·)
  let W := C.filter fun x => r x ⊆ s
  have hc : P.shatterer ⊆ W.image r := by
    intro t ht
    have hsh := mem_shatterer.mp ht
    obtain ⟨a, ha, hta⟩ := hsh.exists_superset
    obtain ⟨_, _, rfl⟩ := mem_image.mp ha
    have hts : t ⊆ s := hta.trans inter_subset_left
    have hh : t ∈ C.shatterer := by
      apply mem_shatterer.mpr
      intro v hv
      obtain ⟨b, hb, he⟩ := hsh hv
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hb
      exact ⟨z, hz, by rwa [← inter_assoc, inter_eq_left.mpr hts] at he⟩
    obtain ⟨x, hx, rfl⟩ := h.1.surjOn hh
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hts⟩, rfl⟩
  have hcard : P.card ≤ W.card :=
    (card_le_card_shatterer P).trans ((card_le_card hc).trans card_image_le)
  have hmap : Set.MapsTo (s ∩ ·) W P := fun x hx =>
    mem_image.mpr ⟨x, (mem_filter.mp hx).1, rfl⟩
  have hinj : Set.InjOn (s ∩ ·) W := by
    intro x hx z hz he
    obtain ⟨hx', hxs⟩ := mem_filter.mp hx
    obtain ⟨hz', hzs⟩ := mem_filter.mp hz
    exact h.unique hx' hz' hxs hzs (inter_iff.mp he)
  obtain ⟨x, hx, he⟩ := surjOn_of_injOn_of_card_le _ hmap hinj hcard
    (show s ∩ y ∈ P from mem_image.mpr ⟨y, hy, rfl⟩)
  exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2, inter_iff.mp he⟩

end TruthMines.AmpleObstruction
