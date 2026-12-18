module

public import Mathlib.Combinatorics.SetFamily.Shatter
public import TruthMines.IntersectionEmbedding.Crowns

/-!
# Intersections, co-singletons and crowns

In an intersection-closed class containing the full row, a set is shattered
as soon as every one-point deletion occurs on it. If the class consists of
intersections of generator rows, the deletions already occur on the generators.
-/

@[expose] public section

namespace TruthMines.IntersectionEmbedding

open Finset Function

variable {R X : Type} [DecidableEq X]

def IntersectionClosed (D : Finset (Finset X)) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, a ∩ b ∈ D

variable {D : Finset (Finset X)}

theorem IntersectionClosed.shatters (hd : IntersectionClosed D)
    {s : Finset X} (hfull : ∃ t ∈ D, s ⊆ t)
    (hdel : ∀ i ∈ s, ∃ t ∈ D, i ∉ t ∧ ∀ j ∈ s, j ≠ i → j ∈ t) :
    D.Shatters s := by
  have realize (u : Finset X) (hu : u ⊆ s) : ∃ t ∈ D, s ∩ t = s \ u := by
    induction u using Finset.induction_on with
    | empty =>
      obtain ⟨t, ht, h⟩ := hfull
      exact ⟨t, ht, by rw [sdiff_empty, inter_eq_left.mpr h]⟩
    | @insert i u _ ih =>
      obtain ⟨hi, hu'⟩ := insert_subset_iff.mp hu
      obtain ⟨t, ht, he⟩ := ih hu'
      obtain ⟨v, hv, hnv, hall⟩ := hdel i hi
      refine ⟨t ∩ v, hd _ ht _ hv, ?_⟩
      rw [← inter_assoc, he]
      ext j
      simp only [mem_inter, mem_sdiff, mem_insert, not_or]
      exact ⟨fun ⟨⟨hs, hn⟩, hj⟩ => ⟨hs, fun e => hnv (e ▸ hj), hn⟩,
        fun ⟨hs, hn, hj⟩ => ⟨⟨hs, hj⟩, hall j hs hn⟩⟩
  intro u hu
  obtain ⟨t, ht, he⟩ := realize (s \ u) sdiff_subset
  refine ⟨t, ht, he.trans ?_⟩
  ext i
  simp only [mem_sdiff]
  exact ⟨fun ⟨h, hn⟩ => by_contra fun h' => hn ⟨h, h'⟩, fun h => ⟨hu h, fun q => q.2 h⟩⟩

variable [Fintype X]

noncomputable def row (Z : R → X → Prop) (r : R) : Finset X := by
  classical
  exact univ.filter (Z r)

omit [DecidableEq X] in
@[simp] theorem mem_row {Z : R → X → Prop} {r : R} {x : X} :
    x ∈ row Z r ↔ Z r x := by
  classical
  simp [row]

/-- The family of all intersections, including the empty intersection. -/
noncomputable def meets (Z : R → X → Prop) : Finset (Finset X) := by
  classical
  exact univ.filter fun s => ∀ x ∉ s, ∃ r, s ⊆ row Z r ∧ x ∉ row Z r

variable {Z : R → X → Prop}

theorem mem_meets {s : Finset X} :
    s ∈ meets Z ↔ ∀ x ∉ s, ∃ r, s ⊆ row Z r ∧ x ∉ row Z r := by
  classical
  simp only [meets, mem_filter, mem_univ, true_and]

theorem row_mem_meets (r : R) : row Z r ∈ meets Z :=
  mem_meets.mpr fun _ h => ⟨r, Subset.rfl, h⟩

theorem univ_mem_meets : (univ : Finset X) ∈ meets Z :=
  mem_meets.mpr fun x h => (h (mem_univ x)).elim

theorem meets_intersectionClosed (Z : R → X → Prop) : IntersectionClosed (meets Z) := by
  intro a ha b hb
  apply mem_meets.mpr
  intro x h
  by_cases hx : x ∈ a
  · obtain ⟨r, hr, he⟩ := mem_meets.mp hb x fun hx' => h (mem_inter.mpr ⟨hx, hx'⟩)
    exact ⟨r, (inter_subset_right (s₁ := a)).trans hr, he⟩
  obtain ⟨r, hr, he⟩ := mem_meets.mp ha x hx
  exact ⟨r, (inter_subset_left (s₂ := b)).trans hr, he⟩

theorem CrownFree.vcDim_le (hz : CrownFree Z) : (meets Z).vcDim ≤ 3 := by
  apply Finset.sup_le
  intro s hs
  by_contra! h
  have hk : Fintype.card (Fin 4) ≤ Fintype.card s := by
    rw [Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le hk
  let x (i : Fin 4) := (e i).val
  have hx : Injective x := Subtype.val_injective.comp e.injective
  have mem (i) : x i ∈ s := (e i).property
  have isolate (i : Fin 4) : ∃ r, ∀ j, Z r (x j) ↔ i ≠ j := by
    obtain ⟨t, ht, he⟩ := mem_shatterer.mp hs (erase_subset (x i) s)
    have hn : x i ∉ t := by
      intro hi
      exact notMem_erase (x i) s (he ▸ mem_inter.mpr ⟨mem i, hi⟩)
    obtain ⟨r, hr, hnr⟩ := mem_meets.mp ht (x i) hn
    refine ⟨r, fun j => ?_⟩
    rw [← mem_row (Z := Z) (r := r) (x := x j)]
    refine ⟨fun hj h' => hnr (h' ▸ hj), fun hj => hr ?_⟩
    have hu : x j ∈ s.erase (x i) := mem_erase.mpr ⟨hx.ne hj.symm, mem j⟩
    rw [← he] at hu
    exact (mem_inter.mp hu).2
  choose r hr using isolate
  exact hz r x hr

end TruthMines.IntersectionEmbedding
