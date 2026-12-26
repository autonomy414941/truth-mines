module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod

/-! The two tools used to select clone locations. A checksum recovers one
erased symbol. A use of Hall's theorem assigns candidates to distinct
blocks of an inner code. -/

@[expose] public noncomputable section

open scoped Classical
open Finset
namespace TruthMines.Results.CapacityLift

variable {A J B D : Type} [Fintype A] [Nonempty A]

def check (x : A → A) : A := by
  let _ : NeZero (Fintype.card A) := ⟨Fintype.card_pos.ne'⟩
  exact (Fintype.equivFin A).symm (∑ i, Fintype.equivFin A (x i))

theorem recover {x y : A → A} (h : check x = check y)
    (i : A) (agree : ∀ j, j ≠ i → x j = y j) : x i = y i := by
  let _ : NeZero (Fintype.card A) := ⟨Fintype.card_pos.ne'⟩
  have he := (Fintype.equivFin A).symm.injective h
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => Fintype.equivFin A (y j))
    (mem_univ i)] at he
  have rest : (∑ j ∈ univ.erase i, Fintype.equivFin A (x j)) =
      ∑ j ∈ univ.erase i, Fintype.equivFin A (y j) := by
    exact sum_congr rfl fun j hj => congrArg _ (agree j (mem_erase.mp hj).1)
  rw [rest] at he
  exact (Fintype.equivFin A).injective (add_right_cancel he)

/-- Each request offers |D| options. A resource has room for only
|D| occurrences in the lists, including repeated occurrences. -/
theorem allocate [Finite J] [Fintype D] [Nonempty D]
    (options : J → D → B) (slot : J → D → D)
    (h : Function.Injective fun p : J × D => (options p.1 p.2, slot p.1 p.2)) :
    ∃ choice : J → D, Function.Injective fun j => options j (choice j) := by
  let pool (j : J) := univ.image (options j)
  have hall (s : Finset J) : s.card ≤ (s.biUnion pool).card := by
    have le : (s ×ˢ (univ : Finset D)).card ≤ ((s.biUnion pool) ×ˢ (univ : Finset D)).card := by
      refine card_le_card_of_injOn _ ?_ h.injOn
      intro p hp
      exact mem_product.mpr ⟨mem_biUnion.mpr ⟨p.1, (mem_product.mp hp).1,
        mem_image.mpr ⟨p.2, mem_univ _, rfl⟩⟩, mem_univ _⟩
    rw [card_product, card_product, card_univ] at le
    exact Nat.le_of_mul_le_mul_right le Fintype.card_pos
  obtain ⟨f, hf, he⟩ := (all_card_le_biUnion_card_iff_existsInjective' pool).mp hall
  choose g _ hg using fun j => mem_image.mp (he j)
  exact ⟨g, by simpa only [hg] using hf⟩

end TruthMines.Results.CapacityLift
