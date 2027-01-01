module

public import TruthMines.Core.Combinatorics.Words.SubwordComplexity
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Finite-alphabet bounds and repeat detection

A finite alphabet bounds any real letter weight, and its factor complexity
gives a repeated block among the first sufficiently many positions.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Combinatorics.Words

variable {d : ℕ → ℤ} {m : ℕ}

/-- A common upper bound for a real-valued function on the letters. -/
theorem letter_bound (hd : (Set.range d).Finite) (g : ℤ → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, g (d i) ≤ B := by
  obtain ⟨B,hB⟩ := (hd.image g).bddAbove
  exact ⟨max 0 B, le_max_left .., fun i =>
    (hB (Set.mem_image_of_mem g (Set.mem_range_self i))).trans (le_max_right ..)⟩

theorem repeated_block (hd : (Set.range d).Finite) {N : ℕ} (hm : words d m ≤ N) :
    ∃ i j, i < j ∧ j ≤ N ∧ block d m i = block d m j := by
  let U := Set.range (block d m)
  let : Fintype U := (finite_blocks hd m).fintype
  let g (i : Fin (N+1)) : U := ⟨_,Set.mem_range_self i.val⟩
  have hc : Fintype.card U ≤ N := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hm
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by rw [Fintype.card_fin]; omega)
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with h | h
  · exact ⟨i,j,h,by omega,congrArg Subtype.val he⟩
  · exact ⟨j,i,h,by omega,congrArg Subtype.val he.symm⟩

end TruthMines.Core.Combinatorics.Words
