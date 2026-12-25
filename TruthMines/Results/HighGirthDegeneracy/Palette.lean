module

public import TruthMines.Results.HighGirthDegeneracy.OneRound

/-!
# Coloring conventions for ordered subgraphs
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Core.Combinatorics.OrderData

open TruthMines.Results.HighGirthDegeneracy

variable {V : Type*} {A : OrderData V} {s k q r d t : ℕ} {W X Y : Finset V}

/-- A proper coloring on W using indices strictly below q. -/
def Paint (A : OrderData V) (W : Finset V) (q : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ x ∈ W, c x < q) ∧ ∀ x ∈ W, ∀ y ∈ W, y ∈ A.pred x → c y ≠ c x

/-- At each vertex of W, count only the predecessors also in W. -/
def Limit (A : OrderData V) (W : Finset V) (d : ℕ) : Prop :=
  ∀ x ∈ W, #(A.pred x ∩ W) ≤ d

theorem paint_empty (A : OrderData V) (q : ℕ) : A.Paint ∅ q :=
  ⟨fun _ => 0, by simp⟩

theorem Quiet.paint (h : A.Quiet X) : A.Paint X 1 :=
  ⟨fun _ => 0, by simp, fun _ hx _ hy he => False.elim (h hx hy he)⟩

theorem Paint.mono (h : A.Paint X q) (sub : Y ⊆ X) (le : q ≤ r) : A.Paint Y r := by
  obtain ⟨c, bound, good⟩ := h
  exact ⟨c, fun x hx => (bound x (sub hx)).trans_le le,
    fun x hx y hy => good x (sub hx) y (sub hy)⟩

theorem Paint.union (hx : A.Paint X q) (hy : A.Paint Y r) : A.Paint (X ∪ Y) (q+r) := by
  obtain ⟨f, bf, gf⟩ := hx
  obtain ⟨g, bg, gg⟩ := hy
  refine ⟨fun x => if x ∈ X then f x else q + g x, ?_, ?_⟩
  · intro x hx'
    dsimp only
    split
    · exact lt_of_lt_of_le (bf x ‹_›) (Nat.le_add_right q r)
    · exact Nat.add_lt_add_left (bg x ((mem_union.mp hx').resolve_left ‹_›)) q
  · intro x hx' y hy' he
    dsimp only
    by_cases ey : y ∈ X
    · rw [ite_eq_left ey]
      split
      · exact gf x ‹_› y ey he
      · exact ne_of_lt ((bf y ey).trans_le (Nat.le_add_right _ _))
    · rw [ite_eq_right ey]
      split
      · exact ne_of_gt ((bf x ‹_›).trans_le (Nat.le_add_right _ _))
      · exact fun e => gg x ((mem_union.mp hx').resolve_left ‹_›)
          y ((mem_union.mp hy').resolve_left ey) he (Nat.add_left_cancel e)

theorem greedy (deg : ∀ x ∈ W, #(A.pred x ∩ W) < s) : A.Paint W s := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases e : W.Nonempty
    · obtain ⟨x, hx, last⟩ := W.exists_max_image A.time e
      have sub := erase_subset x W
      obtain ⟨c, bound, good⟩ := ih (W.erase x) (erase_ssubset hx) (fun y hy =>
        lt_of_le_of_lt (card_le_card (inter_subset_inter (Subset.refl _) sub)) (deg y (sub hy)))
      have missing : ∃ i ∈ range s, i ∉ (A.pred x ∩ W).image c := by
        by_contra! h
        have le := card_le_card (show range s ⊆ (A.pred x ∩ W).image c from fun i hi => h i hi)
        rw [card_range] at le
        exact (deg x hx).not_ge (le.trans card_image_le)
      obtain ⟨i, hi, free⟩ := missing
      refine ⟨fun z => if z = x then i else c z, ?_, ?_⟩
      · intro z hz
        dsimp only
        split
        · exact mem_range.mp hi
        · exact bound z (mem_erase.mpr ⟨‹_›, hz⟩)
      · intro z hz y hy ezy
        dsimp only
        have hne : y ≠ x := fun he => (last z hz).not_gt (he ▸ A.earlier ezy)
        rw [ite_eq_right hne]
        split
        · subst z
          exact fun eq => free (mem_image.mpr ⟨y, mem_inter.mpr ⟨ezy, hy⟩, eq⟩)
        · exact good z (mem_erase.mpr ⟨‹_›, hz⟩) y (mem_erase.mpr ⟨hne, hy⟩) ezy
    · rw [not_nonempty_iff_eq_empty.mp e]
      exact paint_empty A s

end TruthMines.Core.Combinatorics.OrderData

namespace TruthMines.Results.HighGirthDegeneracy

namespace OrderData
export TruthMines.Core.Combinatorics.OrderData (Paint Limit paint_empty greedy)
namespace Quiet
export TruthMines.Core.Combinatorics.OrderData.Quiet (paint)
end Quiet
namespace Paint
export TruthMines.Core.Combinatorics.OrderData.Paint (mono union)
end Paint
end OrderData

end TruthMines.Results.HighGirthDegeneracy
