module

public import TruthMines.Results.HerzogComparison.Ideal
public import TruthMines.Results.HerzogComparison.Blowup

/-!
# A partition of the quotient

Start from an interval partition on the two simplices. Expand its
blocks and remove every word filter, losing at most one unit. Restore
each second simplex as a single interval within its word filter.
-/

@[expose] public section

namespace TruthMines.Results.HerzogComparison

open TruthMines.Core.Combinatorics.BlockExpansion

open Finset StanleyIdeal
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (X Y : Finset V)
  [Fintype (Missing (two X Y))]

private def outside : Set (Finset (Ground (two X Y))) :=
  {u ∈ ambient (two X Y) | ∀ w, ¬ piece w ⊆ u}

private def restored (w : Word (two X Y)) :=
  box (piece w) (liftSet (label w) Y)

variable {X Y}

private theorem restored_iff {w : Word (two X Y)} {u : Finset (Ground (two X Y))} :
    u ∈ restored X Y w ↔ piece w ⊆ u ∧ full Prod.fst u ⊆ Y := by
  constructor
  · intro h
    exact ⟨h.1, lift_subset.mp ((lift_full (show cut (label w) ⊆ u from h.1)).subset.trans h.2)⟩
  rintro ⟨hs,hu⟩
  exact ⟨hs, (lift_full (show cut (label w) ⊆ u from hs)).symm.subset.trans
    (lift_subset.mpr hu)⟩

private theorem restored_ambient {w : Word (two X Y)} {u : Finset (Ground (two X Y))}
    (h : u ∈ restored X Y w) : u ∈ ambient (two X Y) :=
  .inr (restored_iff.mp h).2

private theorem split_complement :
    (upper X Y)ᶜ = outside X Y ∪ {u | ∃ w, u ∈ restored X Y w} := by
  ext u
  constructor
  · intro h
    have hu : u ∈ ambient (two X Y) := by
      by_contra hn
      exact h ⟨.inl hn, fun hy => hn (.inr hy)⟩
    by_cases hw : ∃ w, piece w ⊆ u
    · obtain ⟨w, hw⟩ := hw
      exact .inr ⟨w, restored_iff.mpr ⟨hw, by_contra fun hn =>
        h ⟨.inr ⟨_, piece_generator w, hw⟩, hn⟩⟩⟩
    exact .inl ⟨hu, fun w he => hw ⟨w,he⟩⟩
  rintro (h | ⟨w,h⟩)
  · intro he
    obtain ⟨g, hg, hu⟩ := Or.resolve_left he.1 (not_not.mpr h.1)
    obtain ⟨v, _, rfl⟩ := mem_image.mp hg
    exact h.2 v hu
  exact fun he => he.2 (restored_iff.mp h).2

theorem quotient_tiled (hd : Disjoint X Y) (hy : Y.card = 3 ^ X.card)
    (hle : X.card ≤ Y.card) {r : ℕ} (hr : r + 1 ≤ offset X Y + X.card) :
    Tiled r (upper X Y)ᶜ := by
  have ht : Tiled (offset X Y + X.card) (ambient (two X Y)) :=
    (two_tiled hd hy).expand (p := Prod.fst) (fun v => ⟨(v,none),rfl⟩)
  rw [split_complement]
  refine .join ((ht.lower hr).remove_separated piece
    (fun _ hu _ _ hi hj => one_word (two_complex X Y) hu hi hj)) ?_ ?_
  · apply Tiled.all_boxes (restored X Y)
    · intro w
      refine .tile _ _ (cut_subset (label w) Y) ?_
      rw [card_lift]
      exact (Nat.le_of_succ_le hr).trans (Nat.add_le_add_left hle _)
    intro i j _ h g
    exact one_word (two_complex X Y) (restored_ambient h) h.1 g.1
  rintro u h ⟨w, hw⟩
  exact h.2 w hw.1

end TruthMines.Results.HerzogComparison
