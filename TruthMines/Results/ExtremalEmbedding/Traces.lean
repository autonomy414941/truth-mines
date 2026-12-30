module

public import Mathlib.Combinatorics.SetFamily.Shatter
import TruthMines.Core.Combinatorics.ExtremalSetFamily

/-!
# Realizing a table on selected coordinates

Extra coordinates are allowed. A row positive on all selected coordinates
can be made positive everywhere by flipping some of the extra coordinates.
-/

@[expose] public section

namespace TruthMines.Results.ExtremalEmbedding

open Finset TruthMines.Core.Combinatorics.ExtremalSetFamily

variable {R X Y : Type}

/-- Every row of Z occurs on the coordinates picked out by e. -/
def Realizes (D : Finset (Finset Y)) (e : X ↪ Y) (Z : R → X → Prop) : Prop :=
  ∀ r, ∃ t ∈ D, ∀ x, e x ∈ t ↔ Z r x

variable [Fintype Y] [DecidableEq Y] {D : Finset (Finset Y)}

theorem orient {e : X ↪ Y} {Z : R → X → Prop} (h : Realizes D e Z)
    (hd : D.card = D.shatterer.card) {u : Finset Y} (hu : u ∈ D) (hfull : ∀ x, e x ∈ u) :
    ∃ E, Realizes E e Z ∧ univ ∈ E ∧ E.card = E.shatterer.card ∧ E.vcDim ≤ D.vcDim := by
  let E := D.image (symmDiff uᶜ)
  have hsub : E.shatterer ⊆ D.shatterer :=
    fun _ hs => mem_shatterer.mpr (unflip (mem_shatterer.mp hs))
  refine ⟨E, ?_, ?_, le_antisymm (card_le_card_shatterer _) ?_, sup_mono hsub⟩
  · intro r
    obtain ⟨t, ht, he⟩ := h r
    refine ⟨_, mem_image_of_mem _ ht, fun x => ?_⟩
    simp [mem_symmDiff, hfull, he]
  · exact mem_image.mpr ⟨u, hu, by ext i; simp⟩
  · have hc : E.card = D.card := card_image_of_injective _ (symmDiff_right_injective _)
    rw [hc, hd]
    exact card_le_card hsub

end TruthMines.Results.ExtremalEmbedding
