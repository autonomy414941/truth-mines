module

public import TruthMines.Results.FourRendezvous.Rectangles
public import TruthMines.Core.Automata.ReachablePairs.Basic
public import TruthMines.Core.Automata.SubsetReset.NoTriple

/-!
# Rectangles from the sizes of fibers

When no four states have met, let `Xᵢ` consist of the outputs of a
word with at least `i` inputs. Then `|X₁| + |X₂| + |X₃| = n`.
The two rectangles `X₁ × X₃` and `X₂ × X₂` have no fast off-diagonal
pairs for the remaining time. Once a triple is present both rectangles
are nonempty, and at least one has sum of side lengths at least `2n/3`.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open scoped Classical

open TruthMines.Core.Automata.SubsetReset

namespace TruthMines.Results.FourRendezvous

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
  {w v : List α} {T t i j : ℕ} {R : Finset Q}

/-- No four distinct inputs have the same output through time `T`. -/
def NoFour (A : Automaton Q α) (T : ℕ) :=
  FiberBound A T 3

private def layer (A : Automaton Q α) (w : List α) (i : ℕ) :=
  univ.filter (fun y => i ≤ #{x | A.eval x w = y})

private lemma layer_mem {x : Q} : x ∈ layer A w i ↔ i ≤ #{z | A.eval z w = x} := by
  simp [layer]

private lemma layer_subset (hi : 0 < i) : layer A w i ⊆ A.image univ w := by
  intro x hx
  obtain ⟨z,hz⟩ := card_pos.mp (hi.trans_le (layer_mem.mp hx))
  exact A.mem_image.mpr ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩

private lemma NoFour.layers (h : NoFour A T) (hw : w.length ≤ T) :
    #(layer A w 1) + #(layer A w 2) + #(layer A w 3) = Fintype.card Q := by
  have hsum : ∑ y, #{x | A.eval x w = y} = Fintype.card Q := by
    simpa using sum_card_fiberwise_eq_card_filter univ univ (fun q => A.eval q w)
  rw [← hsum]
  unfold layer
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have := h w hw x
  split_ifs <;> omega

lemma NoFour.rank (h : NoFour A T) (hw : w.length ≤ T) :
    Fintype.card Q ≤ 3* #(A.image univ w) := by
  have := h.layers hw
  have hsub (i : ℕ) (hi : 0 < i) : #(layer A w i) ≤ #(A.image univ w) :=
    card_le_card (layer_subset hi)
  have := hsub 1 (by decide)
  have := hsub 2 (by decide)
  have := hsub 3 (by decide)
  omega

private lemma NoFour.rectangle (h : NoFour A T) (hR : A.image univ w ⊆ R)
    (ht : w.length+t ≤ T) {x : Q} (hx : 3 ≤ #{q | A.eval q w = x})
    (hi : 0 < i) (hj : 0 < j) (hij : i+j = 4) :
    Rectangle A R t (layer A w i) (layer A w j) := by
  refine ⟨(layer_subset hi).trans hR, (layer_subset hj).trans hR,
    ⟨x,layer_mem.mpr (by omega)⟩, ⟨x,layer_mem.mpr (by omega)⟩, ?_⟩
  rintro a ha b hb ⟨hne,u,hu,he⟩
  have := (ReachablePairs.merged_fiber_count (w := w) hne he).trans
    (h (w ++ u) (by rw [List.length_append]; omega) _)
  have := layer_mem.mp ha
  have := layer_mem.mp hb
  omega

/-- After a first triple, append the word realizing the chosen rank. -/
lemma NoFour.after_triple (h : NoFour A T) (ht : w.length+v.length+t ≤ T)
    {x : Q} (hx : 3 ≤ #{q | A.eval q w = x}) :
    ∃ X Y, Rectangle A (A.image univ v) t X Y ∧ 2*Fintype.card Q ≤ 3*(X.card+Y.card) := by
  have hy : 3 ≤ #{q | A.eval q (w ++ v) = A.eval x v} := by
    refine hx.trans (card_le_card ?_)
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _, by rw [A.eval_append,(mem_filter.mp hp).2]⟩
  rw [← List.length_append] at ht
  have hh := h.layers (show (w ++ v).length ≤ T by omega)
  have hsub := A.image_univ_append_subset w v
  by_cases hs : 2*Fintype.card Q ≤ 3*(#(layer A (w ++ v) 1) + #(layer A (w ++ v) 3))
  · exact ⟨_,_,h.rectangle hsub ht hy (by decide : 0 < 1) (by decide : 0 < 3) rfl,hs⟩
  · exact ⟨_,_,h.rectangle hsub ht hy (by decide : 0 < 2) (by decide : 0 < 2) rfl,by omega⟩

end TruthMines.Results.FourRendezvous
