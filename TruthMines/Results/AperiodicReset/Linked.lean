module

public import TruthMines.Results.AperiodicReset.Sources

/-!
# Resetting one linked set

Choose whichever orientation has fewer sources. For a nonsingleton
linked set, the sources of the two orientations are disjoint.
-/

@[expose] public section


open Finset TruthMines.Core.Automata

namespace TruthMines.Results.AperiodicReset.Orientation

variable {Q α : Type*} [DecidableEq Q] {A : Automaton Q α} {G : Orientation A}
    {S : Finset Q}

variable [Fintype Q]

private lemma compress_small (hc : A.IsStronglyConnected) (h : G.Linked S)
    (hs : 2*#(G.sources S) ≤ #S) :
    ∃ w : List α, #(A.image S w) ≤ 1 ∧ 2*w.length ≤ #S*Fintype.card Q ∧
      8*w.length ≤ 3*(Fintype.card Q)^2 := by
  obtain ⟨w,hw,hl⟩ := compress hc h
  have hn := card_le_univ S
  refine ⟨w,hw,?_,?_⟩
  · nlinarith [Nat.mul_le_mul_right (Fintype.card Q) hs]
  have he : (Fintype.card Q-2*#(G.sources S)) + 2*#(G.sources S) = Fintype.card Q := by omega
  have hv := Nat.mul_le_mul_left (Fintype.card Q-2*#(G.sources S))
    (show 2*#(G.sources S) ≤ 3*Fintype.card Q by omega)
  nlinarith

lemma linked_bound (hc : A.IsStronglyConnected) (h : G.Linked S) :
    ∃ w : List α, #(A.image S w) ≤ 1 ∧ 2*w.length ≤ #S*Fintype.card Q ∧
      8*w.length ≤ 3*(Fintype.card Q)^2 := by
  rcases le_or_gt #S 1 with hs|hs
  · exact ⟨[],by simpa using hs,by simp,by simp⟩
  obtain ⟨x,_⟩ := card_pos.mp (by omega : 0 < #S)
  have : Nonempty Q := ⟨x⟩
  obtain ⟨m,_,hm⟩ := exists_max_image univ G.height univ_nonempty
  let F := G.flip (G.height m) (fun y => hm y (mem_univ _))
  have hf : F.Linked S := by
    intro w hw y hy
    obtain ⟨z,hz,he⟩ := h w hw y hy
    exact ⟨z,hz,he.symm⟩
  have hd : Disjoint (G.sources S) (F.sources S) := by
    apply disjoint_left.mpr
    intro y hy hy'
    have hh := h []
    rw [Automaton.image_nil] at hh
    obtain ⟨z,hz,he|he⟩ := hh hs y (source_iff.mp hy).1
    · exact (source_iff.mp hy').2 _ hz he
    exact (source_iff.mp hy).2 _ hz he
  have hu : G.sources S ∪ F.sources S ⊆ S := union_subset
    (fun _ hx => (source_iff.mp hx).1) (fun _ hx => (source_iff.mp hx).1)
  have hi := card_le_card hu
  rw [card_union_of_disjoint hd] at hi
  by_cases hn : 2*#(G.sources S) ≤ #S
  · exact compress_small hc h hn
  exact compress_small hc hf (by omega)

end TruthMines.Results.AperiodicReset.Orientation
