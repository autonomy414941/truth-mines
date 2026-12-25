module

public import TruthMines.Core.Automata.Basic

/-!
# Sending both extremes into the sink

With `r` states outside the sink component, either of two distinct
states can be chosen to enter first. If both are outside, a shortest
route from the pair to the sink therefore needs at most `r - 1` letters.
The other state can then enter in at most `r` further letters.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.WeaklyMonotonic

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α} {l r : Q}

private lemma first (hs : A.IsSynchronizing) (hne : l ≠ r)
    (ht : #A.sinkFinset < Fintype.card Q) :
    ∃ w : List α, w.length + #A.sinkFinset < Fintype.card Q ∧
      (A.eval l w ∈ A.sinkFinset ∨ A.eval r w ∈ A.sinkFinset) := by
  by_cases hl : l ∈ A.sinkFinset
  · exact ⟨[], by simpa using ht, .inl hl⟩
  by_cases hr : r ∈ A.sinkFinset
  · exact ⟨[], by simpa using ht, .inr hr⟩
  let S := univ \ A.sinkFinset
  have hc : #S + #A.sinkFinset = Fintype.card Q := by
    simpa [S] using card_sdiff_add_card_eq_card (subset_univ A.sinkFinset)
  have hsub : ({l, r} : Finset Q) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [S, hl, hr]
  obtain ⟨w, _, hw⟩ := A.exists_word_to_sinkFinset hs l
  obtain ⟨v, hv, x, hx, hx'⟩ := A.exit_path {l, r} S hsub
    ⟨l, by simp, w, by simp [S, hw]⟩
  rw [card_pair hne] at hv
  refine ⟨v, by omega, ?_⟩
  simp only [mem_insert, mem_singleton] at hx
  have he : A.eval x v ∈ A.sinkFinset := by simpa [S] using hx'
  rcases hx with rfl | rfl <;> tauto

lemma absorb (hs : A.IsSynchronizing) (hne : l ≠ r) :
    ∃ w : List α, w.length ≤ 2 * (Fintype.card Q - #A.sinkFinset) - 1 ∧
      A.eval l w ∈ A.sinkFinset ∧ A.eval r w ∈ A.sinkFinset := by
  rcases (card_le_univ A.sinkFinset).eq_or_lt with he | ht
  · exact ⟨[], by simp, by simp [eq_univ_of_card _ he]⟩
  obtain ⟨w, hw, hl | hr⟩ := first hs hne ht
  · obtain ⟨v, hv, he⟩ := A.exists_word_to_sinkFinset hs (A.eval r w)
    refine ⟨w ++ v, by rw [List.length_append]; omega, ?_⟩
    rw [Automaton.eval_append, Automaton.eval_append]
    exact ⟨A.eval_mem_sinkFinset hl v, he⟩
  obtain ⟨v, hv, he⟩ := A.exists_word_to_sinkFinset hs (A.eval l w)
  refine ⟨w ++ v, by rw [List.length_append]; omega, ?_⟩
  rw [Automaton.eval_append, Automaton.eval_append]
  exact ⟨he, A.eval_mem_sinkFinset hr v⟩

end TruthMines.Results.WeaklyMonotonic
