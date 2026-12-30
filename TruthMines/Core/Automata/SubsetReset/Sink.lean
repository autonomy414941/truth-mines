module

public import TruthMines.Core.Automata.SubsetReset.NoTriple

/-!
# Transfer a sink reset bound to a finite fiber-cap bound

The identical absorption argument in the triple and four-state
rendezvous proofs works for any cap. Bring a subset of B+1 states
into the sink, and reset it there with the supplied sink reset
length bound. The specialized numerical estimates remain with
their original applications.
-/

@[expose] public section

open TruthMines.Core.Automata Finset

namespace TruthMines.Core.Automata.SubsetReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
    {A : Automaton Q α} {T B r : ℕ}

/-- Bring any k states into the sink and reset them there. -/
lemma exists_sink_fiber (A : Automaton Q α) (hsync : A.IsSynchronizing)
    {k : ℕ} (hk : k ≤ Fintype.card Q) :
    ∃ (w : List α) (y : Q),
      w.length ≤ k * Fintype.card Q + A.sinkAutomaton.resetThreshold ∧
      k ≤ #{q | A.eval q w = y} := by
  obtain ⟨x, hx⟩ := A.sinkFinset_nonempty_of_isSynchronizing hsync
  have : Nonempty A.SinkState := ⟨⟨x,hx⟩⟩
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq (show k ≤ #(univ : Finset Q) by simpa)
  obtain ⟨u, hu, habs⟩ := A.exists_word_absorb_into_sinkFinset hsync S
  have hu' : u.length ≤ k*Fintype.card Q := hu.trans (Nat.mul_le_mul
    ((card_le_card sdiff_subset).trans hS.le) (Nat.sub_le _ _))
  have hs := A.sinkAutomaton_isSynchronizing hsync
  obtain ⟨v, hv, y, he⟩ := A.sinkAutomaton.exists_resetWord_of_isSynchronizing hs
  refine ⟨u ++ v, y.val, ?_, ?_⟩
  · rw [List.length_append, hv]
    exact Nat.add_le_add_right hu' _
  · rw [← hS]
    apply card_le_card
    intro q hq
    have hq' := habs (A.mem_image.mpr ⟨q, hq, rfl⟩)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa [A.eval_append] using congrArg Subtype.val (he ⟨A.eval q u, hq'⟩)

/-- A fiber cap is impossible past the subset absorption cost and a
reset bound in the sink. -/
lemma FiberBound.sink_time_bound (h : FiberBound A T B) (hsync : A.IsSynchronizing)
    (hn : B + 1 ≤ Fintype.card Q) (hr : A.sinkAutomaton.resetThreshold ≤ r) :
    T < (B+1)*Fintype.card Q + r := by
  obtain ⟨w, y, hw, hc⟩ := exists_sink_fiber A hsync hn
  by_contra! hle
  have hlen : w.length ≤ T := (hw.trans (Nat.add_le_add_left hr _)).trans hle
  have hh := h w hlen y
  omega

end TruthMines.Core.Automata.SubsetReset
