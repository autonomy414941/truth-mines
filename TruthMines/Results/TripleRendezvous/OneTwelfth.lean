module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import TruthMines.Core.Automata.Compression
public import TruthMines.Results.TripleRendezvous.Balance

/-!
# An asymptotic upper bound of n²/12 for triple rendezvous

In every synchronizing deterministic automaton on `n` states, some three distinct
states can be sent to a single state in at most `(1/12 + o(1)) n²` steps. The
error is uniform in the automaton and the alphabet. See `triple_rendezvous`.

We pass to the sink strongly connected component. If its size is one or two,
it suffices to bring three states into it, which costs only linear time.
-/

@[expose] public section

open TruthMines.Core.Automata
open Finset

namespace TruthMines.Results.TripleRendezvous

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α} {T : ℕ}

lemma NoTriple.sink (h : NoTriple A T) : NoTriple A.sinkAutomaton T := by
  intro w hw y
  refine le_trans ?_ (h w hw y.val)
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [← A.sinkAutomaton_eval_val, (mem_filter.mp hx).2]

lemma NoTriple.small_sink (h : NoTriple A T) (hsync : A.IsSynchronizing)
    (hn : 3 ≤ Fintype.card Q) (hsmall : Fintype.card A.SinkState ≤ 2) :
    T < 4 * Fintype.card Q := by
  obtain ⟨x, hx⟩ := A.sinkFinset_nonempty_of_isSynchronizing hsync
  have : Nonempty A.SinkState := ⟨⟨x,hx⟩⟩
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq (show 3 ≤ #(univ : Finset Q) by simpa)
  obtain ⟨u, hu, habs⟩ := A.exists_word_absorb_into_sinkFinset hsync S
  have hu' : u.length ≤ 3 * Fintype.card Q := hu.trans (Nat.mul_le_mul
    ((card_le_card sdiff_subset).trans hS.le) (Nat.sub_le _ _))
  have hs := A.sinkAutomaton_isSynchronizing hsync
  obtain ⟨v, hv, y, he⟩ := A.sinkAutomaton.exists_resetWord_of_isSynchronizing hs
  have hb := A.sinkAutomaton.six_mul_resetThreshold_le_cube_sub hs
  have hv' : v.length ≤ 1 := by
    have := Nat.pow_le_pow_left hsmall 3
    omega
  have hsub : S ⊆ univ.filter (fun q => A.eval q (u ++ v) = y.val) := by
    intro q hq
    have hq' := habs (A.mem_image.mpr ⟨q, hq, rfl⟩)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa [A.eval_append] using congrArg Subtype.val (he ⟨A.eval q u, hq'⟩)
  by_contra! hle
  have := (card_le_card hsub).trans (h (u ++ v) (by rw [List.length_append]; omega) _)
  omega

end TruthMines.Results.TripleRendezvous
