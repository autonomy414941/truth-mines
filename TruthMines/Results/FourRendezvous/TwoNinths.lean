module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import TruthMines.Core.Automata.Compression
public import TruthMines.Results.FourRendezvous.Uniform

/-!
# An asymptotic upper bound of 2n²/9 for four-state rendezvous

If the sink strongly connected component is large, use the result for
strongly connected automata there. If its size is bounded, absorb four
states into it and then reset it at bounded cost.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.FourRendezvous

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α} {T : ℕ}

lemma NoFour.sink (h : NoFour A T) : NoFour A.sinkAutomaton T := by
  intro w hw y
  refine le_trans ?_ (h w hw y.val)
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [← A.sinkAutomaton_eval_val, (mem_filter.mp hx).2]

lemma NoFour.small_sink (h : NoFour A T) (hsync : A.IsSynchronizing)
    (hn : 4 ≤ Fintype.card Q) {N : ℕ} (hm : Fintype.card A.SinkState ≤ N) :
    T < (4+N^2)*Fintype.card Q := by
  obtain ⟨x, hx⟩ := A.sinkFinset_nonempty_of_isSynchronizing hsync
  have : Nonempty A.SinkState := ⟨⟨x,hx⟩⟩
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq (show 4 ≤ #(univ : Finset Q) by simpa)
  obtain ⟨u, hu, habs⟩ := A.exists_word_absorb_into_sinkFinset hsync S
  have hu' : u.length ≤ 4 * Fintype.card Q := hu.trans (Nat.mul_le_mul
    ((card_le_card sdiff_subset).trans hS.le) (Nat.sub_le _ _))
  have hs := A.sinkAutomaton_isSynchronizing hsync
  obtain ⟨v, hv, y, he⟩ := A.sinkAutomaton.exists_resetWord_of_isSynchronizing hs
  have hv' : v.length ≤ N^2*Fintype.card Q := by
    have hh := A.sinkAutomaton.six_mul_resetThreshold_le_cube_sub hs
    have hmn : Fintype.card A.SinkState ≤ Fintype.card Q := Fintype.card_subtype_le _
    have hc := Nat.mul_le_mul (Nat.pow_le_pow_left hm 2) hmn
    rw [← pow_succ, show 2 + 1 = 3 from rfl] at hc
    omega
  have hsub : S ⊆ univ.filter (fun q => A.eval q (u ++ v) = y.val) := by
    intro q hq
    have hq' := habs (A.mem_image.mpr ⟨q,hq,rfl⟩)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa [A.eval_append] using congrArg Subtype.val (he ⟨A.eval q u,hq'⟩)
  by_contra! hle
  rw [add_mul] at hle
  have := (card_le_card hsub).trans (h (u ++ v) (by rw [List.length_append]; omega) _)
  omega

end TruthMines.Results.FourRendezvous
