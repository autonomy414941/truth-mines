module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import TruthMines.Core.Automata.SubsetReset.Sink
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

open TruthMines.Core.Automata.SubsetReset

namespace TruthMines.Results.FourRendezvous

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α} {T : ℕ}

lemma NoFour.sink (h : NoFour A T) : NoFour A.sinkAutomaton T :=
  FiberBound.sink (B := 3) h

lemma NoFour.small_sink (h : NoFour A T) (hsync : A.IsSynchronizing)
    (hn : 4 ≤ Fintype.card Q) {N : ℕ} (hm : Fintype.card A.SinkState ≤ N) :
    T < (4+N^2)*Fintype.card Q := by
  obtain ⟨x, hx⟩ := A.sinkFinset_nonempty_of_isSynchronizing hsync
  have : Nonempty A.SinkState := ⟨⟨x,hx⟩⟩
  have hs := A.sinkAutomaton_isSynchronizing hsync
  have hr : A.sinkAutomaton.resetThreshold ≤ N^2*Fintype.card Q := by
    have hh := A.sinkAutomaton.six_mul_resetThreshold_le_cube_sub hs
    have hmn : Fintype.card A.SinkState ≤ Fintype.card Q := Fintype.card_subtype_le _
    have hc := Nat.mul_le_mul (Nat.pow_le_pow_left hm 2) hmn
    rw [← pow_succ, show 2 + 1 = 3 from rfl] at hc
    omega
  have ht := FiberBound.sink_time_bound (B := 3) h hsync hn hr
  simpa [add_mul] using ht

end TruthMines.Results.FourRendezvous
