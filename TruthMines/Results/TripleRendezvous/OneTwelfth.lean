module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import TruthMines.Core.Automata.SubsetReset.Sink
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

open TruthMines.Core.Automata.SubsetReset

namespace TruthMines.Results.TripleRendezvous

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α} {T : ℕ}

lemma noTriple_small_sink (h : NoTriple A T) (hsync : A.IsSynchronizing)
    (hn : 3 ≤ Fintype.card Q) (hsmall : Fintype.card A.SinkState ≤ 2) :
    T < 4 * Fintype.card Q := by
  obtain ⟨x, hx⟩ := A.sinkFinset_nonempty_of_isSynchronizing hsync
  have : Nonempty A.SinkState := ⟨⟨x,hx⟩⟩
  have hs := A.sinkAutomaton_isSynchronizing hsync
  have hb := A.sinkAutomaton.six_mul_resetThreshold_le_cube_sub hs
  have hr : A.sinkAutomaton.resetThreshold ≤ 1 := by
    have := Nat.pow_le_pow_left hsmall 3
    omega
  have ht := FiberBound.sink_time_bound (B := 2) h hsync hn hr
  omega

end TruthMines.Results.TripleRendezvous
