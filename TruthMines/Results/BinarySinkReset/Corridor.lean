module

public import TruthMines.Results.BinarySinkReset.Tail

/-!
# Lemmas for the eight control states and corridor
-/

@[expose] public section

open Function TruthMines.Core.Automata

namespace TruthMines.Results.BinarySinkReset

variable {m : ℕ}

lemma track_shift (i : Fin (m + 1)) (h : i.val < m) :
    (engine m).step (track i) false = track ⟨i.val + 1, by omega⟩ := by
  simp [engine, shift, track, h]

lemma track_turn (i : Fin (m + 1)) : (engine m).step (track i) true = track i.rev := rfl

end TruthMines.Results.BinarySinkReset
