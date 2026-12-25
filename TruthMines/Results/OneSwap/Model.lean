module

public import TruthMines.Results.OneSwap.Statement

/-!
# Execution lemmas for four processes and one swap object
-/

@[expose] public section

namespace TruthMines.Results.OneSwap

namespace Protocol

variable {S : Type} (P : Protocol S)

theorem append (input : Input) (w : List Name) (i : Name) :
    P.run input (w ++ [i]) = P.step (P.run input w) i := by
  simp [run, List.foldl_append]

variable {P} {input : Input} {w : List Name} {i : Name} {d : ℕ}

theorem persists (h : P.result input w i = some d) (v : List Name) :
    P.result input (w ++ v) i = some d := by
  induction v using List.reverseRecOn with
  | nil => simpa
  | append_singleton v j ih =>
    unfold result at ih ⊢
    rw [← List.append_assoc, append]
    unfold step
    by_cases e : i = j
    · subst j; rw [ih]; exact ih
    split
    · exact ih
    simpa [e]

end Protocol

end TruthMines.Results.OneSwap
