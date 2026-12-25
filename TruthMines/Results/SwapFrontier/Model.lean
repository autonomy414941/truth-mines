module

public import TruthMines.Results.SwapFrontier.Statement

/-!
# Execution lemmas for one-shot set agreement with swap-only objects
-/

@[expose] public section

namespace TruthMines.Results.SwapFrontier

open Finset Function

variable {n m k : ℕ} {S : Type}

namespace Protocol

variable (P : Protocol n m S)

theorem append (u : Fin n → ℕ) (w : List (Fin n)) (i : Fin n) :
    P.run u (w ++ [i]) = P.step (P.run u w) i := by simp [run, List.foldl_append]

theorem other (x : State n m S) {i j : Fin n} (ne : j ≠ i) :
    (P.step x i).pc j = x.pc j := by
  unfold step
  split
  · split <;> simp [ne]
  rfl

variable {P} {u : Fin n → ℕ} {w : List (Fin n)} {i : Fin n} {d : ℕ}

theorem persists (h : P.result u w i = some d) (v : List (Fin n)) :
    P.result u (w ++ v) i = some d := by
  induction v using List.reverseRecOn with
  | nil => simpa
  | append_singleton v j ih =>
    unfold result at ih ⊢
    rw [← List.append_assoc, append]
    by_cases e : i = j
    · subst j; simp [step, ih]
    rw [other _ _ e, ih]

end Protocol

end TruthMines.Results.SwapFrontier
