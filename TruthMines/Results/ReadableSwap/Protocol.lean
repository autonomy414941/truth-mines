module

public import TruthMines.Results.ReadableSwap.Statement

/-!
# Schedule concatenation lemma for readable-swap protocols
-/

@[expose] public section

namespace TruthMines.Results.ReadableSwap

open SetAgreement (State)

namespace Model

variable {P A V S D : Type} (M : Model P A V S D) [DecidableEq P] [DecidableEq A]

theorem run_append (c : State P A V S) (u v : List P) :
    M.run c (u ++ v) = M.run (M.run c u) v := by
  induction u generalizing c with
  | nil => rfl
  | cons i u ih => exact ih (M.tick c i)

end Model

end TruthMines.Results.ReadableSwap
