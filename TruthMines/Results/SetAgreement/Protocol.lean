module

public import TruthMines.Results.SetAgreement.Statement

/-!
# Schedule concatenation lemma for read/write protocols
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement

namespace Protocol

variable {P A V S D : Type} (M : Protocol P A V S D) [DecidableEq P] [DecidableEq A]

theorem run_append (c : State P A V S) (u v : List P) :
    M.run c (u ++ v) = M.run (M.run c u) v := by
  induction u generalizing c with
  | nil => rfl
  | cons i u ih => exact ih (M.tick c i)

end Protocol

end TruthMines.Results.SetAgreement
