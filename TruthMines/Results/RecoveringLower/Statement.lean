module

public import TruthMines.Results.RecoveringSets.Statement

/-!
# Statement: A binary rate of 0.25215 for recovering sets

Specification for `recovering_lower`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.RecoveringLower

open Finset TruthMines.RecoveringSets

/-- For every sufficiently large ground set there is a recovering family
of size at least 2^(0.25215 n). The powers express the inequality exactly. -/
def Claim.recovering_lower : Prop :=
  ∀ (n : ℕ), 20200000000 ≤ n →
    ∃ C : Finset (Finset (Fin n)), Recovering C ∧ 2^(5043*n) ≤ C.card^20000

end TruthMines.Results.RecoveringLower
