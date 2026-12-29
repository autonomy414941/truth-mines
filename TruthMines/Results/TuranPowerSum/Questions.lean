module

public import TruthMines.Results.TuranPowerSum.Statement

/-!
# Open Frontier Question for Turán's Pure Power-Sum Constants (`R_n` and `C_42`)

The settled unconditional lower bounds `R_n ≥ 101 / 200 = 0.505` (uniformly for all `n ≥ 1`) and
`C_42 = limsup_{n → ∞} R_n ≥ 101 / 200 = 0.505` (together with `R_n ≤ 1` and `C_42 ≤ 1`) live in
`Statement.lean` and `Solution.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.TuranPowerSum

/-- **Open Frontier Threshold on Turán's Pure Power-Sum Constant (`C_42 ≥ 51 / 100 = 0.51`)**:
Does Turán's asymptotic pure power-sum constant satisfy `51 / 100 ≤ C_42` (narrowing the gap toward
the candidate asymptotic upper bound `0.6863607438`)? -/
def TuranC42OpenThreshold51Div100 : Prop :=
  (51 / 100 : ℝ) ≤ turanC42

end TruthMines.TuranPowerSum
