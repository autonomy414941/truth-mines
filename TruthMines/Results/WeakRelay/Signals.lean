module

public import TruthMines.Results.WeakRelay.Statement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

namespace TruthMines.Results.WeakRelay

namespace Code
variable (D : Code)

def p := 2 * D.fresh ^ 2
def q := (D.beam + D.forward) ^ 2 + D.p + 1

end Code

end TruthMines.Results.WeakRelay
