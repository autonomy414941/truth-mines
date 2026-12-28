module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Definitions for Polynomial Inscriptions on Winding Arcs

Pure definitions (`rot`, `trace`) shared by `Statement.lean` and `Phase.lean`.
-/

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs

/-- Angles in radians. -/
def rot (x : ℝ) := Complex.exp ((x : ℂ) * Complex.I)

def trace (r θ : ℝ → ℝ) (t : ℝ) := (r t : ℂ) * rot (θ t)

end TruthMines.PolynomialPegs
