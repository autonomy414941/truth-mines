module

public import TruthMines.Results.RadoBoundedness.Statement

/-!
# Open Frontier Questions for Three-Variable Rado Boundedness

Retains the open question `RadoThreeVariableBound11` beyond the settled bounds proved in
`TruthMines.Results.RadoBoundedness.Solution`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.RadoBoundedness

/-- **Eleven-Colour Upper Bound for Three-Variable Rado Boundedness**:
Does every homogeneous 3-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` whose coefficients
fail Rado's condition satisfy `minColours a ≤ 11`? -/
def RadoThreeVariableBound11 : Prop :=
  ∀ a : Fin 3 → ℤ, ¬ RadoCondition a → minColours a ≤ 11

end TruthMines.RadoBoundedness
