import TruthMines.RadoBoundedness.MainBound
import TruthMines.RadoBoundedness.FourColours.Main
import TruthMines.RadoBoundedness.Lower14.Bound
import TruthMines.RadoBoundedness.Lower14.Dyadic6
import TruthMines.RadoBoundedness.Lower14.Rainbow
import TruthMines.RadoBoundedness.Lower14.Window

/-!
# Named Questions and Frontier for Three-Variable Rado Boundedness

This module registers the settled bounds `minColours a ≤ 12` (halving Fox–Kleitman's 2006
Theorem 2 bound of `24` for homogeneous 3-variable equations), `minColours a ≤ 15`,
`minColours a ≤ 16`, and `minColours a ≤ 4` for coefficients of absolute value at most 8,
together with the remaining open questions in Ben Green's Open Problem 21
(`Green21.green_21.variants.fox_kleitman_sharp`) for `#frontier` and `#frontier_json`.
-/

set_option autoImplicit false

namespace TruthMines.RadoBoundedness

/-! ## Settled questions -/

/-- **16-Colour Bound for Three-Variable Rado Boundedness**:
Every homogeneous 3-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` whose coefficients fail
Rado's condition admits a 16-colouring of `ℕ` without monochromatic positive solutions
(`minColours a ≤ 16`), improving the 2006 bound `24` of Fox and Kleitman. -/
def RadoThreeVariableBound16 : Prop :=
  ∀ a : Fin 3 → ℤ, ¬ RadoCondition a → minColours a ≤ 16

theorem radoThreeVariableBound16_proved : RadoThreeVariableBound16 :=
  minColours_le_16

/-- **Fifteen-Colour Upper Bound for Three-Variable Rado Boundedness**:
Every homogeneous 3-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` whose coefficients fail
Rado's condition satisfies `minColours a ≤ 15`. -/
def RadoThreeVariableBound15 : Prop :=
  ∀ a : Fin 3 → ℤ, ¬ RadoCondition a → minColours a ≤ 15

theorem radoThreeVariableBound15_proved : RadoThreeVariableBound15 :=
  minColours_le_15

/-- **12-Colour Bound for Three-Variable Rado Boundedness**:
Every homogeneous 3-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` whose coefficients fail
Rado's condition admits a 12-colouring of `ℕ` without monochromatic positive solutions
(`minColours a ≤ 12`), halving the 2006 bound `24` of Fox and Kleitman. -/
def RadoThreeVariableBound12 : Prop :=
  ∀ a : Fin 3 → ℤ, ¬ RadoCondition a → minColours a ≤ 12

theorem radoThreeVariableBound12_proved : RadoThreeVariableBound12 :=
  minColours_le_12

/-- **Four Colours for Coefficients up to 8**:
Every homogeneous 3-variable linear equation whose coefficients are non-zero integers of absolute
value at most 8 and fail Rado's condition admits a 4-colouring of `ℕ` without monochromatic
positive solutions (`minColours a ≤ 4`). So a 4-regular non-Rado equation in three variables, if
one exists, has a coefficient of absolute value at least 9. -/
def RadoThreeVariableFourColoursCoeffEight : Prop :=
  ∀ a : Fin 3 → ℤ, (∀ i, a i ≠ 0 ∧ |a i| ≤ 8) → ¬ RadoCondition a → minColours a ≤ 4

theorem radoThreeVariableFourColoursCoeffEight_proved : RadoThreeVariableFourColoursCoeffEight :=
  minColours_le_four_of_coeff_le_eight

/-- **Existence of a 4-Regular Non-Rado Three-Variable Equation**
(Fox–Kleitman 2006, Section 6.3; Chang–De Loera–Wesley 2022, Introduction; Ben Green's Open
Problem 21):
The signed triple `![1, 14, -2]` has no nonempty zero-sum subset, and every four-colouring
of the positive integers has a monochromatic solution to `x + 14y = 2z`. The finite
refutation and the transfer to positive solutions are both checked by Lean's kernel. -/
def RadoThreeVariableFourRegularExists : Prop :=
  ∃ a : Fin 3 → ℤ, ¬ RadoCondition a ∧ 5 ≤ minColours a

theorem radoThreeVariableFourRegularExists_proved : RadoThreeVariableFourRegularExists :=
  ⟨![1, 14, -2], not_rado_1_14_neg_2, minColours_1_14_neg_2_ge_5⟩

/-! ## Open next question -/

/-- **Eleven-Colour Upper Bound for Three-Variable Rado Boundedness**:
Does every homogeneous 3-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` whose coefficients
fail Rado's condition satisfy `minColours a ≤ 11`? -/
def RadoThreeVariableBound11 : Prop :=
  ∀ a : Fin 3 → ℤ, ¬ RadoCondition a → minColours a ≤ 11

end TruthMines.RadoBoundedness
