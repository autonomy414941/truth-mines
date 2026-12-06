import TruthMines.Frontier
import TruthMines.RadoBoundedness.MainBound
import TruthMines.RadoBoundedness.FourColours.Main
import TruthMines.RadoBoundedness.FourteenLower.Bound
import TruthMines.RadoBoundedness.FourteenLower.DyadicSix
import TruthMines.RadoBoundedness.FourteenLower.Rainbow
import TruthMines.RadoBoundedness.FourteenLower.Window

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
@[open_question, search_keys "Green 21" "Fox Kleitman" "Rado boundedness conjecture"]
def RadoThreeVariableBoundSixteen : Prop :=
  ∀ a : Fin 3 → ℤ, ¬ RadoCondition a → minColours a ≤ 16

theorem radoThreeVariableBoundSixteen_proved : RadoThreeVariableBoundSixteen :=
  minColours_le_sixteen

/-- **Fifteen-Colour Upper Bound for Three-Variable Rado Boundedness**:
Every homogeneous 3-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` whose coefficients fail
Rado's condition satisfies `minColours a ≤ 15`. -/
@[open_question, search_keys "Fox Kleitman" "Rado boundedness conjecture" "three variables"]
def RadoThreeVariableBoundFifteen : Prop :=
  ∀ a : Fin 3 → ℤ, ¬ RadoCondition a → minColours a ≤ 15

theorem radoThreeVariableBoundFifteen_proved : RadoThreeVariableBoundFifteen :=
  minColours_le_fifteen

/-- **12-Colour Bound for Three-Variable Rado Boundedness**:
Every homogeneous 3-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` whose coefficients fail
Rado's condition admits a 12-colouring of `ℕ` without monochromatic positive solutions
(`minColours a ≤ 12`), halving the 2006 bound `24` of Fox and Kleitman. -/
@[open_question, search_keys "Green 21" "Fox Kleitman" "Rado boundedness conjecture"]
def RadoThreeVariableBoundTwelve : Prop :=
  ∀ a : Fin 3 → ℤ, ¬ RadoCondition a → minColours a ≤ 12

theorem radoThreeVariableBoundTwelve_proved : RadoThreeVariableBoundTwelve :=
  minColours_le_twelve

/-- **Four Colours for Coefficients up to 8**:
Every homogeneous 3-variable linear equation whose coefficients are non-zero integers of absolute
value at most 8 and fail Rado's condition admits a 4-colouring of `ℕ` without monochromatic
positive solutions (`minColours a ≤ 4`). So a 4-regular non-Rado equation in three variables, if
one exists, has a coefficient of absolute value at least 9. -/
@[open_question, search_keys "Green 21" "Fox Kleitman" "Chang De Loera Wesley" "4-regular"]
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
@[open_question, search_keys "fox_kleitman_sharp" "Green 21" "Rado boundedness"]
def RadoThreeVariableFourRegularExists : Prop :=
  ∃ a : Fin 3 → ℤ, ¬ RadoCondition a ∧ 5 ≤ minColours a

theorem radoThreeVariableFourRegularExists_proved : RadoThreeVariableFourRegularExists :=
  ⟨![1, 14, -2], not_rado_one_fourteen_neg_two, minColours_one_fourteen_neg_two_ge_five⟩

/-! ## Open next question -/

/-- **Eleven-Colour Upper Bound for Three-Variable Rado Boundedness**:
Does every homogeneous 3-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` whose coefficients
fail Rado's condition satisfy `minColours a ≤ 11`? -/
@[open_question, search_keys "Fox Kleitman" "Rado boundedness conjecture" "three variables"]
def RadoThreeVariableBoundEleven : Prop :=
  ∀ a : Fin 3 → ℤ, ¬ RadoCondition a → minColours a ≤ 11

end TruthMines.RadoBoundedness
