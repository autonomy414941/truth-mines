import TruthMines.Frontier
import TruthMines.RadoBoundedness.MainBound
import TruthMines.RadoBoundedness.FourColours.Main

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

/-! ## Open next questions in the vein -/

/-- **Existence of a 4-Regular Non-Rado Three-Variable Equation**
(Fox–Kleitman 2006, Section 6.3; Chang–De Loera–Wesley 2022, Introduction; Ben Green's Open
Problem 21):
Does there exist a non-Rado triple `a : Fin 3 → ℤ` with `minColours a ≥ 5` (equivalently, a
non-regular homogeneous 3-variable linear equation that is 4-regular over `ℕ_{>0}`)?
Fox and Kleitman (2006, Section 1, citing Guy 1994, E14) note that `x + 2y - 5z = 0` is 3-regular
(not formalized here), while `radoThreeVariableBoundTwelve_proved` gives `minColours a ≤ 12` for
all non-Rado triples and `radoThreeVariableFourColoursCoeffEight_proved` gives `minColours a ≤ 4`
when every coefficient has absolute value at most 8. A cube-and-conquer computation with LRAT
certificates (`experiments/rado-three-variable-lower`, December 2026) answers yes for
`![3, 6, -11]`; that answer is not proved in Lean, so the statement stays registered as open. -/
@[open_question, search_keys "fox_kleitman_sharp" "Green 21" "Rado boundedness"]
def RadoThreeVariableFourRegularExists : Prop :=
  ∃ a : Fin 3 → ℤ, ¬ RadoCondition a ∧ 5 ≤ minColours a

/-- **Eleven-Colour Upper Bound for Three-Variable Rado Boundedness**:
Does every homogeneous 3-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` whose coefficients
fail Rado's condition satisfy `minColours a ≤ 11`? -/
@[open_question, search_keys "Fox Kleitman" "Rado boundedness conjecture" "three variables"]
def RadoThreeVariableBoundEleven : Prop :=
  ∀ a : Fin 3 → ℤ, ¬ RadoCondition a → minColours a ≤ 11

end TruthMines.RadoBoundedness
