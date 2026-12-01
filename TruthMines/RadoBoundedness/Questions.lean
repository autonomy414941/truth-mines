import TruthMines.Frontier
import TruthMines.RadoBoundedness.MainBound
import TruthMines.RadoBoundedness.FourColours.Main

/-!
# Named Questions and Frontier for Three-Variable Rado Boundedness

This module registers the settled bound `minColours a ≤ 16` (sharpening Fox–Kleitman's 2006
Theorem 2 bound of `24` by 8 colours for homogeneous 3-variable equations), the settled bound
`minColours a ≤ 4` for coefficients of absolute value at most 8, and the remaining open
questions in Ben Green's Open Problem 21 (`green_21.variants.fox_kleitman_sharp`) for `#frontier`
and `#frontier_json`.
-/

set_option autoImplicit false

namespace TruthMines.RadoBoundedness

/-! ## Settled question -/

/-- **16-Colour Bound for Three-Variable Rado Boundedness**:
Every homogeneous 3-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` whose coefficients fail
Rado's condition admits a 16-colouring of `ℕ` without monochromatic positive solutions
(`minColours a ≤ 16`), improving the 2006 bound `24` of Fox and Kleitman. -/
@[open_question, search_keys "Green 21" "Fox Kleitman" "Rado boundedness conjecture"]
def RadoThreeVariableBoundSixteen : Prop :=
  ∀ a : Fin 3 → ℤ, ¬ RadoCondition a → minColours a ≤ 16

theorem radoThreeVariableBoundSixteen_proved : RadoThreeVariableBoundSixteen :=
  minColours_le_sixteen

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
Fox and Kleitman (2006, p. 2, citing Guy 1994, E14) note that `x + 2y - 5z = 0` is 3-regular (not
formalized here), while `radoThreeVariableBoundSixteen_proved` gives `minColours a ≤ 16` for all
non-Rado triples and `radoThreeVariableFourColoursCoeffEight_proved` gives `minColours a ≤ 4` when
every coefficient has absolute value at most 8. -/
@[open_question, search_keys "fox_kleitman_sharp" "Green 21" "Rado boundedness"]
def RadoThreeVariableFourRegularExists : Prop :=
  ∃ a : Fin 3 → ℤ, ¬ RadoCondition a ∧ 5 ≤ minColours a

/-- **Fifteen-Colour Upper Bound for Three-Variable Rado Boundedness**:
Can the uniform upper bound on `minColours a` for non-Rado 3-variable equations be lowered from
`16` to `15`? -/
@[open_question, search_keys "Fox Kleitman" "Rado boundedness conjecture" "three variables"]
def RadoThreeVariableBoundFifteen : Prop :=
  ∀ a : Fin 3 → ℤ, ¬ RadoCondition a → minColours a ≤ 15

end TruthMines.RadoBoundedness
