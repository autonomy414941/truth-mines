module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.Order.Group.Abs

/-!
# Statements for Three-Variable Rado Boundedness

Defines `TruthMines.RadoBoundedness.RadoCondition` and `TruthMines.RadoBoundedness.minColours`
together with the settled headline claims:

* `Claim.radoThreeVariableBound16_proved`
* `Claim.radoThreeVariableBound15_proved`
* `Claim.radoThreeVariableBound12_proved`
* `Claim.radoThreeVariableFourColoursCoeffEight_proved`
* `Claim.radoThreeVariableFourRegularExists_proved`
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.RadoBoundedness

open Finset

/-- The coefficients `a₁, …, aₖ` satisfy Rado's condition if some nonempty subset sums to zero. -/
def RadoCondition {k : ℕ} (a : Fin k → ℤ) : Prop :=
  ∃ I : Finset (Fin k), I.Nonempty ∧ ∑ i ∈ I, a i = 0

/-- The least number of colours required to colour `ℕ` without a monochromatic positive solution
to `∑ i, a i * x i = 0`. -/
noncomputable def minColours {k : ℕ} (a : Fin k → ℤ) : ℕ :=
  sInf {r | ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
    (∀ i j, col (x i) = col (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0}

end TruthMines.RadoBoundedness

namespace TruthMines.Results.RadoBoundedness

open TruthMines.RadoBoundedness

/-- **16-Colour Bound for Three-Variable Rado Boundedness**:
Every homogeneous 3-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` whose coefficients fail
Rado's condition admits a 16-colouring of `ℕ` without monochromatic positive solutions
(`minColours a ≤ 16`), improving the 2006 bound `24` of Fox and Kleitman. -/
def Claim.radoThreeVariableBound16_proved : Prop :=
  ∀ a : Fin 3 → ℤ, ¬ RadoCondition a → minColours a ≤ 16

/-- **Fifteen-Colour Upper Bound for Three-Variable Rado Boundedness**:
Every homogeneous 3-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` whose coefficients fail
Rado's condition satisfies `minColours a ≤ 15`. -/
def Claim.radoThreeVariableBound15_proved : Prop :=
  ∀ a : Fin 3 → ℤ, ¬ RadoCondition a → minColours a ≤ 15

/-- **12-Colour Bound for Three-Variable Rado Boundedness**:
Every homogeneous 3-variable linear equation `a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` whose coefficients fail
Rado's condition admits a 12-colouring of `ℕ` without monochromatic positive solutions
(`minColours a ≤ 12`), halving the 2006 bound `24` of Fox and Kleitman. -/
def Claim.radoThreeVariableBound12_proved : Prop :=
  ∀ a : Fin 3 → ℤ, ¬ RadoCondition a → minColours a ≤ 12

/-- **Four Colours for Coefficients up to 8**:
Every homogeneous 3-variable linear equation whose coefficients are non-zero integers of absolute
value at most 8 and fail Rado's condition admits a 4-colouring of `ℕ` without monochromatic
positive solutions (`minColours a ≤ 4`). So a 4-regular non-Rado equation in three variables, if
one exists, has a coefficient of absolute value at least 9. -/
def Claim.radoThreeVariableFourColoursCoeffEight_proved : Prop :=
  ∀ a : Fin 3 → ℤ, (∀ i, a i ≠ 0 ∧ |a i| ≤ 8) → ¬ RadoCondition a → minColours a ≤ 4

/-- **Existence of a 4-Regular Non-Rado Three-Variable Equation**
(Fox–Kleitman 2006, Section 6.3; Chang–De Loera–Wesley 2022, Introduction; Ben Green's Open
Problem 21):
The signed triple `![1, 14, -2]` has no nonempty zero-sum subset, and every four-colouring
of the positive integers has a monochromatic solution to `x + 14y = 2z`. The finite
refutation and the transfer to positive solutions are both checked by Lean's kernel. -/
def Claim.radoThreeVariableFourRegularExists_proved : Prop :=
  ∃ a : Fin 3 → ℤ, ¬ RadoCondition a ∧ 5 ≤ minColours a

end TruthMines.Results.RadoBoundedness
