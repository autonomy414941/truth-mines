module

public import TruthMines.Results.UnitDistanceDensity2D.Statement

/-!
# Open Follow-Up Questions for Planar Unit-Distance-Avoiding Density and Hadwiger–Nelson

Records headline open conjectures and record-improvement targets beyond the settled results proved
in `TruthMines.Results.UnitDistanceDensity2D.Solution`:
- Matching or beating the Rényi group's uncertified December 2023 announcement
  (`m₁(ℝ²) ≤ 483 / 2000 = 0.2415`),
- Erdős Problem #232 toward Croft's 1967 tortoise lower bound `0.229365…` (`m₁(ℝ²) ≤ 23 / 100`),
- The seven-color Hadwiger–Nelson chromatic lower bound conjecture (`7 ≤ k`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity2D

/-- **Certifying the Announced `0.2415` Planar Density Threshold (`m₁(ℝ²) ≤ 483 / 2000`)**:
Can a machine-checked certificate establish `m₁(ℝ²) ≤ 483 / 2000 = 0.2415`, matching the uncertified
value announced by Dániel Varga for the Rényi Institute group in December 2023? -/
def Erdos232PlanarDensityAtMost483Div2000 : Prop :=
  unitDistanceSupremeDensity ≤ 483 / 2000

/-- **Erdős Problem #232 Toward Croft's Tortoise Lower Bound (`m₁(ℝ²) ≤ 23 / 100`)**:
Croft's 1967 hexagonal tortoise construction achieves a unit-distance-avoiding planar density of
`0.229365…`. Does `m₁(ℝ²) ≤ 23 / 100` hold? -/
def Erdos232PlanarDensityAtMost23Div100 : Prop :=
  unitDistanceSupremeDensity ≤ 23 / 100

/-- **Seven-Color Hadwiger–Nelson Conjecture (`χ(ℝ²) = 7`)**:
Does every finite cover of the Euclidean plane `ℝ²` by `k` unit-distance-avoiding sets require at
least `7` sets (`7 ≤ k`, matching the `7`-coloring of hexagonal tilings)? -/
def ChromaticNumberPlaneAtLeastSeven : Prop :=
  ∀ (k : ℕ) (C : Fin k → Set Space2),
    (∀ i : Fin k, IsUnitDistanceAvoiding (C i)) →
    (⋃ i : Fin k, C i) = Set.univ →
    7 ≤ k

end TruthMines.UnitDistanceDensity2D
