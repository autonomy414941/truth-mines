module

public import TruthMines.Results.PlanarUnitDistanceFractionalBound.Statement

/-!
# Open Frontier Questions for Small-Order Planar Unit-Distance Fractional Coloring

The settled `|V| ≤ 11` (`n* ≥ 12`) theorems live in `Statement.lean` and `Solution.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.PlanarUnitDistanceFractionalBound

/-- **Order-12 Planar Unit-Distance Fractional Coloring Question (`n* ≥ 13` vs. `n* = 12`)**:
Does every `12`-vertex planar unit-distance graph in `ℝ × ℝ` admit a fractional coloring of total
weight at most `7 / 2`? -/
def PlanarUDGFractionalChromaticLeSevenHalvesOrder12 : Prop :=
  ∀ (G : SimpleGraph (Fin 12)) (pts : Fin 12 → ℝ × ℝ),
    IsUnitDistanceEmbedding G pts →
    ∃ fc : FractionalColoring G, fc.totalWeight ≤ 7 / 2

/-- **Sub-23 Planar Unit-Distance Witness Question (`n* < 23`)**:
Does there exist a planar unit-distance graph on `n ≤ 22` vertices in `ℝ × ℝ` whose fractional
chromatic number strictly exceeds `7 / 2` (i.e. admitting no fractional coloring of total weight
at most `7 / 2`), improving the `23`-vertex upper bound (`χ_f = 25 / 7`)? -/
def PlanarUDGSub23ExceedingSevenHalves : Prop :=
  ∃ (n : ℕ), n ≤ 22 ∧
    ∃ (G : SimpleGraph (Fin n)) (pts : Fin n → ℝ × ℝ),
      IsUnitDistanceEmbedding G pts ∧
      ∀ fc : FractionalColoring G, (7 / 2 : ℚ) < fc.totalWeight

end TruthMines.Results.PlanarUnitDistanceFractionalBound
