import TruthMines.Frontier
import TruthMines.PlanarUnitDistanceFractionalBound.Main

/-!
# Named Questions and Frontier for Small-Order Planar Unit-Distance Fractional Coloring

Registers the settled `|V| ≤ 11` (`n* ≥ 12`) `(7 : 2)`-colorability and `χ_f(G) ≤ 7 / 2` theorems
alongside the next open boundary questions in the interval `12 ≤ n* ≤ 23` for `#frontier` and
`#frontier_json`.
-/

set_option autoImplicit false

namespace TruthMines.PlanarUnitDistanceFractionalBound

/-! ## Settled questions -/

/-- **Two-Fold Seven-Colorability of Planar Unit-Distance Graphs up to Order Eleven**:
Every planar unit-distance graph in `ℝ × ℝ` on `n ≤ 11` vertices admits a `(7 : 2)`-coloring. -/
@[open_question, search_keys "hadwiger-nelson-fractional" "HasSevenTwoColoring" "10.5281/zenodo.24908807"]
def PlanarUDGSevenTwoColorableLeEleven : Prop :=
  ∀ (n : ℕ), n ≤ 11 →
    ∀ (G : SimpleGraph (Fin n)) (pts : Fin n → ℝ × ℝ),
      IsUnitDistanceEmbedding G pts →
      ∃ col : Fin n → Finset (Fin 7), HasSevenTwoColoring G col

theorem planarUDGSevenTwoColorableLeEleven_proved : PlanarUDGSevenTwoColorableLeEleven :=
  fun n hn G pts hUDG =>
    planar_udg_hasSevenTwoColoring_of_card_le_eleven G pts hUDG
      (by rw [Fintype.card_fin]; exact hn)

/-- **Fractional Chromatic Threshold `n* ≥ 12` for Planar Unit-Distance Graphs**:
Every planar unit-distance graph in `ℝ × ℝ` on `n ≤ 11` vertices admits a valid fractional
coloring of total weight `7 / 2`, improving the minimum-order lower bound for `χ_f(G) > 7 / 2`
from `n* ≥ 10` (`|V| ≤ 9`) to `n* ≥ 12`. -/
@[open_question, search_keys "hadwiger-nelson-fractional" "1501.01647" "10.5281/zenodo.24908807"]
def PlanarUDGFractionalChromaticLeSevenHalvesUpToEleven : Prop :=
  ∀ (n : ℕ), n ≤ 11 →
    ∀ (G : SimpleGraph (Fin n)) (pts : Fin n → ℝ × ℝ),
      IsUnitDistanceEmbedding G pts →
      ∃ fc : FractionalColoring G, fc.totalWeight = 7 / 2

theorem planarUDGFractionalChromaticLeSevenHalvesUpToEleven_proved :
    PlanarUDGFractionalChromaticLeSevenHalvesUpToEleven :=
  fun n hn G pts hUDG =>
    planar_udg_chi_f_le_seven_halves_of_card_le_eleven G pts hUDG
      (by rw [Fintype.card_fin]; exact hn)

/-! ## Open next questions in the vein -/

/-- **Order-Twelve Planar Unit-Distance Fractional Coloring Question (`n* ≥ 13` vs. `n* = 12`)**:
Does every `12`-vertex planar unit-distance graph in `ℝ × ℝ` admit a fractional coloring of total
weight at most `7 / 2`? -/
@[open_question, search_keys "hadwiger-nelson-fractional" "1501.01647" "Cranston Rabern"]
def PlanarUDGFractionalChromaticLeSevenHalvesOrderTwelve : Prop :=
  ∀ (G : SimpleGraph (Fin 12)) (pts : Fin 12 → ℝ × ℝ),
    IsUnitDistanceEmbedding G pts →
    ∃ fc : FractionalColoring G, fc.totalWeight ≤ 7 / 2

/-- **Sub-Twenty-Three Planar Unit-Distance Witness Question (`n* < 23`)**:
Does there exist a planar unit-distance graph on `n ≤ 22` vertices in `ℝ × ℝ` whose fractional
chromatic number strictly exceeds `7 / 2` (i.e. admitting no fractional coloring of total weight
at most `7 / 2`), improving the `23`-vertex upper bound (`χ_f = 25 / 7`)? -/
@[open_question, search_keys "hadwiger-nelson-fractional" "G23Spec" "25/7"]
def PlanarUDGSubTwentyThreeExceedingSevenHalves : Prop :=
  ∃ (n : ℕ), n ≤ 22 ∧
    ∃ (G : SimpleGraph (Fin n)) (pts : Fin n → ℝ × ℝ),
      IsUnitDistanceEmbedding G pts ∧
      ∀ fc : FractionalColoring G, (7 / 2 : ℚ) < fc.totalWeight

end TruthMines.PlanarUnitDistanceFractionalBound
