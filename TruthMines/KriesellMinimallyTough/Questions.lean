import TruthMines.Frontier
import TruthMines.KriesellMinimallyTough.Main

/-!
# Named Questions and Frontier for Minimally Unit-Tough Graphs

This module registers our formally proved universal minimum-degree upper bound for minimally
unit-tough finite simple graphs,

  `100 * G.minDegree < 33 * Fintype.card V + 600`

(equivalently `(G.minDegree : ℚ) < (33 / 100 : ℚ) * Fintype.card V + 6`), strictly lowering the
Katona–Soltész–Varga slope `1/3` to `33/100`, together with the open next questions in the same
research line: Kriesell's conjecture (`G.minDegree = 2` for `n ≥ 3`) and the quarter-linear barrier
`4 * G.minDegree ≤ Fintype.card V + 24`.
-/

set_option autoImplicit false

namespace TruthMines.KriesellMinimallyTough

open SimpleGraph

/-! ## Settled question -/

/-- **Universal Sub-One-Over-Three Minimum-Degree Bound for Minimally Unit-Tough Graphs:**
Every minimally unit-tough finite simple graph on a nonempty vertex set satisfies
`100 * G.minDegree < 33 * Fintype.card V + 600`, strictly improving the Katona–Soltész–Varga
universal bound `n / 3 + 1` for all `n > 1500`. -/
@[open_question, search_keys "minimally 1-tough" "Kriesell conjecture" "minimum degree" "Katona Soltesz Varga" "n/3" "toughness"]
def KriesellUniversalSlopeBound : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    IsMinimallyUnitTough G → 100 * G.minDegree < 33 * Fintype.card V + 600

/-- Unconditional formal proof of `KriesellUniversalSlopeBound`. -/
theorem kriesellUniversalSlopeBound_proved : KriesellUniversalSlopeBound :=
  fun _ _ _ _ _ _ hMin => minimally_unit_tough_minDegree_lt hMin

/-! ## Open next questions in the vein -/

/-- **Kriesell's Conjecture:** Every minimally unit-tough finite simple graph on at least three
vertices has minimum degree equal to two. -/
@[open_question, search_keys "Kriesell conjecture" "minimally 1-tough" "minimum degree 2" "toughness"]
def KriesellConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ Fintype.card V → IsMinimallyUnitTough G → G.minDegree = 2

/-- **Quarter-Linear Minimum-Degree Bound for Minimally Unit-Tough Graphs:**
Does every minimally unit-tough finite simple graph on a nonempty vertex set satisfy
`4 * G.minDegree ≤ Fintype.card V + 24`, reaching the natural threshold of the critical cut lower
bound `k(e) ≥ δ(G) - 2`? -/
@[open_question, search_keys "minimally 1-tough" "Kriesell conjecture" "minimum degree" "n/4" "Katona Soltesz Varga"]
def KriesellQuarterLinearBound : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    IsMinimallyUnitTough G → 4 * G.minDegree ≤ Fintype.card V + 24

end TruthMines.KriesellMinimallyTough
