module

public import TruthMines.CycleColoring.Statement

/-!
# The one-dependent case of the cycle coloring problem

An affirmative answer for (1,q), every q ≥ 5, in Holroyd, Hutchcroft and
Levy, *Finitely dependent cycle coloring*, §6(i), arXiv:1707.09374.
-/

public section

namespace TruthMines.CycleColoring

/-- For every q ≥ 5 there are color-symmetric stationary one-dependent
proper q-colorings of all cycles, with common interval marginals. -/
theorem one_dependent_cycles (q : ℕ) (hq : 5 ≤ q) :
    ∃ p c : List (Fin q) → ℝ, CycleLaws p c := by
  sorry

end TruthMines.CycleColoring
