module

public import TruthMines.Results.HypercubeC6Turan.Statement

/-!
# Open Questions for the Hypercube `C₆` Edge Turán Density

The three settled upper-bound theorems (`hypercubeC6EdgeDensityBound`,
`hypercubeC6FiniteBeatsBaber`, and `hypercubeC6AsymptoticDensityBound`) live in
`Statement.lean` and `Solution.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.HypercubeC6Turan

/-- **The `1/3` Hypercube `C₆` Turán Density Conjecture**:
Does every `ε > 0` admit an `N` such that every `C₆`-free subgraph `G ≤ Qₙ` for `n ≥ N` has
`edgeDensity G ≤ 1 / 3 + ε`? Conder (1993) constructed `C₆`-free subgraphs of `Qₙ` with edge
density at least `1/3` for all `n ≥ 3`. -/
def HypercubeC6TuranConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj],
      IsC6Free G → edgeDensity G ≤ (1 : ℝ) / 3 + ε

end TruthMines.Results.HypercubeC6Turan
