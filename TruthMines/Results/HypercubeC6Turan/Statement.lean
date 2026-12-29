module

public import TruthMines.Results.HypercubeC6Turan.Statement.Defs

/-!
# Statements for the Hypercube `C₆` Edge Turán Density

Declares the three settled upper bounds on the edge density of `C₆`-free subgraphs of the
`n`-dimensional hypercube `Qₙ`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.HypercubeC6Turan

/-- **Explicit Finite-`n` Hypercube `C₆` Edge Turán Bound (`179 / 500 + 228 / (n - 3)`)**:
For every `n ≥ 4` and every `C₆`-free subgraph `G ≤ Qₙ`,
`edgeDensity G ≤ 179 / 500 + 228 / (n - 3)`. -/
def Claim.hypercubeC6EdgeDensityBound : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj],
      IsC6Free G → edgeDensity G ≤ (179 : ℝ) / 500 + 228 / ((n : ℝ) - 3)

/-- **Strict Finite-`n` Improvement over Baber (2012, `0.36577`)**:
For every `n ≥ 29347` and every `C₆`-free subgraph `G ≤ Qₙ`,
`edgeDensity G < 36577 / 100000`. -/
def Claim.hypercubeC6FiniteBeatsBaber : Prop :=
  ∀ n : ℕ, 29347 ≤ n →
    ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj],
      IsC6Free G → edgeDensity G < (36577 : ℝ) / 100000

/-- **Eventual Strict Upper Bound `edgeDensity G < 179 / 500 = 0.358`**:
There exists `N` such that for all `n ≥ N` and every `C₆`-free subgraph `G ≤ Qₙ`,
`edgeDensity G < 179 / 500` (and `hypercube_c6_asymptotic_exact_bound` yields
`π_e(C₆) ≤ 36037459 / 100663296 < 179 / 500`). -/
def Claim.hypercubeC6AsymptoticDensityBound : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj],
      IsC6Free G → edgeDensity G < (179 : ℝ) / 500

end TruthMines.Results.HypercubeC6Turan
