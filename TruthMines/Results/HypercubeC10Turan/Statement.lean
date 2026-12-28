module

public import TruthMines.Results.HypercubeC10Turan.Statement.Defs

/-!
# Statements for the Hypercube `C₁₀` Edge Turán Density and Pejić's Question

Declares `PejicHypercubeC10EqualsC6Question` and the five settled claims on the hypercube `C₁₀`
edge Turán density, Conder's `1 / 3` `C₆`-free lower bound, and the negative resolution
`π_□(C₁₀) ≠ π_□(C₆)` of Pejić's open question (`arXiv:2608.12237`, Section 4).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.HypercubeC10Turan

open TruthMines.Results.HypercubeC6Turan

/-- **Marko Pejić's Question on Whether `π_□(C₁₀) = π_□(C₆)` (`arXiv:2608.12237`, Section 4)**:
Does the asymptotic hypercube edge Turán density of `C₁₀` equal that of `C₆`? Settled negatively by
`pejicHypercubeC10EqualsC6Question_disproved` (`π_□(C₁₀) ≤ 566231 / 2097152 < 27 / 100 < 1 / 3 ≤ π_□(C₆)`). -/
def PejicHypercubeC10EqualsC6Question : Prop :=
  hypercubeTuranDensity (@IsC10Free) = hypercubeTuranDensity (@IsC6Free)

/-- Disproof of `PejicHypercubeC10EqualsC6Question`: `π_□(C₁₀) ≠ π_□(C₆)`. -/
def Claim.pejicHypercubeC10EqualsC6Question_disproved : Prop :=
  ¬ PejicHypercubeC10EqualsC6Question

/-- **Explicit Finite-`n` Hypercube `C₁₀` Edge Turán Bound (`566231 / 2097152 + 123879 / (n - 3)`)**:
For every `n ≥ 4` and every `C₁₀`-free subgraph `G ≤ Qₙ`,
`edgeDensity G ≤ 566231 / 2097152 + 123879 / (n - 3)`. -/
def Claim.hypercubeC10EdgeDensityBound : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj],
      IsC10Free G → edgeDensity G ≤ (566231 : ℝ) / 2097152 + 123879 / ((n : ℝ) - 3)

/-- **Uniform `ε`-Form Asymptotic Upper Bound `π_□(C₁₀) ≤ 566231 / 2097152 < 27 / 100`**:
For every `ε > 0`, there exists a uniform dimension cutoff `N` such that for all `n ≥ N` and every
`C₁₀`-free subgraph `G ≤ Qₙ`, `edgeDensity G < 566231 / 2097152 + ε` (yielding
`hypercubeTuranDensity (@IsC10Free) ≤ 566231 / 2097152 < 27 / 100`). -/
def Claim.hypercubeC10AsymptoticExactBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj],
      IsC10Free G → edgeDensity G < (566231 : ℝ) / 2097152 + ε

/-- **Eventual Strict Upper Bound `edgeDensity G < 27 / 100` for `C₁₀`-Free Hypercube Subgraphs**:
There exists `N` such that for all `n ≥ N` and every `C₁₀`-free subgraph `G ≤ Qₙ`,
`edgeDensity G < 27 / 100`. -/
def Claim.hypercubeC10EventualSub27Percent : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj],
      IsC10Free G → edgeDensity G < (27 : ℝ) / 100

/-- **Conder's `1 / 3` Hypercube `C₆`-Free Lower Bound (1993)**:
For every dimension `n ≥ 1`, there exists a `C₆`-free subgraph `G ≤ Qₙ` with
`edgeDensity G ≥ 1 / 3`. -/
def Claim.conderHypercubeC6LowerBound : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ (G : SimpleGraph (QVert n)) (_ : DecidableRel G.Adj),
      IsC6Free G ∧ (1 : ℝ) / 3 ≤ edgeDensity G

end TruthMines.Results.HypercubeC10Turan
