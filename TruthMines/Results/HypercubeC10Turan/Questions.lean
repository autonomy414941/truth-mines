module

public import TruthMines.Results.HypercubeC10Turan.Statement

/-!
# Open Questions for the Hypercube `C₁₀` Edge Turán Density

The five settled theorems (`pejicHypercubeC10EqualsC6Question_disproved`,
`hypercubeC10EdgeDensityBound`, `hypercubeC10AsymptoticExactBound`,
`hypercubeC10EventualSub27Percent`, and `conderHypercubeC6LowerBound`) live in
`Statement.lean` and `Solution.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.HypercubeC10Turan

/-- **Closing the Gap `1 / 12 ≤ π_□(C₁₀) < 27 / 100` Toward `1 / 4` or `1 / 6`**:
Does `π_□(C₁₀) ≤ 1 / 4` hold? Pejić (2026) established `π_□(C₁₀) ≥ 1 / 12`, and our `Q₄`
certificate proves `π_□(C₁₀) ≤ 566231 / 2097152 < 27 / 100`. -/
def HypercubeC10QuarterBoundQuestion : Prop :=
  hypercubeTuranDensity (@IsC10Free) ≤ (1 : ℝ) / 4

end TruthMines.Results.HypercubeC10Turan
