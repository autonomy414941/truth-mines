import TruthMines.MetricTSPFourThirds.Basic
import TruthMines.MetricTSPFourThirds.CycleBijection
import TruthMines.MetricTSPFourThirds.ChainTours
import TruthMines.MetricTSPFourThirds.CycleCutParity
import TruthMines.MetricTSPFourThirds.SubdividedTriangularPrisms
import TruthMines.MetricTSPFourThirds.TriangularPrismSubtourLP
import TruthMines.MetricTSPFourThirds.TriangularPrismUpperBound
import TruthMines.MetricTSPFourThirds.TriangularPrismExtremizer
import TruthMines.MetricTSPFourThirds.TriangularPrismMetric
import TruthMines.MetricTSPFourThirds.TriangularPrismLowerBound
import TruthMines.MetricTSPFourThirds.ClosedWalkShortcutting
import TruthMines.MetricTSPFourThirds.ThirdIntegralCoreReduction

/-!
# Metric TSP `4/3` Conjecture (`C₇₅`)

End-to-end Lean 4 formalization of the Held–Karp subtour-elimination LP (`subtourLP n`), metric
Hamiltonian tour costs (`IsMetric`, `lpCost`, `tourCost`), the exact closed-form integrality-gap
profile and unique balanced extremizer across the entire subdivided-triangular-prism family
`𝓕₃(n)` (`n + 3` support edges, arbitrary unequal spoke-length vectors `(L₀, L₁, L₂) ∈ ℕ_{≥ 1}^3`),
and metric closed-walk shortcutting, uniform `9`-walk `4/3`-domination, third-integral core
degree/cut structure, `k = 1` impossibility, and `1`-path parity re-insertion underlying the
resolution of Fischetti's Conjecture 8(ii) at excess `k = 7` (`|supp(x)| ≤ n + 7`).
-/
