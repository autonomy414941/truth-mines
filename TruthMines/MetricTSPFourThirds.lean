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

/-!
# Metric TSP `4/3` Conjecture (`C₇₅`)

End-to-end Lean 4 formalization of the Held–Karp subtour-elimination LP (`subtourLP n`), metric
Hamiltonian tour costs (`IsMetric`, `lpCost`, `tourCost`), and the exact closed-form integrality-gap
profile and unique balanced extremizer across the entire subdivided-triangular-prism family
`𝓕₃(n)` (`n + 3` support edges, arbitrary unequal spoke-length vectors `(L₀, L₁, L₂) ∈ ℕ_{≥ 1}^3`).
-/
