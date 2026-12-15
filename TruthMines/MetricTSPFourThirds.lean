import TruthMines.MetricTSPFourThirds.Basic
import TruthMines.MetricTSPFourThirds.CycleBijection
import TruthMines.MetricTSPFourThirds.ChainTours
import TruthMines.MetricTSPFourThirds.ClosedWalkShortcutting
import TruthMines.MetricTSPFourThirds.ThirdIntegralCoreReduction
import TruthMines.MetricTSPFourThirds.ThirdIntegralOnePathReduction
import TruthMines.MetricTSPFourThirds.ThirdIntegralEnumerationBounds
import TruthMines.MetricTSPFourThirds.ThirdIntegralBaseCaseZero

/-!
# Metric TSP `4/3` Conjecture (`C₇₅`): Third-Integral Uniform `9`-Eulerian Domination up to `n + 7`

End-to-end Lean 4 formalization of the Held–Karp subtour-elimination LP (`subtourLP n`), metric
Hamiltonian tour costs (`IsMetric`, `lpCost`, `tourCost`), metric closed-walk shortcutting,
uniform `9`-closed-walk `4/3`-domination, third-integral `1`-path contraction invariants, base
cases (`k = 0` Hamiltonian tour and `k = 1` / `|E_{1/3}| = 1` impossibilities), core looplessness
and multiplicity bounds, and `1`-path parity re-insertion underlying the resolution of Fischetti's
Conjecture 8(ii) (`10.5281/zenodo.24960562`) at excess `k = 7` (`|supp(x)| ≤ n + 7`).
-/
