# Degree-Diameter Problem Lower Bounds for Diameter 3 (`N(19, 3)` and `N(20, 3)`)

## Problem Statement and Literature Context

For positive integers $\Delta$ and $D$, the **degree-diameter problem** (MSC `05C35`) asks for the largest order $N(\Delta, D)$ of a connected finite simple graph of maximum degree at most $\Delta$ and diameter at most $D$. At diameter $D = 3$, the Moore upper bound is $M(\Delta, 3) = 1 + \Delta + \Delta(\Delta - 1) + \Delta(\Delta - 1)^2$, strengthened by $2$ for $\Delta \ge 3$ via the Hoffman-Singleton (1960) and Bannai-Ito (1981) nonexistence theorems for excess-one graphs ($N(19, 3) \le 6,516$ and $N(20, 3) \le 7,619$).

Constructive lower bounds for $\Delta \in \{19, 20\}$, $D = 3$:

| $(\Delta, D)$ | External Best Lower Bound | Best Known Upper Bound | Lean-Certified Lower Bound | Status |
| :--- | :--- | :--- | :--- | :--- |
| `(19, 3)` | `2,783` (Rajiv, 2026-09-30; Leaps in Bounds) | `6,516` (Bannai-Ito, 1981) | **`2,828`** | **`+45` vertices** over external `2,783` (`+14` over prior repo `2,814`) |
| `(20, 3)` | `4,480` (Leaps in Bounds, 2026-12-17, non-Lean checked construction; previously `2,882`) | `7,619` (Bannai-Ito, 1981) | `2,909` (historical) | Superseded externally by `4,480`; retained as a Lean-certified lower bound |

For `(20, 3)`, the checked (non-Lean) `4,480`-vertex construction submitted to Leaps in Bounds on 2026-12-17 (certificate `degree-diameter-20-3-lower-4480`) supersedes `2,909` and refutes `N(20, 3) ≤ 2,909`; accordingly, `DegreeDiameterOptimality20_3` has been removed while the proved lower-bound theorem `degreeDiameter_20_3_ge_2909` is preserved as a historical Lean-certified result. For `(19, 3)`, `2,828` above improves both this repository's previous `2,814` and the external `2,783` record.

## Main Formalized Results

All definitions are grounded directly on Mathlib's `SimpleGraph (Fin n)` requiring `G.Connected`, `∀ v, G.degree v ≤ Δ`, and `∀ u v, G.edist u v ≤ 3 ∧ G.dist u v ≤ 3` (precluding disconnected `SimpleGraph.dist = 0` junk-value degeneracies), and verified in Lean 4's pure kernel (`decide +kernel`, zero `sorry`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only):

1. **`degreeDiameter_19_3_ge_2828` / `degreeDiameterBound19_3_proved`** (`Statement.lean` / `Solution.lean`, certified by `WitnessDeg19Diam3.lean`):
   $$N(19, 3) \ge 2,828$$
   established by an explicit connected simple graph on `2,828` vertices and `26,500` edges with vertex degrees in `[12, 19]` and exact diameter `3`. The graph extends the previous `2,814`-vertex witness by repeated single-vertex insertions whose neighbour sets are distance-2 dominating sets of degree-slack vertices (found by exact set-cover search) and by 1-into-2 vertex splits whose partitions satisfy all critical-pair distance constraints (found by counterexample-guided exact search); each intermediate graph was re-verified to have maximum degree `19` and diameter `3`.
2. **`degreeDiameter_20_3_ge_2909` / `degreeDiameterBound20_3_proved`** (`Statement.lean` / `Solution.lean`, certified by `WitnessDeg20Diam3.lean`):
   $$N(20, 3) \ge 2,909$$
   established by an explicit connected simple graph on `2,909` vertices and `27,885` edges with vertex degrees in `[12, 20]` and exact diameter `3`.
3. **Certificate Soundness (`degreeDiameterLowerBound_of_twoSlices`)** (`DiameterThreeCertificate.lean`):
   Proves that two pure-kernel adjacency/symmetry/degree slices (`verifyAdjSliceFast`), sequential in-kernel pairwise-coprimality verification of vertex weights (`verifyWeightsFast`), and two diameter-3 pairwise-coprime product-divisibility slices (`verifyDiam3MulSliceFast`) over even-odd binary radix lookup trees (`PTree`) imply `DegreeDiameterLowerBound Δ 3 n`.

## Construction Overview

Starting from algebraic generalized-quadrangle incidence constructions at diameter `3`, the witness graphs are obtained by iteratively combining:
1. **Redundant triangle-edge pruning**: deleting edges $(u, v)$ whose removal preserves $\operatorname{dist}(u, v) \le 2$ and all pairwise distances $\le 3$, liberating degree slack across the graph.
2. **Distance-2 dominating clique insertions**: inserting cliques $K_c$ whose vertices partition a distance-2 dominating set of slack vertices, guaranteeing $\operatorname{dist}(x, w) \le 3$ between every new clique vertex $x$ and every existing vertex $w$.
3. **Surgical false-twin and adjacent 1-into-2 vertex-split expansions**: splitting vertices into linked pairs partitioning the incident neighborhood and connecting both halves to distance-2 covering neighborhoods within the $\Delta$-degree budget.

## Module Map

* `TruthMines/Results/DegreeDiameterBounds/PureKernelCert.lean`: Re-exports the shared zero-Mathlib pure-`Init` radix lookup tree (`PTree`, `ptreeLookupFast`) from `TruthMines/Core/Verification/PureKernelStreamEngine.lean` and the simple-graph adjacency, pairwise-coprime weight, and diameter-`D` product-divisibility slice verifiers (`verifyAdjSliceFast`, `verifyWeightsFast`, `verifyDiam3MulSliceFast`) from `TruthMines/Core/Verification/PureKernelGraphCert.lean`.
* `TruthMines/Results/DegreeDiameterBounds/DiameterThreeCertificate.lean`: Re-exports `IsDegreeDiameterGraph`, `DegreeDiameterLowerBound`, `DegreeDiameterUpperBound`, `degreeDiameterLowerBound_of_twoSlices`, and compatibility aliases from `TruthMines/Core/Verification/DegreeDiameterCertificate.lean`.
* `TruthMines/Results/DegreeDiameterBounds/DataDeg19Diam3.lean`: `nat_lit` adjacency table for the `2,828`-vertex, `26,500`-edge `(19, 3)` graph.
* `TruthMines/Results/DegreeDiameterBounds/WitnessDeg19Diam3.lean`: Pure-kernel certificate slice proofs for `adjDeg19Diam3`.
* `TruthMines/Results/DegreeDiameterBounds/DataDeg20Diam3.lean`: `nat_lit` adjacency table for the `2,909`-vertex, `27,885`-edge `(20, 3)` graph.
* `TruthMines/Results/DegreeDiameterBounds/WitnessDeg20Diam3.lean`: Pure-kernel certificate slice proofs for `adjDeg20Diam3`.
* `TruthMines/Results/DegreeDiameterBounds/Statement.lean` / `Solution.lean`: Claim specifications and proofs for `degreeDiameter_19_3_ge_2828`, `degreeDiameterBound19_3_proved`, `degreeDiameter_20_3_ge_2909`, and `degreeDiameterBound20_3_proved`.
* `TruthMines/Results/DegreeDiameterBounds/Questions.lean`: Open optimality upper-bound declaration `DegreeDiameterOptimality19_3`.

## References

* M. Miller and J. Siran, *"Moore graphs and beyond: A survey of the degree/diameter problem"*, Electronic Journal of Combinatorics, Dynamic Survey `#DS14v2` (2013). https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS14
* E. Bannai and T. Ito, *"Regular graphs with excess one"*, Discrete Mathematics 37 (1981), 147-158.
* K. Lakhotia, L. Monroe, K. Isham, M. Besta, T. Hoefler, and F. Petrini, *"PolarStar: Expanding the Horizon of Diameter-3 Networks"*, SPAA 2024 (`arXiv:2302.07217`). https://arxiv.org/abs/2302.07217
* R. Rajiv, *"New lower bounds for the degree-diameter problem from generalized quadrangles and hexagons"*, Zenodo (2026-09-30). https://doi.org/10.5281/zenodo.23052995
* R. Rajiv, *"New lower bounds for the degree-diameter problem from Cayley graphs of metacyclic groups, slack filling and chart lifts"*, Zenodo (2026-10-30). https://doi.org/10.5281/zenodo.23788455
* Leaps in Bounds Repository, `degree-diameter-19-3` and `degree-diameter-20-3` (accessed 2026-12-22). https://leapsinbounds.org/constants/degree-diameter-19-3/ and https://leapsinbounds.org/constants/degree-diameter-20-3/
