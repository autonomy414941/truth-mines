# Total coloring with prescribed base colors and one-factorizations of independent blowups

For a finite simple graph $G = (V, E)$ and positive vertex multiplicities $b : V \to \mathbb{N}$, the independent blowup $G[b]$ (`indepBlowup G b`) replaces each vertex $v$ by an independent set of size $b_v$ and each edge $uv$ by a complete bipartite block $K_{b_u, b_v}$, with weighted degree $d_v = \sum_{u \sim v} b_u$ and $D = \max_v d_v$. When $b_v = t$ is constant we write $G(t)$ (`uniformBlowup G t`). This package gives a self-contained Lean 4 formalization of the bipartite-multigraph transfer and balanced-detachment machinery, Theorem 1 (even multiplicities and unconditional Behzad–Vizing total coloring of double graphs), Theorem 2 (sharp regular threshold), both open questions at the end of M. Truszczyński (*Demonstratio Math.* 16 (1983), p. 759), and the irregular connected extension. See [`experiments/total-coloring-independent-blowups`](../../experiments/total-coloring-independent-blowups/README.md).

- `Defs.lean` defines `indepBlowup`, `uniformBlowup`, `maxWeightedDeg`, `HasBlockListEdgeColoring`, `IsProperTotalColoring`, `HasPrescribedBaseTotalExtension`, `IsPerfectMatching`, and `HasOneFactorization`, together with greedy base precoloring completion, `hasOneFactorization_iff_exists_properEdgeColoring`, and the odd-shore cut bound `le_cut_of_hasOneFactorization_odd_shore`.
- [`Core/Combinatorics/BipartiteListColoring.lean`](../Core/Combinatorics/BipartiteListColoring.lean) proves König's bipartite multigraph edge-coloring theorem (`konig_bipartite_edge_coloring`), Gale–Shapley stable matching on parallel-edge contracts (`exists_stable_matching`), and Galvin's 1995 bipartite multigraph list-chromatic index theorem (`galvin_bipartite_list_edge_coloring`).
- `BalancedDetachment.lean` formalizes slot-balanced bipartite transfer and iterative Bahmanian–Rodger balanced detachment (`hasBlockListEdgeColoring_of_arcWeights`), proving Theorem 1 (`even_multiplicities_hasBlockListEdgeColoring`, `even_multiplicities_hasPrescribedBaseTotalExtension`), partial precoloring extension (`even_multiplicities_partial_precoloring_total_extension`), the unconditional Behzad–Vizing bound for double graphs (`doubleGraph_behzadVizing_totalColorable`), and sharpness of $D + 2$ on $K_2(t) = K_{t,t}$ (`not_isTotalColorable_completeBipartite_succ`).
- `OrientationsAndRegularArcs.lean` proves existence of $\pm 1$-balanced orientations (`exists_balanced_orientation`), directed Euler circuits (`exists_directed_euler_circuit`), parity-flipped $\pm 2$ orientations (`exists_eulerian_and_pm_two_orientations`), and half-integral Euler rounding for odd-multiplicity regular blowups (`odd_multiplicity_regular_hasBlockListEdgeColoring`).
- `RegularThreshold.lean` constructs the unified two-lobe counterexample family `twoLobeGraph`, proves Theorem 2 (`regular_blowup_threshold_iff`), settles both questions of Truszczyński (`cubic_uniformBlowup_hasOneFactorization` and `truszczynski_five_regular_three_blowup_counterexample`), and extends the positive threshold to all connected irregular graphs via iterative deficiency doubling (`irregular_connected_blowup_hasBlockListEdgeColoring`).
- `Questions.lean` registers `#frontier` declarations for Theorem 1, Theorem 2, both Truszczyński questions, and the irregular connected extension.

Run checks from the repository root.

```sh
lake build TruthMines.TotalColoringIndependentBlowups.Questions
python3 tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json \
  TruthMines/TotalColoringIndependentBlowups/*.lean TruthMines/Core/Combinatorics/BipartiteListColoring.lean \
  TruthMines/Core/LinearAlgebra/RegularMatrixDecomposition.lean
```
