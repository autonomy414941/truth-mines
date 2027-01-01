# Hypercube `C₁₀` Edge Turán Density (`π_□(C₁₀) ≤ 566231 / 2097152 < 27 / 100 < 1 / 3 ≤ π_□(C₆)`)

This package contains a pure-kernel Lean 4 formalization establishing a new upper bound on the edge
Turán density of the `10`-cycle `C₁₀` in the `n`-dimensional hypercube `Qₙ`, together with Conder's
`C₆`-free lower bound `π_□(C₆) ≥ 1 / 3`, negatively settling Marko Pejić's open question on whether
`π_□(C₁₀) = π_□(C₆)` ([`arXiv:2608.12237`](https://arxiv.org/abs/2608.12237), Section 4).

## Main Formalized Results

For every `n ≥ 4` and every `C₁₀`-free subgraph `G ≤ Qₙ`:

$$\operatorname{edgeDensity}(G) \le \frac{566{,}231}{2{,}097{,}152} + \frac{486{,}807{,}195\,n}{8{,}192\,(n-1)(n-2)} + \frac{162{,}269{,}065}{32{,}768\,(n-3)} + \frac{3{,}900{,}509}{65{,}536\,(n-2)} + \frac{1{,}122{,}558}{65{,}536\,(n-3)} \le \frac{566{,}231}{2{,}097{,}152} + \frac{123{,}879}{n - 3}.$$

In particular (`Main.lean`, `Questions.lean`):
* `conder_c6_lower_bound` (`ConderLowerBound.lean`): for every `n ≥ 1`, explicit 3-coloring construction on `E(Qₙ)` yielding a `C₆`-free subgraph of edge density `≥ 1 / 3`, so `1 / 3 ≤ hypercubeTuranDensity (@IsC6Free)`.
* `hypercube_c10_edge_density_lt_third`: for every `n ≥ 1,955,987` and every `C₁₀`-free `G ≤ Qₙ`, `edgeDensity G < 1 / 3`.
* `hypercube_c10_edge_density_lt_27_percent`: for every `n ≥ 6,494,827,315,204` and every `C₁₀`-free `G ≤ Qₙ`, `edgeDensity G < 27 / 100 = 0.27`.
* `hypercube_c10_asymptotic_exact_bound`: for every `ε > 0`, uniform dimension cutoff `N` such that every `C₁₀`-free `G ≤ Qₙ` (`n ≥ N`) satisfies `edgeDensity G < 566231 / 2097152 + ε`.
* `hypercubeTuranDensity_c10_le`: `hypercubeTuranDensity (@IsC10Free) ≤ 566231 / 2097152 ≈ 0.2699999809 < 27 / 100`.
* `pejic_c10_lt_c6_turan_density` and `pejicHypercubeC10EqualsC6Question_disproved`: `π_□(C₁₀) < π_□(C₆)`, disproving `π_□(C₁₀) = π_□(C₆)`.

## Background and Primary References

* Marston Conder (1993), *Hexagon-free subgraphs of hypercubes*, *J. Graph Theory* 17(4), 477–479 ([DOI](https://doi.org/10.1002/jgt.3190170405)): `π_□(C₆) ≥ 1 / 3`.
* Maria Axenovich and Ryan R. Martin (2006), *A note on short cycles in a hypercube*, *Discrete Math.* 306(18), 2212–2218: early `C₁₀` upper bounds (`1 / √2 ≈ 0.7071`).
* Alexandr Grebennikov and João Pedro Marciano (2025), *`C₁₀` has positive Turán density in the hypercube*, *J. Graph Theory* 109(1), 31–34 ([`arXiv:2402.19409`](https://arxiv.org/abs/2402.19409)): proved `π_□(C₁₀) > 0`.
* Marko Pejić (Aug 2026), *On the Turán Density of `C₁₀` in the Hypercube*, [`arXiv:2608.12237v2`](https://arxiv.org/abs/2608.12237): proved `1 / 12 ≤ π_□(C₁₀) ≤ 0.3755` via `Q₃` flag algebras and asked in Section 4 whether `π_□(C₁₀) = π_□(C₆)`.

## Proof Architecture

1. **Conder's 3-coloring lower bound (`ConderLowerBound.lean`)**: Formalizes Conder's explicit edge 3-coloring of `Qₙ` via prefix parity mod 3, proves monochromatic `C₆`-freeness by three-axis walk transition analysis over `ℤMod 3`, and extracts the densest color class (`≥ 1 / 3`) for all `n ≥ 1`.
2. **Two-tier zero-density subcube obstructions (`ZeroDensity.lean`)**:
   * *`P₅`-dirty `Q₃` subcubes*: any `Q₃` subcube containing a 5-edge path between adjacent hypercube vertices (`≥ 5` edges on one of its 16 `C₆` cycles) cannot share an endpoint edge with a direction-disjoint active pair without forming a `C₁₀`, bounding `(dirtyOrientedQ3 G).card ≤ 12 n² 2ⁿ` (`O(1/n)` density).
   * *`B₅`-dirty `Q₄` subcubes*: any `Q₄` subcube containing a 5-edge bridge path stepping out along an axis `j`, traversing the complementary `Q₃`, and returning along `j` uniquely determines the external bridge direction on that `Q₃`-antipodal pair in a `C₁₀`-free graph, bounding `(b5DirtyOrientedQ4 G).card ≤ 32 n(n-1)(n-2) 2^{n-3}` (`O(1/(n-3))` density).
3. **Pure-kernel `Q₄` Kronecker SDP and 14 graph-invariant shards (`Core.lean`, `CertData.lean`, `CertU2Check.lean`, `CertTablesCheck.lean`, `FastEval.lean`, `CertMath.lean`, `Shard*.lean`)**:
   * Evaluates an integer test function scaled by `S² = 65536` (`DENOM = 96 · 65536 = 6,291,456`, `TARGET_NUM = 1,698,693`) combining a rank-4 `Q₁ → Q₂` block (`D₁ = 3,900,509`) and a rank-7 `Q₂ → Q₃` block across all 6 `Q₂` isomorphism classes (`765` clean extension rows, `D₂ = 1,122,558`), verified via `TruthMines.Core.Verification.KroneckerPacking`.
   * Across all `1,969` `P₅`-clean `Q₃` subgraphs (`80` `Aut(Q₃)` orbits: `24` pruned immediately by `8 · ub ≤ 1,698,693`, `56` surviving canonical roots), verifies every `B₅`-free clean `Q₄` assembly via `decide +kernel` using depth-4 unpacked `OctArray` tables, a pure-GMP `B₅` trie, and 2D `(XMin, XMax)` face bucketing.
4. **`Aut(Q₄)` invariance, soundness, and `Qₙ` averaging (`Geometry.lean`, `Sound.lean`, `Averaging.lean`, `Main.lean`, `Questions.lean`)**: Establishes full `Aut(Q₄)` symmetry, adds penalty `G_DIRTY = 486,807,195` on dirty subcubes, averages over all `OrientedSubcube 4 n`, and derives the `Filter.limsup` separation `π_□(C₁₀) < π_□(C₆)`.


### Shared implementation

The graph, oriented-subcube, mask/automorphism geometry and incidence/Gram
averaging proofs now import [Core/Combinatorics/Hypercube](../../Core/Combinatorics/Hypercube/README.md).
The exact zero-Mathlib packing and mask/table checks and their soundness are
in [Core/Verification](../../Core/Verification/KroneckerPacking.lean).
All numerical certificate data, cycle-specific pruning and density
estimates remain here; the headline Statement and Solution are unchanged.
