# Six-Vertex Graph Inducibility: Improved Lower Bound for $F_{33}$

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) of a finite-ensemble rational step-graphon lower-bound engine for 6-vertex graph inducibility and a new best-known rational lower bound on the inducibility constant $\lambda_{F_{33}}$ of the open 6-vertex graph $F_{33}$.

## Background and Prior Literature

For finite simple graphs $H$ on $k$ vertices and $G$ on $n$ vertices, let $P(H, G)$ (`inducedCount H G`) denote the number of $k$-element subsets $S \subseteq V(G)$ inducing a subgraph isomorphic to $H$, and let

$$p_{\mathrm{ind}}(H, G) = \frac{P(H, G)}{\binom{n}{k}}, \qquad \lambda_H = \liminf_{n \to \infty} \max_{|V(G)| = n} p_{\mathrm{ind}}(H, G)$$

denote the induced density (`inducedDensity H G`) and inducibility constant (`inducibility H`), introduced by Pippenger and Golumbic (*J. Combin. Theory Ser. B* **19**(3):189–203, 1975).

In *The inducibility of 6-vertex graphs* (`arXiv:2606.00290v4`, Nov 20, 2026), Bodnár, Gao, León, Liu, Pikhurko, and Sun systematically investigated all $78$ complement-equivalence classes $\{F_i, \overline{F_i}\}$ ($0 \le i \le 77$) of 6-vertex graphs, determining $\lambda_{F_i}$ in $39$ classes, stating $12$ conjectures, and tabulating best-known lower bounds and numerical $N = 8$ flag-algebra SDP upper bounds for the remaining $27$ open graphs (Table 3 / `guess_rows.tex`). Very recently, Bo Zhang (*Corrections and improved lower bounds for the inducibility of 6-vertex graphs*, `hexagon:2612.00672v2`, Dec 2026) improved the lower bounds for $23$ of those $27$ open graphs.

For the disconnected 6-vertex graph **$F_{33}$** (`graph33`, vertex set `Fin 6` with edge set $\{01, 02, 04, 05, 12, 15\}$ and isolated vertex $3$, consisting of a 5-vertex connected component $H_5$ plus $K_1$):

| Source | Lower bound on $\lambda_{F_{33}}$ | Numerical $N = 8$ SDP upper bound | Remaining gap |
| --- | --- | --- | --- |
| Bodnár, Gao, León, Liu, Pikhurko, and Sun (`arXiv:2606.00290v4`, Table 3, Nov 2026) | $0.0688329004$ | $0.0759651323$ | $7.1322 \times 10^{-3}$ |
| Bo Zhang (`hexagon:2612.00672v2`, Table 1 & §5.3, Dec 2026; 6-part search template) | $0.0757017270$ | $0.0759651323$ | $2.6341 \times 10^{-4}$ |
| **This package (`graph33_inducibility_lower_bound`, 9-part twin-bipartite unrolled core)** | **$\dfrac{5155751507298798888562965585388193007}{67871664982572168406250000000000000000} \approx 0.0759632390$** | $0.0759651323$ | **$1.8933 \times 10^{-6}$** |

This closes **$99.28\%$** of the remaining gap between Bo Zhang's lower bound and the numerical $N = 8$ flag-algebra SDP upper bound ($139\times$ gap reduction).

## Construction and Proof Architecture

### 1. Finite-Ensemble Rational Step-Graphon Engine (`Proof/GraphonSampling.lean`)

To prove $\lambda_H \ge C$ unconditionally from first principles without measure-theoretic graphon machinery or `native_decide`:

- **Discrete Edge-Sampling Ensemble (`sampleGraph`, `card_sampleGraph_comap_eq`)**: Given integer part weights $a : \mathrm{Fin}\,m \to \mathbb{N}$ with $D = \sum_i a_i > 0$ and a symmetric numerator matrix $p : \mathrm{Fin}\,m \to \mathrm{Fin}\,m \to \mathbb{N}$ with $p_{i,j} \le Q$, we assign vertices of $\mathrm{Fin}\,n$ (`partOf`) so each part $i$ receives at least $\lfloor n / D \rfloor a_i$ vertices and sample over the finite configuration space $\Omega = (\mathrm{UpperPair}\,n \to \mathrm{Fin}\,Q)$ of size $Q^{\binom{n}{2}}$. For each embedding $g : \mathrm{Fin}\,6 \hookrightarrow \mathrm{Fin}\,n$ and target relabeling $H'$, the exact fiber size in $\Omega$ equals $\mathrm{edgeWtNat}(p, Q, H', \mathrm{partOf} \circ g) \cdot Q^{\binom{n}{2} - 15}$.
- **Pigeonhole Realization & Sparse Monotone Orbit Lower Bound (`ensemble_expectation_exists`, `blocks_sum_le_isoOrbitSum`, `graphon_witness_le_inducibility`)**: Double-counting over $g$ and $\omega \in \Omega$, dividing out the $6! = 720$ vertex labelings per 6-subset (`sum_comap_le_inducedCount`), grouping injective embeddings into pairwise-disjoint $S_6$-orbits indexed by monotone part assignments $f : \mathrm{Fin}\,6 \to \mathrm{Fin}\,m$ (`orbitFinset_disjoint`), and passing to the $n \to \infty$ limit proves for any duplicate-free sparse witness table `blocks`:

$$\frac{\mathrm{witnessWeightSum}(a, p, Q, H, \mathrm{blocks})}{D^6 \, Q^{15}} \le \lambda_H.$$

### 2. Nine-Part Witness for $F_{33}$ (`Proof/Witnesses.lean`)

Previous searches missed splitting the non-clique hub neighborhood of $H_5$ into a balanced complete bipartite pair $K_{u, u}$ fully joined to a clique hub part of weight $y$, which in turn connects with fractional density $\alpha \approx 0.5506$ (`60 / 109`) to an independent pendant part of weight $z$ (allowing non-adjacent degree-2 twins $\{2, 5\}$ of $F_{33}$ to occupy the same empty side of $K_{u, u}$ while $\{0, 1\}$ span the clique hub and opposite bipartite side, and $\{4\}$ occupies the fractional pendant part). Unrolling one recursive copy of this 4-part core inside the disjoint isolated part yields the 9-part rational step graphon with:

- Vertex weights $a_{33} = [1877, 1877, 2458, 3054, 138, 138, 181, 225, 52]$ ($D = 10{,}000$),
- Denominator $Q = 109$, with $p_{0,1} = p_{0,2} = p_{1,2} = p_{2,2} = p_{4,5} = p_{4,6} = p_{5,6} = p_{6,6} = 109$, $p_{2,3} = p_{6,7} = 60$, and all other entries $0$,
- `96` monotone part-assignment blocks and `512` permutation entries across `71` distinct permutations in $S_6$, evaluated in the pure Lean 4 kernel via `rfl` and linear-time sortedness certificates.

## Module Map

| File | Role |
| --- | --- |
| `TruthMines/Combinatorics/SixVertexInducibility/Proof/Defs.lean` | `inducedCount`, `inducedDensity`, `maxInducedDensity`, `inducibility`, `inducibilityUpper`, and `graph33` ($F_{33}$) |
| `TruthMines/Combinatorics/SixVertexInducibility/Proof/GraphonSampling.lean` | Finite-ensemble discrete graphon sampling, `S_6`-orbit disjointness, and `graphon_witness_le_inducibility` |
| `TruthMines/Combinatorics/SixVertexInducibility/Proof/Witnesses.lean` | 9-part rational witness `(a33, p33, blocks33)` proving `graph33_inducibility_lower_bound` and `graph33_strictly_improves_prior_bounds` |
| `TruthMines/Combinatorics/SixVertexInducibility/Statement.lean` | Transparent definitions (`inducedCount`, `inducedDensity`, `maxInducedDensity`, `inducibility`, `mkGraph`, `graph33Adj`, `graph33`) and the 2 closed `Claim.*` propositions |
| `TruthMines/Combinatorics/SixVertexInducibility/Theorem.lean` | Public theorems proving both `Claim.*` propositions in 1-to-1 bijection |

## Open Question (Prose Record)

The unproved definition `Graph33InducibilityFlagUpperBoundQuestion` (`inducibilityUpper graph33 ≤ 759651323 / 10000000000`) from the retired `@[open_question]` / `TruthMines.Frontier` workflow was omitted from `Statement.lean` during consolidation into `TruthMines/Results/`.

## Landmark and Verification

Landmark record: [`landmarks/six-vertex-inducibility.json`](../../../landmarks/six-vertex-inducibility.json).

```sh
lake build TruthMines.Combinatorics.SixVertexInducibility.Theorem
python3 tools/verify_lean.py --compiled --require-compiled \
  TruthMines/Combinatorics/SixVertexInducibility/Statement.lean \
  TruthMines/Combinatorics/SixVertexInducibility/Theorem.lean \
  TruthMines/Combinatorics/SixVertexInducibility/Proof/Defs.lean \
  TruthMines/Combinatorics/SixVertexInducibility/Proof/GraphonSampling.lean \
  TruthMines/Combinatorics/SixVertexInducibility/Proof/Witnesses.lean
python3 tools/check_concepts.py
```
