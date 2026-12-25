# Conway's 99-Graph Problem and the 27 Partial-Pair Bound

Conway's 99-graph problem ([Conway, *Five $1,000 Problems*](https://oeis.org/A248380/a248380.pdf)) asks whether there exists a simple graph $G$ on $99$ vertices in which every adjacent vertex pair shares a unique common neighbor ($\lambda = 1$) and every distinct non-adjacent vertex pair shares two common neighbors ($\mu = 2$). Every edge of such a graph lies in a unique triangle ($231$ triangles in total), motivating the study of partitions of $V(G)$ into $33$ pairwise vertex-disjoint triangles. For any $33$-triangle partition $T$, two distinct triangles meet in $0, 1, 2,$ or $3$ edges; an unordered pair of triangles joined by $1$ or $2$ edges is a **partial pair**, and an isolated vertex of the partial-pair graph (meeting every other triangle in $0$ or $3$ edges) is a **pure triangle**.

Yi Yu ([Zenodo 24803909](https://zenodo.org/records/24803909), December 3, 2026) gave an unformalized proof that every $33$-triangle partition of a putative Conway 99-graph has at least $26$ partial pairs. This package establishes the strict improvement **$p \ge 27$ partial pairs** (`TrianglePartition.partialPairCount_ge_27`) and **$p_0 \le 21$ pure triangles** (`TrianglePartition.card_pureTriangles_le_21`), together with foundational local, spectral, and second-neighborhood structure theorems for $G$.

## Main Proved Statements

- **Automatic $14$-regularity, triangle count, and forced second-neighborhood bijection (`Basic.lean`)**:
  Starting from the two local common-neighbor axioms $(\lambda, \mu) = (1, 2)$ on $99$ vertices alone (without assuming regularity), `degree_eq_14` and `isRegularOfDegree_14` prove that $G$ is $14$-regular with $693$ edges (`card_edgeFinset_eq_693`) and $231$ triangles (`card_triangles_eq_231`), satisfies $A^2 = 12 I - A + 2 J$ (`adjMatrix_mul_self_eq`), and admits the symmetric idempotent $-4$-eigenspace projector $P_{-4} = \frac{1}{7}(3 I - A + \frac{1}{9} J)$ of trace $44$ (`neg4Projector_mul_self`, `trace_neg4Projector`). Around any base vertex $v_0$, `card_secondNeighborhood`, `secondNeighborhood_internal_degree`, and `secondNeighborhood_bij_nonBladePairs` formalize the forced $|N_2(v_0)| = 84$ count, induced $12$-regularity on $N_2(v_0)$, and canonical bijection with the $84$ non-blade pairs of $N_1(v_0)$ ([Thakkar–Severini 2026](https://arxiv.org/abs/2608.11211); [Natal–Al-saadi 2026](https://arxiv.org/abs/2610.16266)).
- **Rank-six $\{4; 1, -2\}$ Gram classification and isometric cubic-surface embedding (`CubicSurfaceCert.lean`, `SchlafliEmbedding.lean`)**:
  Classifies all $37$ canonical positive-definite $\{4; 1, -2\}$ Gram classes in dimensions $1 \le d \le 6$ ($1, 2, 3, 6, 10, 15$ classes) and all $450$ one-vertex extensions via pure kernel `decide` certificates (with explicit integer Schur witnesses for non-positive-definite extensions). Proves `pure_gram_card_le_15_of_rank_le_5` ($|I_0| \le 15$ when $\dim \le 5$) and `pure_gram_embeds_in_cubicSurface`: every graph $H_0$ whose $\{4; 1, -2\}$ Gram matrix factors in dimension $\le 6$ embeds as an induced subgraph into the $27$-line cubic-surface intersection graph $\Sigma = \operatorname{srg}(27, 10, 1, 5)$ (complement of the Schläfli graph).
- **Minimum non-binary weight obstruction on $\operatorname{range}(I_{27} + J_{27} - A_\Sigma)$ (`PureTriangleObstruction.lean`)**:
  Proves `cubicKMatrix_range_small_bad`: every vector $y \in \operatorname{range}(K_\Sigma)$ ($K_\Sigma = I_{27} + J_{27} - A_\Sigma$, $\operatorname{rank} K_\Sigma = 7$) with at most $5$ coordinates outside $\{0, 1\}$ equals $0$, $\mathbf{1}$, $K_\Sigma e_{w_0}$, or $\mathbf{1} - K_\Sigma e_{w_0}$ (so $|\operatorname{bad}(y)| \notin \{2, 3, 4, 5\}$). Restricting $A_\Sigma^2 = 5 I + 5 J - 4 A_\Sigma$ along any induced embedding $f : I_0 \hookrightarrow \operatorname{Fin} 27$ with $A_0^2 + C_0 C_0^\top = 6 I + 6 J - 5 A_0$ ($C_0 \in \{0, 1\}^{I_0 \times S}$) yields `pure_binary_factorization_card_le_21` ($|I_0| \le 21$).
- **27 partial pairs in any $33$-triangle partition (`TrianglePartition.lean`, `Solution.lean`)**:
  Establishes the positive-semidefinite identity $108 I + 54 J - 3 B_0 - B_0^2 = 3 W^\top W$ of trace $4 p$ (`deviationGramMatrix_eq_three_smul`, `trace_deviationGramMatrix`), bounds $\dim \ker(12 I + B_0) \le 6$ via $\operatorname{trace}(\frac{1}{3} U^\top P_{-4} U) = \frac{44}{7} < 7$ (`finrank_neg12Eigenspace_le_6`), deduces $p_0 \le 21$ pure triangles and $s \ge 12$ active triangles (`card_pureTriangles_le_21`, `card_activeTriangles_ge_12`), and combines a rational trace-concavity bound ($\frac{940}{9} > 104$) with a Perron–Frobenius-free excess-degree bound ($30 < h(h - 1) \le 2p - 2s + 2$) to prove `partialPairCount_ge_27` ($27 \le p$).

## Module Structure

- `Basic.lean` — `IsConway99Graph`, automatic $14$-regularity, $693$ edges, $231$ triangles, $-4$-projector of trace $44$, and forced $12$-regular $84$-vertex second neighborhood.
- `CubicSurfaceCert.lean` — Pure kernel `decide` certificates for $\Sigma = \operatorname{srg}(27, 10, 1, 5)$, $5$-blade windmills, $d \le 6$ canonical $\{4; 1, -2\}$ Gram classes, and binary interpolation on $K_\Sigma$.
- `SchlafliEmbedding.lean` — Real Gram factorization bridge, `pure_gram_card_le_15_of_rank_le_5`, and `pure_gram_embeds_in_cubicSurface`.
- `PureTriangleObstruction.lean` — Minimum non-binary weight classification `cubicKMatrix_range_small_bad` and `pure_binary_factorization_card_le_21`.
- `TrianglePartition.lean` — `TrianglePartition`, `interEdgeCount`, `partialPairGraph`, `partialPairCount`, `card_pureTriangles_le_21`, and `partialPairCount_ge_27`.
- `Statement.lean` — Core definitions (`IsConway99Graph`, `onesMatrix`, `secondNeighborhood`, `nonBladePairs`, `cubicSurfaceLinesGraph`, `pureGramMatrix`, `TrianglePartition`, `partialPairGraph`, `partialPairCount`, `pureTriangles`, `activeTriangles`) and headline claims.
- `Solution.lean` — Exported settlement theorems (`conway99TrianglePartitionPartialPairs_proved`, `conway99PureTriangleCubicSurfaceObstruction_proved`, `conway99LocalAndSecondNeighborhoodStructure_proved`).


## Verification

From the repository root:

```bash
lake build TruthMines.Results.Conway99Graph.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/Conway99Graph/*.lean
```
