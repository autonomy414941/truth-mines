# Fractional Chromatic Bound $\chi_f(G) \le 7/2$ for Planar Unit-Distance Graphs of Order $\le 11$

For a finite simple graph $G = (V, E)$, a **unit-distance embedding** in the Euclidean plane $\mathbb{R} \times \mathbb{R}$ is a map $p : V \to \mathbb{R} \times \mathbb{R}$ such that $\|p(u) - p(v)\|_2^2 = 1$ whenever $u \sim_G v$. Let $n^*$ denote the minimum number of vertices of a finite planar unit-distance graph whose fractional chromatic number strictly exceeds $7/2$ (the fractional chromatic number of the Moser spindle, which has $7$ vertices and $\chi_f = 7/2$).

Daniel W. Cranston and Landon Rabern, *The Fractional Chromatic Number of the Plane*, *Combinatorica* 37(5), 837–861 (2017) ([`10.1007/s00493-016-3380-3`](https://doi.org/10.1007/s00493-016-3380-3), [`arXiv:1501.01647`](https://arxiv.org/abs/1501.01647)) established the planar fractional Hadwiger–Nelson lower bound using finite unit-distance subgraphs exceeding $7/2$. In [`mathdiscoveries/hadwiger-nelson-fractional`](https://github.com/mathdiscoveries/hadwiger-nelson-fractional) ([`10.5281/zenodo.24908807`](https://doi.org/10.5281/zenodo.24908807), December 2026), Tyler B. Hughes formalized a $23$-vertex planar unit-distance witness (`G23Spec`) with $\chi_f = 25/7 > 7/2$ and proved in Lean 4 that every planar unit-distance graph on $|V| \le 9$ vertices satisfies $\chi_f(G) \le 7/2$, narrowing the minimum order to $10 \le n^* \le 23$ and posing the improvement of both bounds as an open challenge.

This directory provides a sorry-free, `native_decide`-free, standard-axiom Lean 4 proof that **every planar unit-distance graph on $|V| \le 11$ vertices admits a $(7:2)$-coloring** (an assignment of $2$-element subsets of $\mathrm{Fin}\,7$ disjoint across every edge) and hence a valid fractional coloring of total weight $7/2$, advancing the machine-checked lower bound from **$n^* \ge 10$ to $n^* \ge 12$** ($12 \le n^* \le 23$).

## Modules

- `TruthMines/Results/PlanarUnitDistanceFractionalBound/Defs.lean`: Core benchmark-compatible definitions (`sqDist`, `IsUnitDistanceEmbedding`, `IsInducedUnitDistanceEmbedding`, `IsIndepSet`, `FractionalColoring`, `HasSevenTwoColoring`), conversion from $(7:2)$-coloring to fractional weight $7/2$ (`exists_fractionalColoring_seven_halves_of_hasSevenTwoColoring`), degree-$\le 2$ vertex deletion/extension (`hasSevenTwoColoring_of_degree_le_two`), odd-order $3$-regular handshaking exclusion (`not_three_regular_bounds_of_odd`), and maximum-degree star relabeling onto `Fin (n + 1)` (`exists_max_degree_star_equiv`).
- `TruthMines/Results/PlanarUnitDistanceFractionalBound/ForbiddenSubgraphs.lean`: Purely polynomial/quadratic rigidity proofs in $\mathbb{R} \times \mathbb{R}$ (zero trigonometry and zero `Real.sqrt`) excluding nine planar unit-distance obstructions:
  - $K_4$ (`udg_k4_free`) and $K_{2,3}$ (`udg_k23_free`),
  - the $6$-vertex antipodal path-cap $A_6 = W_5 - \text{spoke}$ (`udg_antipodalPathCap_free`, with $W_5$-freeness `udg_w5_free` as an immediate corollary),
  - the $7$-vertex extended rhombus cap $C_7$ (`udg_extendedRhombusCap_free`),
  - the $8$-vertex $P_7$-wheel (`udg_p7Wheel_free`) and opposite-rhombus chord graph $B_8$ (`udg_oppositeRhombusChord_free`),
  - the $10$-vertex triple-diamond tip clique $T_{10}$ (`udg_tripleDiamondTip_free`),
  - the $11$-vertex step-$\{1,2\}$ circulant $C_{11}(1,2)$ (`udg_circulant11_1_2_free`, proved via $11$-step diamond-shift telescoping $11(v_2 - v_0) = 0$), and
  - the $11$-vertex double-diamond bridge graph $D_{11}$ (`udg_doubleDiamondBridge_free`),
  together with non-neighbor isolation exclusion (`nonneighbor_exists_adj_gt`).
- `TruthMines/Results/PlanarUnitDistanceFractionalBound/CertEngine.lean`: Pure-kernel single-word bytecode certificate checker (`CodeBlock`, `execInst`, `checkBlock`) using strict `Nat` evaluation (`withStrictNat`), disjoint bitmask addition (`matchesMasks_add_disjoint`), and balanced binary instruction trees, with complete soundness theorems (`execInst_sound`, `checkBlock_sound`, `starValidUDG_colorable_of_direct`, `starValidUDG_colorable_of_staged_factored_add`).
- `TruthMines/Results/PlanarUnitDistanceFractionalBound/SmallOrderLowCert.lean`, `Order10LowDegCert.lean`, and `Order10HighDegCert.lean`: Pure-kernel (`Eq.refl true`) certificates covering all star-normalized cases for $4 \le |V| \le 9$ and $|V| = 10$.
- `TruthMines/Results/PlanarUnitDistanceFractionalBound/Order11Deg4Path4Cert.lean`, `Order11Deg4Path3Cert.lean`, `Order11Deg4MatchingSlice1Cert.lean`, `Order11Deg4MatchingSlice2Cert.lean`, and `Order11Deg4SingleEdgeCert.lean`: Pure-kernel certificates for $|V| = 11$, maximum degree $d = 4$, factored across the five canonical $\{C_3, C_4, K_{1,3}\}$-free neighborhood graphs on $N(0)$ and the $53$ canonical non-neighbor subgraphs on $R$.
- `TruthMines/Results/PlanarUnitDistanceFractionalBound/Order11Deg5MatchingSlice1Cert.lean`, `Order11Deg5MatchingSlice2Cert.lean`, `Order11Deg5Path5Cert.lean`, `Order11Deg5Path4Cert.lean`, `Order11Deg5Path3SingleEdgeCert.lean`, `Order11Deg5Path3EdgeSlice1Cert.lean`, and `Order11Deg5SynthesisCert.lean`: Pure-kernel certificates for $|V| = 11$, maximum degree $d = 5$, factored across the seven canonical $\{C_3, C_4, C_5, K_{1,3}\}$-free neighborhood graphs on $N(0)$ and the $15$ canonical non-neighbor subgraphs on $R$.
- `TruthMines/Results/PlanarUnitDistanceFractionalBound/Order11Deg6Slice1Cert.lean`, `Order11Deg6Slice2Cert.lean`, and `Order11HighDegCert.lean`: Pure-kernel certificates for $|V| = 11$, maximum degrees $d = 6$ and $d \in \{7, 8, 9, 10\}$.
- `TruthMines/Results/PlanarUnitDistanceFractionalBound/Main.lean`: Strong induction over $|V| \le 11$ establishing `planar_udg_hasSevenTwoColoring_of_card_le_11`, `planar_udg_chi_f_le_seven_halves_of_card_le_11`, and `induced_planar_udg_chi_f_le_seven_halves_of_card_le_11`.
- `TruthMines/Results/PlanarUnitDistanceFractionalBound/Questions.lean`: Open frontier questions for $|V| = 12$ and $n^* < 23$ (the settled $|V| \le 11$ theorems live in `Statement.lean` and `Solution.lean`).

## Proof architecture

1. **Degree and parity reduction (`Defs.lean`, `Main.lean`)**: In any $(7:2)$-coloring, a vertex $v_0$ of degree $\le 2$ sees at most $4$ of the $7$ colors among its neighbors, leaving at least $\binom{3}{2} = 3$ disjoint color pairs to extend any coloring of $G - v_0$. By strong induction on $|V| \le 11$, this reduces to graphs of minimum degree $\delta(G) \ge 3$. When $\Delta(G) = 3$ and $|V|$ is odd, $3|V| \le \sum_v \deg(v) \le 3|V|$ violates handshaking parity (`not_three_regular_bounds_of_odd`).
2. **Star-root canonicalization and $(S_d \times S_r)$ factoring (`Defs.lean`, `CertEngine.lean`)**: Choosing a maximum-degree vertex $0$ ($\deg(0) = d \in [3, |V|-1]$) partitions $V = \{0\} \sqcup N(0) \sqcup R$ ($|N(0)| = d$, $|R| = |V| - 1 - d$). Because $0$ is adjacent to every vertex of $N(0)$, $K_4$-, $K_{2,3}$-, and $A_6$-freeness force $G[N(0)]$ to have maximum degree $\le 2$ and girth $\ge 6$ (at most $22$ canonical isomorphism classes for $d \le 8$). Prefix-staged $S_d$ and $S_r$ canonical reductions (`CANON`) factor the search onto canonical $(G[N(0)], G[R])$ pairs before resolving cross-edges between $N(0)$ and $R$.
3. **Algebraic forbidden-subgraph elimination (`ForbiddenSubgraphs.lean`)**: At orders $10$ and $11$, two notable abstract $\{K_4, K_{2,3}, W_5\}$-free graphs have fractional chromatic number $> 7/2$ ($\alpha(G) = 3$ on $11$ vertices gives $\chi_f(G) \ge 11/3 > 7/2$): the step-$\{1,2\}$ circulant $C_{11}(1,2)$ and the double-diamond bridge graph $D_{11}$. Neither embeds as a unit-distance graph in $\mathbb{R}^2$: for $C_{11}(1,2)$, eleven consecutive diamond shifts telescope via $v_{i+2} - v_i = v_{i+3} - v_{i+1}$ to $11(v_2 - v_0) = 0$, contradicting $\|v_2 - v_0\|_2^2 = 1$; for $D_{11}$, orthogonal Parseval decomposition of the two bridge tips against the central $P_4$-fan forces contradictory squared distances.

## Reproduce

```sh
lake build TruthMines.Results.PlanarUnitDistanceFractionalBound.Solution
lake build TruthMines.Results.PlanarUnitDistanceFractionalBound.Questions
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/PlanarUnitDistanceFractionalBound/Statement.lean TruthMines/Results/PlanarUnitDistanceFractionalBound/Solution.lean
python3 -E -B tools/check_submission.py --diff main
```
