# Vizing's Edge-Critical Graph Conjectures

Pure-kernel Lean 4 formalization of Vizing's fan and Kempe-chain theory, discharging bounds,
machine-checked VAL obstructions, Meredith $K_{\Delta, \Delta - 1}$ criticality invariance, and
Steffen's non-weakening $(1 / 2 + \varepsilon)$ equivalence reduction for **Vizing's Independence
Number Conjecture (1965)** ($\alpha(G) \le |V(G)| / 2$) and **Vizing's Average Degree Conjecture
(1968)** ($\bar{d}(G) \ge \Delta - 1 + 3 / |V(G)|$) on edge-$\Delta$-critical simple graphs.

## Modules

| Module | Contents |
| --- | --- |
| `VizingAdjacencyLemma.lean` | Proper `Fin k`-edge-colorings and `G.edgeSet` equivalence (`isEdgeColorable_iff_edgeSetColoring`), two-color Kempe chains and component endpoint uniqueness (`not_kempeReachable_both_of_missing`, `kempeSwap`), Vizing fan shifting, **Vizing's Adjacency Lemma (1965)** (`vizing_adjacency_lemma`), and **Vizing's Edge-Coloring Theorem (1964)** (`vizing_edge_coloring_theorem`, $\chi'(G) \le \Delta(G) + 1$). |
| `DischargingAndObstructions.lean` | Woodall's rational quadratic VAL discharging lower bound $\bar{d}(G) \ge \min_{2 \le d \le \Delta} \frac{d(\Delta + d - 1)}{2 d - 1}$ (`val_average_degree_lower_bound`, `edgeCritical_average_degree_lower_bound`); König non-bipartite internal-edge lemma (`edgeCritical_exists_adj_in_compl`) and VAL harmonic-degree double sum (`val_harmonic_indep_sum_le`) yielding the fixed-$\Delta$ threshold $\alpha(G)/|V(G)| < \rho(\Delta) := \max_{2 \le d < \Delta} \frac{2 d \Delta + d - d^2 - \Delta}{3 d \Delta + d - d^2 - \Delta} < \frac{2}{3}$ (`edgeCritical_indep_ratio_lt`, including $13 |I| < 7 |V|$ at $\Delta = 3$, $9 |I| < 5 |V|$ at $\Delta = 4$, and Woodall's $5 |I| < 3 |V|$ from VAL and non-bipartiteness alone for all $3 \le \Delta \le 12$); Woodall's 2007 $\frac{2}{3}(\Delta + 2)$ VAL obstruction family (`woodallBarrierGraph_violates_vizing_average_degree`, $\Delta \ge 7$); and a matching triangle-containing non-bipartite VAL obstruction family achieving $\rho(\Delta) - \varepsilon$ for every $\Delta \ge 3$ and $2 \le d < \Delta$ (`exists_satisfiesVAL_triangle_indep_ratio_gt`, exceeding $1/2$ for all $\Delta \ge 3$ and exceeding $3/5$ for all $\Delta \ge 13$). |
| `MeredithEquivalenceReduction.lean` | Unconditional $\Delta = 2$ resolution (`edgeCritical_deg_two_indep_lt`, $2 |I| < |V|$); Meredith's 1973 $K_{\Delta, \Delta - 1}$ vertex replacement (`meredithGraph`) and Grünewald–Steffen's 1999 edge-criticality invariance theorem (`meredithGraph_isEdgeColorable_iff`, `meredithGraph_isEdgeCritical_iff`); Steffen's half-order independence invariance (`meredithGraph_half_indep_iff`); and a sharpened formalization of Steffen's 2018/2019 $(1 / 2 + \varepsilon)$ equivalence theorem (`vizingIndependenceAtDegree_iff_almostHalf`, `vizingIndependenceConjecture_iff_almostHalf`) showing that for every $\varepsilon > 0$, Vizing's Independence Conjecture is logically equivalent to its restriction to edge-$\Delta$-critical simple graphs ($\Delta \ge 3$) of minimum degree $\ge \Delta - 1$ that simultaneously satisfy Vizing's Average Degree Conjecture, have average degree $> \Delta - \varepsilon$, and already have independence ratio $< 1/2 + \varepsilon$. |
| `Questions.lean` | `#frontier` registration of Vizing's open conjectures (`VizingIndependenceConjecture`, `VizingAverageDegreeConjecture`), the settled VAL obstruction/threshold theorems (`WoodallAverageDegreeVALObstruction`, `SharpNonBipartiteIndependenceVALThreshold`), and the settled sharpened Steffen equivalence reduction (`SteffenAlmostHalfIndependenceEquivalence`). |

## Prior Work Attribution

* Foundational edge-coloring and discharging theorems formalized here are due to Vizing (1964, 1965, 1968), Brinkmann–Choudum–Grünewald–Steffen (2000, $< 2/3$), and Woodall (2007, 2008, 2011; rational quadratic VAL discharging bound and the $\frac{2}{3}(\Delta + 2)$ VAL average-degree barrier).
* The $K_{\Delta, \Delta - 1}$ vertex-replacement graph is due to Meredith (1973); its edge-$\Delta$-criticality invariance (`meredithGraph_isEdgeCritical_iff`) is Theorem 2.1 of Grünewald and Steffen (1999); and the $(1/2 + \varepsilon)$ equivalence reduction (`vizingIndependenceConjecture_iff_almostHalf`) formalizes Theorem 2.12 of Steffen (2018; `arXiv:1609.00808v2`, 2019), simplified by iterating Meredith extensions directly at maximum-degree vertices so that $|\{u : \deg u = \Delta - 1\}|$ remains invariant and the equivalent subclass simultaneously satisfies average degree $> \Delta - \varepsilon$ and Vizing's Average Degree Conjecture.
* Our sharp fixed-$\Delta$ non-bipartite VAL transition analysis (`edgeCritical_indep_ratio_lt` paired with the triangle-containing barrier family `valIndepBarrierGraph` in `DischargingAndObstructions.lean`) pinpoints $\Delta = 12 \to 13$ as the exact cutoff where Vizing's Adjacency Lemma plus non-bipartiteness ceases to imply Woodall's $3/5$ bound ($79/131 > 3/5$ at $\Delta = 13, d = 4$).

## References

* V. G. Vizing, *On an estimate of the chromatic class of a p-graph*, Diskret. Analiz **3** (1964), 25–30.
* V. G. Vizing, *Critical graphs with a given chromatic class*, Diskret. Analiz **5** (1965), 9–17.
* V. G. Vizing, *The chromatic class of a multigraph*, Kibernetika (Kiev) **1965**, No. 3 (1965), 29–39.
* V. G. Vizing, *Some unsolved problems in graph theory*, Uspekhi Mat. Nauk **23** (1968), 117–134.
* G. H. J. Meredith, *Regular $n$-valent $n$-connected nonHamiltonian non-$n$-edge-colorable graphs*, J. Combin. Theory Ser. B **14** (1973), 55–60.
* S. Grünewald and E. Steffen, *Chromatic-index-critical graphs of even order*, J. Graph Theory **30**(1) (1999), 27–36.
* G. Brinkmann, S. A. Choudum, S. Grünewald, and E. Steffen, *Bounds for the independence number of critical graphs*, Bull. London Math. Soc. **32** (2000), 137–140.
* D. R. Woodall, *The average degree of an edge-chromatic critical graph II*, J. Graph Theory **56** (2007), 194–218.
* D. R. Woodall, *The average degree of an edge-chromatic critical graph*, Discrete Math. **308** (2008), 803–819.
* D. R. Woodall, *The independence number of an edge-chromatic critical graph*, J. Graph Theory **66** (2011), 98–103.
* E. Steffen, *Approximating Vizing's independence number conjecture*, Australas. J. Combin. **71**(1) (2018), 153–160 (`arXiv:1609.00808v2`, 2019).
