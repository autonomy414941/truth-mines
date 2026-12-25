# Sub-Two-Thirds Path Decomposition Bounds for Regular and Bounded-Ratio Graphs

This directory unconditionally formalizes uniform sub-$\frac{2}{3}n$ edge-disjoint path
decomposition upper bounds toward **Gallai's Path Decomposition Conjecture** (Erdős problem #583),
breaking the universal Dean–Kouider (2000) / Yan (1998) barrier $p(G) \le \lfloor 2n/3 \rfloor$:

1. **Uniform-in-$d$ Regular Bound (`gallai_regular_path_bound`, `gallai_regular_path_bound_rat`):**
   Every $d$-regular finite simple graph $G$ on $n$ vertices with $d \ge 4$ (even or odd,
   connected or disconnected) satisfies
   $$p(G) \le \left(\frac{2}{3} - \frac{1}{3456}\right) n = \frac{2303}{3456}\,n.$$
   The connected version (`gallai_connected_regular_path_bound`) covers every degree $d \ge 0$
   whenever $n \ge 4$. (At $d = 2$, $K_3$ and disjoint unions $m K_3$ attain $p(G) = 2n/3$, so
   excluding $d = 2$ is necessary for general regular graphs — note $d \in \{0, 1, 3\}$ also satisfy
   the bound — and $n \ge 4$ is necessary for the additive-free connected regular bound.) For small
   even degrees, the packing branch gives explicit bounds
   $p(G) \le \frac{24}{37} n$ for $d = 6$ (`gallai_six_regular_path_bound`) and
   $p(G) \le \frac{127}{195} n$ for $d = 8$ (`gallai_eight_regular_path_bound`).

2. **Connected Bounded-Ratio Bound (`gallai_connected_bounded_ratio_path_bound`):**
   For every rational $K \ge 1$ and every connected finite simple graph $G$ on $n \ge 4$ vertices
   satisfying $\Delta(G) \le K \cdot \bar{d}(G)$ (equivalently $\Delta(G) \cdot n \le 2 K |E(G)|$),
   $$p(G) \le \left(\frac{2}{3} - \frac{1}{120000 K^2}\right) n + 1.$$
   In particular, every connected graph with bounded maximum degree $\Delta(G) \le \Delta_0$
   ($\Delta_0 \ge 1$, $n \ge 4$) satisfies $p(G) \le (2/3 - 1/(120000 \Delta_0^2)) n + 1$
   (`gallai_connected_bounded_maxDegree_path_bound`).

3. **Self-Contained Dean–Kouider (2000) Theorem 1 (`gallai_dean_kouider_path_bound`):**
   Every finite simple graph $G$ satisfies $p(G) \le \lfloor u(G)/2 \rfloor + \lfloor 2 g(G)/3 \rfloor$,
   where $u(G)$ is the number of odd-degree vertices and $g(G)$ is the number of non-isolated
   even-degree vertices.

Every proof is self-contained, uses standard Lean axioms only (`propext`, `Classical.choice`,
`Quot.sound`), and has no `sorry`, no custom axioms, and no `native_decide`.

## Context and literature positioning

- **Cycle-star building block (`CycleStar.lean`):** Four edge-disjoint cycles sharing a common
  vertex decompose into at most $5$ simple paths (`four_cycle_star_five_paths`), yielding at most
  $s + \lceil s/4 \rceil$ paths for an $s$-cycle star (`cycle_star_path_bound`). This is not
  claimed as new: it follows from Dean–Kouider (2000) Lemma 2.1, and Chu–Wang (2025/2026,
  *Discrete Math.* / `arXiv:2510.12806`) proved the stronger bound $s + \lceil s/6 \rceil$. Here
  we give a short, self-contained shortest-arc proof used internally for both Dean–Kouider
  Theorem 1 and the subset-deletion inequalities.
- **Regular graphs (`SubsetDeletion.lean`):** For fixed even $d \ge 4$, combining distance-$\ge 3$
  vertex deletion and $6$-cycle star resolution (as in Chu–Wang Theorem 1.4 and Lemmas 2.3–2.4)
  with greedy packing and Dean–Kouider already yields a $d$-dependent bound $(2/3 - c(d)) n$ with
  $c(d) = \Theta(1/d) \to 0$ (and in particular recovers the small-degree slopes for $d = 6, 8$).
  Our main contribution for regular graphs is the **general subset-deletion inequality**
  (`subset_deletion_general`), which handles arbitrary subsets $I \subseteq V(G)$ including residual
  edges $E(G[I])$ and external multi-hit or odd-degree vertices
  `multiOrOddNbrVerts G I` ($M_{\ge 2}(I) = \{y \in W \setminus I : \deg_I(y) \ge 2\} \cup (U \setminus I)$),
  paired with an exact finite Bernoulli weighted sum (`bernoulli_subset_deletion_bound`) to achieve
  the **uniform-in-$d$** constant $1/3456$ for all $d \ge 4$.
- **Bounded-ratio connected graphs (`DegreeTwoExtraction.lean`, `BoundedRatio.lean`):** When
  $\Delta(G) \le K \cdot \bar{d}(G)$, sparse graphs can have many degree-2 vertices where subset
  deletion does not yield net savings; `deg_pair_path_extraction` handles all four structural
  classes of degree-2 components (long open chains, long closed loops, pendant triangles, and
  isolated degree-2 vertices via $K_{2,4}$ extraction, twin-free leaf $T$-join pairing, and
  bottom-up independent-set tree pairing).

Supporting exact rational verification scripts, adversarial checks, and the full 10-venue
literature audit live in `experiments/gallai-path-decomposition/`.

## Proof architecture

- **`Statement.lean`**: Public definitions (`EdgePath`, `EdgePath.edgeFinset`, `EdgePath.ofAdj`,
  `IsPathCoverOf`, `IsPathDecomp`, `oddDegVerts`, `evenPosDegVerts`, `pathNumber`) and the eight
  settled `Claim.*` bounds.
- **`Defs.lean`**: Supporting definitions (`EdgeCycle`, `nonIsoVerts`, `endpointCount`) and the
  `List V` walk bridge.
- **`CycleStar.lean`**: Self-contained proofs of the 2-cycle (`two_cycles_sharing_vertex_three_paths`,
  `two_cycles_small_inter_two_paths`), 3-cycle (`three_connected_cycles_four_paths`), 4-cycle star
  (`four_cycle_star_five_paths`), and $s$-cycle star (`cycle_star_path_bound`) path bounds.
- **`DeanKouider.lean`**: Self-contained proofs of Lovász's odd-degree theorem
  (`lovasz_all_odd_path_bound`, `lovasz_indep_even`), Pyber's forest theorem
  (`pyber_forest_path_bound`), Fan edge-switching and star absorption (`absorb_star_to_paths`), and
  Dean–Kouider (2000) Theorem 1 (`dean_kouider_path_bound`, `dean_kouider_linear_bound`).
- **`SubsetDeletion.lean`**: Master subset-deletion inequalities (`subset_deletion_exact` under
  clean neighborhood isolation `∀ x ∈ I, ∀ y, G.Adj x y → y ∈ singleNbrEvenVerts G I`, and
  `subset_deletion_general` for arbitrary subsets `I`), greedy distance-$\ge 3$ packing
  (`exists_dist_packing`), exact finite Bernoulli weighted expectation
  (`bernoulli_subset_deletion_bound`), and the regular-graph theorems
  (`six_regular_path_bound`, `eight_regular_path_bound`, `regular_path_bound_uniform`,
  `connected_regular_path_bound`).
- **`DegreeTwoExtraction.lean`**: Connected $T$-join edge-disjoint pairing
  (`connected_edge_disjoint_pairing`), rooted spanning-tree independent-set pairing
  (`tree_internal_deg_pair_pairing_aux`), and the Degree-2 Path Extraction Lemma
  (`deg_pair_path_extraction`: `288 * parts.length + (degPairVerts G).card ≤ 192 * isolated.card + 288`).
- **`BoundedRatio.lean`**: Assembles `connected_bounded_ratio_path_bound` and
  `connected_bounded_maxDegree_path_bound` from Dean–Kouider, degree-2 extraction, finite Bernoulli
  subset deletion ($\Delta \ge 72 K$), and distance-$\ge 3$ packing with `1 + Δ^2 ≤ 5185 K^2`
  ($\Delta < 72 K$).
- **`Main.lean` and `Solution.lean`**: Main theorem wrappers and `Solution.lean` exports proving
  every `Claim.*` proposition in `Statement.lean`.
