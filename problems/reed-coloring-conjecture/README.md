# Reed's omega, Delta, chi coloring conjecture at small maximum degree

Status: parked

## Target
Settle the smallest open maximum-degree cases of Reed's coloring conjecture
$\chi(G) \le \lceil (\Delta(G) + \omega(G) + 1)/2 \rceil$ (Reed 1998; King 2009/2010):
1. $\Delta(G) \le 6, \omega(G) \le 3$ ($K_4$-free) $\implies \chi(G) \le 5$ (completing Reed's conjecture for all graphs of maximum degree $6$).
2. $\Delta(G) \le 5, \omega(G) \le 2$ (triangle-free) $\implies \chi(G) \le 4$ (completing Reed's conjecture for all graphs of maximum degree $\le 5$).

## Central gap
Both cases reduce to overcoming a $+1$ internal-edge barrier in asymmetric/symmetric Mozhan partitions:
- **Exact $(3, 2)$-Mozhan reduction at $\Delta = 6, \omega \le 3$:** In a hypothetical $6$-critical $K_4$-free graph $G$ with $\Delta(G) = 6$, consider $(3, 2)$-Mozhan partitions $P = (P_1, P_2, j, v)$ minimizing $\sigma(P) = e(G[P_j \setminus \{v\}]) + e(G[P_{3-j}])$ and then $d_{P_j}(v) - r_j$.
  1. $j(P) = 1$ ($r_1 = 3$) is impossible: shortest-path recoloring forces $\Delta(\mathcal{A}(P)) \le 3$ with $\chi(\mathcal{A}(P)) = 4$, which by Brooks' theorem requires $\mathcal{A}(P) \cong K_4$, contradicting $K_4$-freeness.
  2. Hence $j(P) = 2$ ($r_2 = 2$) for every minimum $(3, 2)$-Mozhan partition: $\chi(G[P_1]) = 3$, $\mathcal{A}(P) = C$ is an isolated induced odd cycle in $G[P_2]$ with $G[P_2 \setminus V(C)]$ bipartite, and every $u \in V(C)$ has $d_{P_2}(u) = 2$ and $d_{P_1}(u) = 4$.
  3. Under any $3$-coloring $\varphi : P_1 \to \{1, 2, 3\}$, $N_{P_1}(u) = \{x_1, x_2, x_3, x_4\}$ has color multiset $\{1, 1, 2, 3\}$; each unique-color neighbour $x \in \{x_3, x_4\}$ closes an odd cycle in $G[(P_2 \setminus \{u\}) \cup \{x\}]$, lies on both $(2,3)$- and $(1,c)$-Kempe paths in $G[P_1]$, and satisfies $2 \le d_{P_1}(x) \le 3$.
  4. **Moser-spindle $+1$ barrier:** When $d_{P_1}(x) = 3$, swapping $u \leftrightarrow x$ preserves $\sigma(P') = \sigma(P)$ and yields a new minimum $(3, 2)$-Mozhan partition. However, when $d_{P_1}(x) = 2$ (realized locally when $G[P_1 \cup \{u\}]$ contains a $4$-critical $K_4$-free subgraph such as the Moser spindle $M_7$ with $u$ at its unique degree-$4$ vertex), swapping $u \leftrightarrow x$ gives $\Delta \sigma = 3 - 2 = +1 > 0$, while $x$ still has $6 - 2 - 1 = 3$ edges left to close an odd cycle in $P_2 \setminus \{u\}$.
- **Computational confirmation of the stronger $(3, 0, 0)$ subcubic-plus-bipartite conjecture:** Minimizing $(e(A), -|B|)$ over all $V(G) = A \sqcup B$ with $G[B]$ bipartite (equivalent to minimizing $e(A) + 4e(B_0) + 4e(B_1)$) yields $\Delta(G[A]) \le 3$ on at least one optimum—and $\chi(G[A]) \le 3$ on *every* optimum—across 6,300+ tested extremal $K_4$-free graphs with $\Delta \le 6$ (including $\mathrm{Circ}(19; \{2,3,5\})$, where $(e(A), -|B|) = (15, -8)$ attains $|D_4(A)| \in \{0, 1, 2\}$ across 627 optima, coupled Moser spindles, coupled $5$-wheels, and coupled $(4,3)$-Ramsey graphs) and 10,975 forced-$A$ terminal tests. By a gadget-gluing equivalence, $(3, 0, 0)$ holds for all $K_4$-free graphs with $\Delta \le 6$ iff no $K_4$-free graph $H$ with $\Delta(H) \le 6$ has a vertex of degree $\le 5$ forced into $A$.

## Ruled out
- **Unmodified global minimization of $W(A, B) = 2e(A) + 3e(B)$** ($11$-vertex $6$-regular $K_4$-free counterexample with unique minimum $W = 21$ leaving $K_3$ in $B$).
- **Two-bipartite-slice odd-cycle-forest + Haxell independent transversal extension to $K_4$-free $\Delta = 6$** ($30$-vertex $K_4$-free conflict graph on $10$ triangle parts with zero independent transversals).
- **1-step monotone descent on $(3, 2)$-Mozhan $\sigma(P)$ (blocked at $d_{P_1}(x) = 2$ Moser-spindle attachments) and 1-hole bipartite $e(A)+e(B)$ at $\Delta = 5, \omega = 2$ (blocked at $d_B(w) = 1$ leaves).**

## Next
Requires a multi-vertex discharging or coupled exchange across the $(2,3)$-Kempe component of $\{x_3, x_4\}$ when $d_{P_1}(x_3) = d_{P_1}(x_4) = 2$, or a direct proof that no degree-$\le 5$ vertex can be forced into $A$ in $(3, 0, 0)$-partitions of $K_4$-free graphs with $\Delta \le 6$.

## Branch / PR
None.


## Maximum-cut neutral exchange at maximum degree five
**Hand arguments only.** In a maximum cut of a triangle-free degree-at-most-five graph, every internal degree is at most two. If adjacent opposite-side u,v each have total degree five and internal degree two, exchanging them preserves the cut: the shared edge compensates the two single-move losses. Triangle-freeness prevents u's other cross-neighbors from being internal neighbors of v, and vice versa. Thus the two acquired internal neighbors on each side must have had internal degree at most one, since the exchanged cut is still maximum. Any new odd cycle is made by joining endpoints of a preexisting odd-length path, not by closing the broken path of the opposite exchanged vertex. An opposite-side neighbor with internal degree two of any odd-cycle vertex must have degree five: at degree four its single neutral move would give the cycle vertex internal degree three in another maximum cut. Consequently, in a maximum cut minimizing odd-cycle count, if such an exchange uses two odd-cycle vertices of degree five, both cycles must be transferred to distinct previously existing odd paths on their respective destination sides. Next: rule out purely transferring components or handle cycles with no internal-degree-two cross-neighbors. No proof of four-colorability or submission.


**Max-cut route ruled out by an explicit graph (hand proof).** Take the bipartite torus C4 square C8 with one side of size 16, and add a C5. Attach each C5 vertex to three fresh ports on that same torus side, using 15 distinct ports. The graph is triangle-free of maximum degree five. The baseline cut separates the torus bipartition, cuts all port edges, and leaves C5 monochromatic. Relative to baseline, any cut loses torus edges equal to the edge boundary of its torus flip set. Any nontrivial such boundary of size at most four isolates one vertex up to complementation: each nonconstant row or column contributes at least two distinct edges, and if only rows or only columns are nonconstant the total is at least eight. With both, there must be exactly one nonconstant row and column, so at most their intersection differs from the common value. If torus loss is at least five, C5 can gain at most four. If torus loss is zero, moving s C5 vertices costs 3s port edges and gains at most 2s cycle edges. In the remaining singleton-flip case torus loss is four, and s>=1 costs at least 3s-1 port edges; if s=0 no cycle edge is gained. Hence every maximum cut (up to reversal) is baseline and retains the odd cycle. This is not a counterexample to four-colorability, only to restricting to maximum cuts; reopen this branch with a controlled nonmaximum cut objective or a qualitatively different recoloring theorem. No PR or machine-checked claim.

## Post-Meloux & Asymptotic Local-Sparsity Frontier Audit (17 Dec 2026, no PR)

- **[argument] Barriers to Direct Extensions of Meloux's $\Delta = 6, \omega = 2 \implies \chi \le 5$ Proof (`PALOMAR-2026-12-09-000009`):**
  1. **$\Delta = 7, \omega = 2 \implies \chi \le 5$:** Optimizing two disjoint bipartite subsets $(A, B)$ leaves external vertices $U = V \setminus (A \cup B)$ able to achieve $(\deg_A, \deg_B, \deg_U) = (3, 3, 1)$, so $U$ is no longer forced to be independent and Phase 1 hole absorption into $(A, B)$ stalls.
  2. **$\Delta = 3k, \omega = 2 \implies \chi \le 2k + 1$ for $k \ge 3$ (e.g., $\Delta = 9 \implies \chi \le 7$, below Kostochka's $\lfloor 2\Delta/3 \rfloor + 2 = 8$):** Optimizing $k$ disjoint bipartite slices $(A_1, \dots, A_k)$ by maximum total coverage, minimum $2\sum_i e(A_i)$, and maximum high-degree vertices ($\deg_{A_i} \ge 3$) generalizes Phase 1 ($U = \varnothing$) and Phase 2 (induced odd-cycle forests $F_1, \dots, F_k$ of cycle length $\ge 5$, hence $4$-vertex double-pair parts per cycle), but inter-forest conflict degree reaches $D = k \ge 3$. By Kang et al. (*SIAM J. Discrete Math.* 2024, `doi:10.1137/23M1600384`, Fig. 1), bipartite correspondence-covers of maximum degree $D = 3$ can fail to admit an independent transversal even at part size $2D - 1 = 5 > 4$.
- **[argument + computation] Small-$\sigma$ Quadratic Coefficient $1/8$ vs. Asymptotic Reed Transfer:**
  - The priority-sampler kernel in `TruthMines/ReedLocalSparsity/PrioritySampler.lean` already satisfies $J(G_A) \ge (1 - (1 - s)^{3/2})/3 = s/2 - s^2/8 - s^3/48 - \cdots$ for all $s \in [0, 3/10]$ (attaining equality on regular triangle-free neighbourhoods with $t_B = 0$), whereas Uyar's December 2026 asymptotic $\varepsilon = 41/250 = 0.164$ manuscript (`doi:10.5281/zenodo.24852161`) leaves universal graph-colouring transfer outside Lean and is bottlenecked near $\alpha = 1 - \omega/(D+1) \approx 0.90$ where the clique term dominates rather than the small-$\sigma$ sparse regime. Held back from a standalone `ReedLocalSparsity` parameter PR per `REVIEW.md` Item 2.



## Turn w-5, 18 Dec 2026: counterexample routes for case 2 (Δ = 5, ω = 2); no Lean claim, no PR

Case 2 is Grünbaum's 1970 question, also Vizing's. A counterexample is a 5-critical triangle-free graph with all degrees in {4,5}.

**Size and degree frontier [literature, checked].** By [Goedgebeur, arXiv:1707.07581](https://arxiv.org/abs/1707.07581) (Table 1, Claim 10), every triangle-free 5-chromatic graph on ≤ 24 vertices has Δ ≥ 7. Table 1 has 0 graphs in the "Δ < 7" column at n = 22, 23 and 24. So a counterexample has ≥ 25 vertices.

No triangle-free 5-chromatic graph with **Δ = 6** appears in that census, and I found none in the literature. Whether Reed's bound is attained at (Δ, ω) = (6, 2) therefore also looks open. Equivalently: does a triangle-free graph with Δ = 6 and χ = 5 exist? Meloux's χ ≤ 5 for that case is cited above. [Kang–Rosenfeld, arXiv:2309.10876](https://arxiv.org/abs/2309.10876) prove the triangle-free Reed bound only for Δ ≥ 524.

**Tool: exact host-subgraph CEGAR [computation; soundness by argument].** The question is whether a host H has a non-4-colourable subgraph F with Δ(F) ≤ D.
- The master SAT problem has one variable per host edge, with deg_F(v) ≤ D and deg_F(v) ∈ {0} ∪ [4, D]. Critical subgraphs have minimum degree ≥ 4.
- Each candidate F is tested for 4-colourability by an incremental SAT oracle with edge selectors, with colours fixed on one edge.
- If F has a colouring c, then c is locally improved and the clause "F contains an H-edge monochromatic under c" is added.
- Every non-4-colourable F satisfies all such clauses, so UNSAT certifies that none exists in H.
- Two independent implementations agree on the SG(11,4) thresholds: from-scratch CaDiCaL CLI, and incremental PySAT/CaDiCaL. Verdicts are solver outputs, not DRAT-checked.

**Results [computation].**
- *Topological hosts need high degree.*
  - Schrijver SG(11,4) has 55 vertices, is triangle-free with χ = 5, and has degrees 8/11/13. The minimum Δ of its 5-chromatic subgraphs is exactly 8: Δ ≤ 7 is UNSAT in ≤ 45 iterations, and there is a witness at Δ = 8. Greedy edge-critical subgraphs average degree ≈ 7.2.
  - For case 1, SG(10,3) has 50 vertices, is K4-free with χ = 6, and has degrees 16–18. Its 6-chromatic subgraphs need Δ ≥ 12; Δ = 12 is attained.
  - For generalized Mycielskians M_r(M_s(C_{2t+1})) the optimum always equals the apex degree, so they are uninformative.
- *Blow-ups, i.e. homomorphic preimages.* Subgraphs of G0[t] (each vertex replaced by an independent t-set) are exactly the graphs with a homomorphism to G0 whose fibres have ≤ t vertices. So high-degree vertices of G0 may split.
  - Myc(Grötzsch)[2] (46 vertices) and M_2(Grötzsch)[2] (68 vertices): the minimum Δ of a 5-chromatic subgraph is 8. It drops from 11 for t = 1 but no further.
  - Myc(Grötzsch)[3] (69 vertices) and SG(11,4)[2] (110 vertices): no 5-chromatic subgraph with Δ ≤ 5. SG(11,4)[2] also has none with Δ ≤ 6.
  - **Census hosts** from the House of Graphs triangle-free 5-chromatic critical lists. G0[2] has no 5-chromatic subgraph with Δ ≤ 6 for:
    - 19 of the 21 critical graphs on 22 vertices (all those with Δ ≥ 8);
    - 10 of the 304 critical graphs on 23 vertices with Δ = 7;
    - 57 of the 60 critical graphs on 24 vertices with Δ = 7 and the fewest degree-7 vertices. Among the 8,531 with Δ = 7, the minimum is 7 such vertices.
  - For the two Δ = 7 graphs on 22 vertices, Δ ≤ 5 is UNSAT at t = 2, but the Δ ≤ 6 runs did not finish within the turn. The t = 3 runs did not finish either.
  - Myc(Grötzsch)[3] (69 vertices) also has no 5-chromatic subgraph with Δ ≤ 6.
  - Hence no triangle-free 5-chromatic graph with Δ ≤ 6 has a homomorphism with fibres of size ≤ 2 to a completed host. Such a graph has ≤ 48 vertices.
- *Vertex-transitive graphs.* 734,688 connected triangle-free 5-valent Cayley graphs on metacyclic groups Z_m ⋊_u Z_k of order 6–120 were tested. Connection sets were 1 involution + 2 inverse pairs, 3 + 1, or 5 involutions; they were enumerated fully up to 4,000 per group, otherwise 4,000 were sampled. All are 4-colourable, each with an explicit tabu-search colouring.
  - By Shearer's bound α ≥ 0.2529n at average degree 5, a vertex-transitive counterexample has χ_f < 4. It would need χ − χ_f > 1.
- *Polycirculants.* About 3·10⁶ random t-circulants were tested, with t = 2..5 orbits, n ≤ 60, triangle-free and degrees in {4,5}. All are 4-colourable, with explicit colourings.
- *Δ = 6 variants of these searches* (for the tightness question above). No triangle-free graph with Δ ≤ 6 and χ = 5 turned up; every graph tested got an explicit tabu-search 4-colouring:
  - 1,630,568 connected triangle-free 6-valent Cayley graphs on Z_m ⋊_u Z_k of order 10–250, with random connection sets (≤ 1,500 per group up to order 160, ≤ 500 beyond);
  - 6,581,101 random triangle-free t-circulants (t = 2..5) with degrees in [4, 6] and n ≤ 90 (one seed n ≤ 150).
  - A further 463,933 random 5-valent Cayley graphs of order 41–150 were also all 4-colourable.
  - For a vertex-transitive graph, χ = 5 would follow from α < n/4. Shearer's bound for Δ = 6 is ≈ 0.230n, so it does not exclude this. In a quick search I found no published lower bound on the triangle-free independence ratio at Δ = 6 (not verified).
- *Random maximal triangle-free graphs* on 26–40 vertices (≈ 650) were all 4-colourable, so they are useless as hosts.

**Ruled out [computation].** The Brooks shortcut fails. It would take an independent set I with Δ(G − I) ≤ 3 in every triangle-free Δ ≤ 5 graph, and Brooks would then give χ ≤ 4. No such I exists for 89 of 620 random maximal triangle-free Δ ≤ 5 graphs on 10–40 vertices; the smallest has 19 vertices.

**Reading (opinion, not a claim).** In every host family, non-4-colourability survives only with degree ≥ 7 or 8, including when vertices may split. This is consistent with the census. It suggests the stronger statement "triangle-free and Δ ≤ 6 ⇒ 4-colourable" may hold at moderate orders. A proof attempt for case 2 might aim at that, using Meloux-style partitions with one more colour class.

**Next (if resuming).**
1. Use larger blow-up factors (t = 3, 4) of the Δ = 7 census graphs, adding fibre symmetry breaking (the copy-1 vertex is used only if the copy-0 vertex is used).
2. Run the CEGAR on the remaining 23-vertex hosts and on the 8,531 Δ = 7 hosts on 24 vertices.
3. If a Δ = 6 witness appears, certify non-4-colourability with an LRAT proof before any claim.

Code is on fork branch `reed-delta5-search`, directory `experiments/reed-delta5/`. The census data is downloaded separately from houseofgraphs.org `/data/kchromatic/5chromatic/`.
