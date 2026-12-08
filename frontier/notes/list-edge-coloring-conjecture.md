---
status: obstructed
---

# List edge-colouring conjecture

Checked on 2026-12-05. The List Edge Colouring Conjecture (LECC; usually attributed to Vizing, Gupta, Albertson–Collins and Bollobás–Harris) asserts $\chi'_\ell(G) = \chi'(G)$ for every loopless multigraph $G$. Its on-line strengthening $\chi'_P(G) = \chi'(G)$ uses the paint game of Schauz and Zhu, where $\chi'_P$ is the edge-paintability index. Schauz names it the "On-line List Edge Coloring Conjecture" (*European J. Oper. Res.* 254 (2016) 746–754, `arXiv:1509.00488`).

## Current frontier

- **Bipartite multigraphs.** F. Galvin, *J. Combin. Theory Ser. B* 63 (1995) 153–158. U. Schauz proves the on-line form ("Mr. Paint and Mrs. Correct", *Electron. J. Combin.* 16 (2009) #R77, Theorem 3.2).
- **Asymptotics.** $\chi'_\ell(G) \le (1 + o(1))\Delta(G)$ for simple graphs (J. Kahn, *J. Combin. Theory Ser. A* 73 (1996) 1–59).
- **Planar regular class 1 multigraphs.** M. N. Ellingham and L. Goddyn, *Combinatorica* 16 (1996) 343–352, through the Alon–Tarsi theorem. Schauz's paintability Nullstellensatz (*Electron. J. Combin.* 17 (2010) #R176) turns every such Alon–Tarsi proof into an on-line one.
- **Complete graphs.**
  - Odd orders: R. Häggkvist and J. Janssen, *Combin. Probab. Comput.* 6 (1997) 295–313.
  - $K_{p+1}$, on-line, for odd primes $p$: Schauz, *Electron. J. Combin.* 21(3) (2014) #P3.43.
  - $K_{p-1}$ and $K_{2p}$, on-line: A. Jafari (`arXiv:2608.22895v2`, 16 September 2026), from congruences for the signed one-factorization count $S_n$.
  - A. Uyar's Lean volume (Zenodo `10.5281/zenodo.24765185`, 3 December 2026, §5) lists $K_{50}, K_{56}, K_{64}, K_{76}, K_{92}$ as the smallest open orders. It also gives $S_n$ for $n \le 12$ and a paper proof that $p^p \mid S_{p^2+1}$, not machine-checked.
- **Graphs whose odd cycles pairwise share at most one edge.** J. McDonald and G. J. Puleo (`arXiv:1507.05933v6`). For $\Delta \ge 4$ the result holds on-line.
- **Small graphs.** Schauz ran the Alon–Tarsi sign test on the regular class 1 graphs with at most 10 vertices ("Computing the list chromatic index of graphs", *J. Discrete Algorithms* 52–53 (2018) 182–191; `arXiv:1705.00484`, §4.1). It settles all of them except the zero-sum graphs:
  - $K_{3,3}$, settled by Galvin's theorem;
  - three graphs on 8 vertices: the cubic graph $G_8$ below, its 4-regular complement, and the 5-regular complement of $C_3 \cup C_5$;
  - 51 graphs on 10 vertices, five of them cubic and one of those bipartite (settled by Galvin's theorem).

  E. Vítková's bachelor thesis (Charles University, accepted 9 September 2026, `http://hdl.handle.net/20.500.11956/213325`) verified the LECC for all cubic graphs on at most 8 vertices, $G_8$ included. It used Z. Dvořák's strengthening of the Alon–Tarsi method (`arXiv:2301.06571`) with CP and SAT solvers, and reports that for some 10-vertex graphs its constraints gave no result within two days of computation.
- **Cubic graphs.** A cubic graph is known to be 3-edge-choosable when it is bipartite or planar and 2-connected (L. Goddyn and A. Spencer, `arXiv:1210.7944`, §1), and when its signed one-factorization sum is nonzero. We found no general result for non-planar, non-bipartite class 1 cubic graphs.

## Verified results (2026-12-05)

`experiments/online-list-edge-colouring-counterexample/` holds the certificates and verifiers.

1. **The On-line List Edge Coloring Conjecture is false.** Let $G_8$ be $K_{3,3}$ with one vertex replaced by a triangle. Then $\chi'(G_8) = \chi'_\ell(G_8) = 3$ and $\chi'_P(G_8) = 4$.
   - A 271-state Lister strategy is checked by two independent checkers.
   - A pure-Python exhaustive search reproduces the result without the strategy.
   - Lister opens by marking the three edges at one of the twin vertices.
   - Deleting any edge makes $G_8$ edge 3-paintable.
   - Three class 1 cubic graphs on 10 vertices also have $\chi'_\ell = 3 < 4 = \chi'_P$, with checked Lister strategies of 430–1040 states. They are $K_{3,3}$ with two vertices truncated (on the same side, or on opposite sides), and $K_{3,3}$ with one vertex replaced by a prism minus a vertex.
   - So does `` K?ABEagE`gH_ ``, a cubic graph on 12 vertices of girth 5 without nontrivial 3-edge cuts (Lister strategy of 2215 states; no list assignment survives the reduction). The gap needs neither triangles, nor twins, nor small edge cuts.
   - We found no earlier graph with $\chi'_P > \chi'$, nor a line graph whose paint number exceeds its choice number.
2. **The LECC holds for every cubic graph on at most 10 vertices.** This extends Vítková's bound of 8 vertices.
   - The completeness of the graph lists rests on the counts of OEIS A002851 and on pairwise distinct invariants.
   - 18 class 1 graphs have a nonzero Alon–Tarsi coefficient.
   - The two class 2 graphs (the Petersen graph and one with a bridge) are 4-edge-choosable by a nonzero coefficient with exponents at most 3.
   - The seven zero-sum graphs ($K_{3,3}$, $G_8$ and five on 10 vertices) are settled by a one-step reduction: colour an independent set with one colour, then finish by the Combinatorial Nullstellensatz. Nonzero witness coefficients rule out every colour class outside a listed set of 6 to 27 classes. Every list assignment built from listed classes (4 to 10,254 per graph) is colourable.
   - For $G_8$ this independently confirms Vítková's result, with a 64-witness certificate checked by orientation counting.
3. **Schauz's weaker Conjecture 3.2 holds on $G_8$ for $t \le 2$.** It states $\chi^t_{OL}(G) = \chi'(G) + 2t$ for on-line scheduling with $t$ unannounced absences per player, for loopless multigraphs with at least one edge. Schauz's Definition 3.1 is evaluated exhaustively. Larger $t$ were not checked.
4. **Census** (C solver, reproduced by `paintability_census.py`, not rerun by the verifiers).
   - Among connected graphs of maximum degree 3 on at most 8 vertices, $G_8$ is the only class 1 graph that is not edge 3-paintable.
   - Among connected cubic graphs on 10 vertices there are five zero-sum class 1 graphs. Three of them fail, each edge-critical.
   - On 12 vertices: 80 class 1 graphs, 22 zero-sum, 15 not edge 3-paintable. The reduction (C expansion of the admissible classes, Python enumeration of the covers) shows the 15 are 3-edge-choosable. With nonzero coefficients for the other class 1 graphs and for the 5 class 2 graphs, every cubic graph on 12 vertices satisfies the LECC. This is computational, reproduced by `small_cubic_certificates.py --order 12`, and not certified.
   - Thirteen of the 15 are $K_{3,3}$ with vertices replaced by (connected cubic graph minus a vertex). The girth-5 graph and `` K?`CPag[?kGg `` (three triangles, no twins) are not. One non-bipartite member of the $K_{3,3}$ replacement family, `` K?ABBb_e?[B_ ``, is edge 3-paintable.
   - Every failure has zero signed sum, as Schauz's theorem forces. Zero sum alone does not suffice: $K_{3,3}$ and two 10-vertex zero-sum graphs are edge 3-paintable.

## Obstructions for complete graphs

1. **The kernel method cannot reach $K_4$, $K_6$, $K_8$.**
   - A kernel-perfect orientation of $L(K_n)$ makes every clique transitive: stars rank their edges, and triangles of $K_n$ are acyclic.
   - Summing out-degrees forces $r_u(e) + r_v(e) = n - 2$ for every edge $e = uv$.
   - An exhaustive search (`verify_clique_orientations.py`) finds no such ranking for $n = 4, 6, 8$, nor for $G_8$. It does find rankings for $K_{3,3}$ and $Q_3$.
   - This extends J. McDonald (`arXiv:1508.01820`, Theorem 5), which excludes proper Galvin orientations of $L(K_n)$, to all orientations at these orders.
2. **A single $p$-cycle fixes no one-factorization when $p \le n - 2$** (proved here). Let $\sigma$ be a $p$-cycle on $K_n$ with $p$ an odd prime, and suppose $\sigma$ fixes a one-factorization.
   - $\sigma$ fixes at least two vertices $a, b$. The factor containing $ab$ is then a $\sigma$-invariant perfect matching $M$.
   - A cycle vertex matched in $M$ to a fixed vertex $c$ forces $c$ to be matched twice. So $M$ restricts to a $\sigma$-invariant perfect matching of the $p$ cycle vertices, which is impossible since $p$ is odd.
   - Relabelling preserves the sign of every one-factorization of $K_n$, $n$ even (Jafari, Lemma 2.1). Hence $\langle\sigma\rangle$ acts sign-preservingly with all orbits of size $p$, and $S_n \equiv 0 \pmod p$.
   - So a single $p$-cycle with $p \le n - 2$ gives only $S_n \equiv 0 \pmod p$, which cannot show $S_n \ne 0$.
   - Jafari's congruences avoid this in two ways. For $K_{p+1}$ the $p$-cycle fixes a single vertex. For $K_{2p}$ he works modulo $p^2$ with the group $\mathbb{Z}_p \times \mathbb{Z}_p$, whose diagonal elements are products of two $p$-cycles and do fix one-factorizations.
   - For $n = 50, 56, 64$, $n - 1$ is not prime and $n/2$ is not an odd prime, so neither template applies directly. Uyar's sieve gives the divisibility $7^7 \mid S_{50}$, which again cannot show $S_{50} \ne 0$.
3. **The Glynn route, as Jafari uses it, gives $K_{p-1}$ only.** His proof writes $(\det X)^N = \mathrm{Pf}(X)^p\,\mathrm{Pf}(X)^{p-2}$, which needs $N = p - 1$, and then applies Glynn's coefficient congruence for $(\det Y)^{p-1}$. The exponent ties the order to the prime. We found no variant for other orders; Glynn's theorem itself has no such restriction.
4. **Exact values.** Brute force and a nauty canonical-form recursion give $S_4 = -1$, $S_6 = 6$, $S_8 = 4320$, $S_{10} = -27{,}578{,}880$ and $S_{12} = -328{,}527{,}514{,}828{,}800$. These agree with Uyar's values and with Jafari's congruences modulo 11, 13 and 25. They are not rerun here.

## Open directions

- An infinite family of counterexamples to the on-line conjecture. Most examples found so far come from $K_{3,3}$ by replacing vertices with (cubic graph minus a vertex), but not all of these fail, and two 12-vertex examples are of another kind. What structural property forces $\chi'_P = 4$ in a zero-sum cubic graph is open.
- Regular graphs of degree $d \ge 4$. Schauz's other two zero-sum graphs on 8 vertices are the 4-regular complement of $G_8$ and the 5-regular complement of $C_3 \cup C_5$. The C solver finds the line graph of the first 4-paintable, so the on-line conjecture and the LECC hold for it (not certified; about 40 minutes). The same search for the second, with five tokens on a 20-vertex line graph, did not finish within an hour.
- The LECC for the 46 regular zero-sum graphs on 10 vertices of degree at least 4, and for cubic graphs on 14 vertices (509 connected graphs).
- $K_{50}$ and the other open complete graphs.
