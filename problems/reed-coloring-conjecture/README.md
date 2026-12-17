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
