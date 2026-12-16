# Reed's omega, Delta, chi coloring conjecture at small maximum degree

Status: open

## Target
Settle the smallest open maximum-degree cases of Reed's coloring conjecture
$\chi(G) \le \lceil (\Delta(G) + \omega(G) + 1)/2 \rceil$ (Reed 1998; King 2009/2010):
1. $\Delta(G) \le 6, \omega(G) \le 3$ ($K_4$-free) $\implies \chi(G) \le 5$ (which would complete Reed's conjecture for all graphs of maximum degree $6$).
2. $\Delta(G) \le 5, \omega(G) \le 2$ (triangle-free) $\implies \chi(G) \le 4$ (which would complete Reed's conjecture for all graphs of maximum degree $\le 5$).

## Central gap
Both cases require non-monotone global reconfiguration beyond the three-level bipartite-slice optimum $(|A|+|B|, -(e(A)+e(B)), H(A,B))$ that settled $\Delta \le 6, \omega = 2$ (Meloux, PALOMAR-2026-12-09-000009).

## Ruled out
- **Extension of the two-bipartite-slice odd-cycle-forest + Haxell transversal method to $K_4$-free graphs at $\Delta = 6$.**
  While the tight odd-cycle lemma (`Lemma 1`) and initial-tight-hole path uniqueness (`Lemma 2`) extend to $K_4$-free graphs (using $K_4$-freeness on $K_2$ punctures and a $-1$ internal-edge drop when two adjacent tight holes close a path of length $\ge 3$), recorded $C_3$ triangles break all three remaining stages:
  1. *Wheel-fragment unassigned holes:* an unassigned $(3,3)$-hole $r$ can be adjacent to three consecutive vertices $x - v - y$ of a recorded $C_{\ge 5}$ cycle $C'$ without creating $K_4$, closing the already-recorded puncture $C' \setminus \{v\}$ when $v$ is omitted.
  2. *Bridge-cost deficit in the third-optimum exchange:* when a site $s$ sees $\{a,b\}$ on a recorded triangle $C = \{a,b,c\}$ with bridge at $c$ toward a recorded cycle $D$ where $s$ sees $\{d,w\}$, omitting $a$ and deleting $b$ removes only $1$ cycle edge ($bc$) rather than $2$, giving net internal-edge change $+1 - 1 + 1 = +1 > 0$.
  3. *Failure of independent transversals on $C_3$ parts even under $K_4$-freeness:* a recorded $C_3$ has only $3 < 2\Delta_{\mathrm{conf}} = 4$ sites. Although $K_4$-freeness forbids any $K_{2,2}$ between a single $A$-triangle and a single $B$-triangle, simulated-annealing search constructs explicit $(6,4)$ part-bipartite $K_4$-free conflict graphs of maximum cross-degree $2$ on $10$ triangles ($30$ cycle vertices, leaving $6 - 2 - 2 = 2$ edges per vertex to pin each site against an untouched component) with zero independent transversals.
- **Monotone internal-edge descent on 1-hole bipartite partitions at $\Delta = 5$, $\omega = 2$.**
  In a $5$-critical counterexample ($4 \le \deg \le 5$, or $5$-regular after regular completion), every maximum-order bipartite pair $(A,B)$ has $|A|+|B| = |V|-1$ (a single hole $h$ closing an isolated induced odd cycle $C_A$ on its tight side $A$, with $d_B(x_i) = 3$ for all $x_i \in C_A$ in the $5$-regular case). Every $x_i \in C_A$ admits a blocking neighbour $w_i \in N_B(x_i)$ with $(B \setminus \{w_i\}) \cup \{x_i\}$ bipartite and $d_B(w_i) \le 2$; however, when $d_B(w_i) = 1$ (a leaf of $G[B]$ with $3$ or $4$ edges into $A_{\mathrm{rest}}$, even at girth $\ge 5$), swapping $x_i \leftrightarrow w_i$ strictly increases $e(A)+e(B)$ by $+1$.
- **Mozhan $(3,3)$-colorable minimum-edge partition at $\Delta = 6$, $\omega \le 3$.**
  Swapping a singleton color-6 vertex $v$ ($d_X(v)=3, d_Y(v)=2$) with a neighbour $u \in X$ ($d_X(u)=2, \deg(u)=6$) allows $\Delta(e(X)+e(Y)) = (2-2) + (3-2) = +1 > 0$.

## Next
For $\Delta = 6, \omega = 3$, absorb or contract recorded $C_3$ triangles via Kempe/list recoloring on a $(3,2)$ subcubic-$K_4$-free + bipartite partition (starting from Lovasz's $(3,2)$ degree split where $G[B]$ is $2$-regular on its odd-cycle obstructions) rather than treating $C_3$'s as static size-$3$ transversal parts. For $\Delta = 5, \omega = 2$, pair leaf-swaps across multiple non-adjacent sites of $C_A$ (saving $-2$ edges inside $C_A$) with component flips in $A_{\mathrm{rest}}$.

## Branch / PR
None (exploratory analysis and counterexamples to intermediate proof routes only).
