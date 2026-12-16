# Reed's omega, Delta, chi coloring conjecture at small maximum degree

Status: open

## Target
Settle the smallest open maximum-degree cases of Reed's coloring conjecture
$\chi(G) \le \lceil (\Delta(G) + \omega(G) + 1)/2 \rceil$ (Reed 1998; King 2009/2010):
1. $\Delta(G) \le 6, \omega(G) \le 3$ ($K_4$-free) $\implies \chi(G) \le 5$ (completing Reed's conjecture for all graphs of maximum degree $6$, since $\omega = 2$ was settled by Meloux 2026 and $\omega \ge 4$ follows from Brooks' theorem).
2. $\Delta(G) \le 5, \omega(G) \le 2$ (triangle-free) $\implies \chi(G) \le 4$ (completing Reed's conjecture for all graphs of maximum degree $\le 5$).

## Central gap
Analyze the $(3, 0, 0)$ Lovasz-Mozhan potential $\Phi(A, B_0, B_1) = e(A) + 4e(B_0) + 4e(B_1)$ on $K_4$-free graphs with $\Delta(G) \le 6$. At any lexicographic minimizer of $(\Phi, e(B_0)+e(B_1))$, unconditionally $e(B_0) = e(B_1) = 0$ ($B = B_0 \sqcup B_1$ is bipartite), $\Delta(G[A]) \le 4$, and every vertex $u \in A$ with $d_A(u) = 4$ has unique neighbours $y_0 \in B_0, y_1 \in B_1$ lying in the same connected component of $G[B]$ and admits zero-cost swaps $u \leftrightarrow y_0$ and $u \leftrightarrow y_1$. Across 6,196+ tested extremal $K_4$-free graphs of maximum degree $\le 6$ and gradient-guided simulated annealing on $(G, u)$ placement counts, 100% admit $(3, 0, 0)$ partitions ($\Delta(G[A]) \le 3$ and $G[B]$ bipartite).

## Ruled out
- **Unmodified global minimization of $W(A, B) = 2e(A) + 3e(B)$ at $\Delta = 6, \omega \le 3$** ($11$-vertex $6$-regular $K_4$-free counterexample with unique minimum $W = 21$ having $G[A] \cong C_6$ and $G[B] \cong K_3 \sqcup 2K_1$, because $3e(B)$ penalizes properly $2$-colored bipartite edges inside $B$).
- **Extension of the two-bipartite-slice odd-cycle-forest + Haxell transversal method to $K_4$-free graphs at $\Delta = 6$** ($30$-vertex $K_4$-free conflict graph on $10$ triangle parts with zero independent transversals).
- **Monotone internal-edge descent on 1-hole bipartite partitions at $\Delta = 5, \omega = 2$, and Mozhan $(3,3)$-colorable minimum-edge partitions at $\Delta = 6, \omega \le 3$.**

## Next
Test and prove elimination of $4$-chromatic components (or degree-$4$ vertices) in $G[A]$ among minimizers of $\Phi(A, B_0, B_1) = e(A) + 4e(B_0) + 4e(B_1)$ via $(u \leftrightarrow y_0, y_1)$ Mozhan swaps and bipartite-component flips in $G[B_0 \cup B_1]$.

## Branch / PR
None.
