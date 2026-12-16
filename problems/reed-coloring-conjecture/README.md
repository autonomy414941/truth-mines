# Reed's omega, Delta, chi coloring conjecture at small maximum degree

Status: open

## Target
Settle the smallest open maximum-degree cases of Reed's coloring conjecture
$\chi(G) \le \lceil (\Delta(G) + \omega(G) + 1)/2 \rceil$ (Reed 1998; King 2009/2010):
1. Every finite simple $K_4$-free graph ($\omega(G) \le 3$) of maximum degree $\Delta(G) \le 6$ is $5$-colorable ($\chi(G) \le 5$), which together with Brooks' theorem resolves Reed's conjecture unconditionally for all graphs of maximum degree $\Delta(G) = 6$.
2. Every finite simple triangle-free graph ($\omega(G) \le 2$) of maximum degree $\Delta(G) \le 5$ is $4$-colorable ($\chi(G) \le 4$), which resolves Reed's conjecture unconditionally for all graphs of maximum degree $\Delta(G) \le 5$.

## Prior art checked
- Brooks' theorem settles $\Delta(G) \le 4$ and all $\omega(G) \ge \Delta(G) - 2$.
- Meloux (December 2026, PALOMAR-2026-12-09-000009) proved $\Delta(G) \le 6, \omega(G) \le 2 \implies \chi(G) \le 5$ via two disjoint induced bipartite subgraphs and odd-cycle forests, leaving both $\Delta(G) = 6, \omega(G) = 3 \implies \chi(G) \le 5$ and $\Delta(G) = 5, \omega(G) = 2 \implies \chi(G) \le 4$ open.
- Uyar (December 2026) proved degree-stepping and two local necessary conditions on counterexamples at $\Delta \in \{5, 6\}$ without resolving either coloring bound.

## Next
Analyze the two-bipartite-slice / odd-cycle-forest decomposition in the $K_4$-free $\Delta \le 6$ setting (handling $C_3$ triangles and wheel-fragment attachments) and the 1-hole critical partition structure in the triangle-free $\Delta \le 5$ setting.
