# List edge colouring on small zero-sum graphs (exploration, no claims)

Exploration scripts for the List Edge Colouring Conjecture (ch' = χ'), aimed at the
graphs where the Alon–Tarsi certificate vanishes. These are class-1 regular graphs
whose signed 1-factorization sum S(G) is zero (Schauz, arXiv:1705.00484).
Nothing here is machine-checked, and nothing is submitted as a result.

| Script | What it does |
|---|---|
| `census.py` | number of 1-factorizations and signed sum S(G) for graph6 input (`geng -cq -dD -DD n \| python3 census.py`) |
| `kernel.py` | enumerates out-degree-(d−1) orientations of L(G) for Galvin's kernel method and filters them by cyclically oriented odd cycles |
| `at_sub.py` | nonzero capped Alon–Tarsi monomials of L(G − e) for each edge e |
| `paint.c`, `paintrun.py` | exact paintability (online list colouring) game solver; `paintrun.py` feeds it L(G) |
| `classes_top.py` | exact k-edge-choosability decider via admissible colour classes; see its docstring |
| `choose.py` | slow fully recursive version of the same decider, used for small controls |
| `runbatch.py` | runs `classes_top.py` over a graph6 file in parallel |

Build the solver first: `gcc -O2 -o paint paint.c && gcc -O2 -DTB=3 -o paint3 paint.c`.

How `classes_top.py` decides choosability:
- **Admissible classes.** In a bad k-list assignment, every colour class I is admissible: no maximal independent J ⊆ I leaves L(G) − J choosable with sizes k − 1 on I \ J. A paintable residual graph refutes I. Queries that run out of budget refute nothing, so the surviving classes over-approximate the admissible ones.
- **Covers.** Classes may be taken pairwise intersecting, because disjoint classes merge into one colour. The decider enumerates every multiset of surviving classes that covers each vertex exactly k times, and tests each cover for a proper colouring.
- **Both answers are exact.** A non-colourable cover is itself a bad list assignment, so a NOT_CHOOSABLE answer is exact. If every cover is colourable, the graph is k-edge-choosable.

Observations (computation):
- **Census.** It reproduces Schauz's zero-sum lists for n = 8 and n = 10. On 12 vertices, 22 connected cubic graphs are zero-sum, and 20 of them are non-bipartite.
- **Kernel orientations.** Among connected cubic graphs with n ≤ 12, a kernel-perfect orientation exists only for bipartite graphs. A short argument extends this to every d-regular graph.
- **Paintability.** The 8-vertex cubic zero-sum graph is not 3-edge-paintable. This is already known: it is the graph G8 of the external Lean formalization refuting Schauz's online conjecture. Three of the four connected non-bipartite cubic zero-sum graphs on 10 vertices are not 3-edge-paintable either.
- **Choosability.** Those three 10-vertex graphs are nevertheless 3-edge-choosable. Controls: K_{3,3}, K_{2,4} and C_5 at k = 2 and L(Petersen) at k = 3 are rejected. G8, K_{2,2,2}, K_{4,4} and K_{2,2,2,2} are accepted.
