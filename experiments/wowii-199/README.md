# Written on the Wall II, conjecture 199: partial results

Conjecture 199 of Written on the Wall II
(`WrittenOnTheWallII.GraphConjecture199.conjecture199` in
google-deepmind/formal-conjectures) says: if $G$ is connected and
$t(G) \le \kappa(G) + 2$, then $G$ has a Hamiltonian path. Here $t(G)$ is the
order of a largest induced tree and $\kappa(G)$ is the vertex connectivity.

The conjecture is still open. This folder records a two-hour attack on
2026-11-30 that found neither a proof nor a counterexample. It holds the
statements proved by hand, the ranges checked by computer, and how they compare
with what others have published.

Nothing here is checked by Lean. The proofs in [PROOFS.md](PROOFS.md) are hand
proofs.

## Notation

A set $S$ of vertices has surplus $\sigma$ if $G - S$ has at least
$|S| + \sigma$ components. A scattering set is a set with surplus at least 2. A
graph with a scattering set has no Hamiltonian path.

## Statements proved by hand

- **Lemma B.** Let $G$ be connected. If some set has surplus 3, then
  $t(G) \ge 5$. If some set has surplus 4, then $t(G) \ge 6$. The statement is
  sharp: surplus 5 does not force $t(G) \ge 7$.
- **Theorem S.** If $\kappa(G) \in \{2, 3\}$ and $G$ has a scattering set, then
  $t(G) \ge \kappa(G) + 3$. So a counterexample with $\kappa \le 3$ has no
  scattering set. The argument stops at $\kappa = 4$.
- **Proposition N.** A counterexample with $\kappa = k \ge 2$ has at least
  $2k + 4$ vertices.
- **Proposition M.** A scattering set of a counterexample with $\kappa = k$ has
  at least $2k + 1$ vertices.
- **Joins.** No complete join of two graphs is a counterexample.

Lemma B was read line by line by a second reader, who found no gap. Lemma B and
Theorem S hold on all connected graphs with at most 8 vertices in two
independent programs (`src/verify_B.py` and `src/lemma_b_check.py`). The other
statements have one author and no second reader.

## Ranges checked by computer

No run produced a graph with $t \le \kappa + 2$ and no Hamiltonian path.

| Range | Graphs enumerated | Program |
| :--- | ---: | :--- |
| all connected graphs, $n \le 10$ | 233,999 without a Hamiltonian path at $n = 10$ | `scan.c` |
| 2-connected, $n = 11$ | 900,969,091 | `scan5.c`, `scan8.c` |
| 2-connected with $t \le 4$, $n \le 14$ | 696,482,394 at $n = 14$ | `prune_tree.c`, `scan5.c` |
| 3-connected with $t \le 5$, $n = 12$ | 1,976,123,179 | `prune_tree.c`, `scan5.c` |
| $\kappa \ge 4$, $n = 12$ | 46,177,560 | `enum12.c` |
| $\kappa = 4$, $n = 13$ | 355,327,736 | `enum12.c` |
| $\kappa \ge 5$, $n = 13$ | 267,696 | `enum12.c` |
| $\kappa = 5$, $n = 14$ | 453,822,343 | `enum12.c` |

Together with the published Lean proof for $\kappa \le 1$ (see below), these
runs cover every graph on at most 12 vertices. The rows for $\kappa \ge 4$ use
the Chvátal–Erdős theorem: a counterexample has an independent set of
$\kappa + 2$ vertices, each of degree at least $\kappa$. Each of these runs was
done once, by one program. The counts of graphs without a Hamiltonian path for
$n = 4, \dots, 10$ match OEIS A283421.

`prune_tree.c` is a `PRUNE` hook for nauty's `geng`. Build `geng` with
`-DPRUNE=prune_tree -DTREEK=5` to generate only graphs with no induced tree on
5 vertices. The other programs read graph6 from standard input, for example
`geng_t5 -cq -d2 13 | scan5 2`.

To repeat the check of Lemma B and Theorem S on all connected graphs with 8
vertices, run:

```bash
python3 experiments/wowii-199/src/lemma_b_check.py 8
```

It needs `nauty-geng` on the path and takes a few minutes.

## What others have published

Read on 2026-12-01.

- Issue 8744 of google-deepmind/formal-conjectures (2026-11-30) reports that
  the conjecture holds for all connected graphs with at most 11 vertices.
- The repository lefttosolve2/open-math-agents holds a tree of reductions
  checked by Lean, merged between 2026-11-27 and 2026-11-29. Their file headers
  state: the case $\kappa \le 1$; the Chvátal–Erdős condition; the bipartite
  case; in the triangle-free case, girth at least 5 for $\kappa \ge 3$, and
  $\kappa = 3$ and $\kappa = 4$ at any girth; in the case with a triangle,
  $2\alpha(G) \le 3\kappa(G) + 1$. What their tree leaves open is the
  triangle-free case of girth 4 with $\kappa \ge 5$, and two parts of the case
  with a triangle.

That tree goes further than this folder in the triangle-free case, and it is
checked by Lean. This folder adds the range of 12 vertices and, for graphs with
a triangle and $\kappa \in \{2, 3\}$, the exclusion of scattering sets. Whether
Theorem S follows from the reductions of that tree has not been checked.

The search report is in [prior-work.md](prior-work.md).

## What a counterexample needs

- $\kappa \ge 2$ and at least $2\kappa + 4$ vertices; at least 13 vertices.
- An independent set of $\kappa + 2$ vertices, and no vertex with $\kappa + 2$
  pairwise non-adjacent neighbours.
- For $\kappa \in \{2, 3\}$: no scattering set.
