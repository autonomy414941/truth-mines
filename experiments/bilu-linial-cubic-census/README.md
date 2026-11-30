# Signed spectral norms of small cubic graphs

A signing of a graph gives every edge a sign $\pm1$. Its signed adjacency
matrix $A_s$ has that sign at each edge and 0 elsewhere, and $\|A_s\|$ is
its largest absolute eigenvalue. Bilu and Linial conjectured that every
$d$-regular graph has a signing with $\|A_s\|\le2\sqrt{d-1}$. For cubic
graphs the bound is $2\sqrt2\approx2.828427$.

Xu disproved the conjecture for cubic graphs ([arXiv:2609.15591][xu]), and
[arXiv:2611.37383][every] extended the disproof to every degree. Xu's graph is
built from a seed with $3\cdot2^{62}$ leaves, so it has more than $2^{120}$
vertices. No source found here gives the order of the smallest cubic
counterexample. The case of Ramanujan graphs is open; lefttosolve2/open-math-agents states it
as `arxiv-2609.15591`.

This search finds no counterexample among the connected cubic graphs on at
most 20 vertices. For each graph $G$ it computes

$$s(G)=\min_s\|A_s\|$$

and checks with exact integer arithmetic that the best signing has
$\|A_s\|\le2\sqrt2$.

| Order | Cubic graphs | Ramanujan graphs | Largest $s(G)$ |
| ---: | ---: | ---: | ---: |
| 4 | 1 | 1 | 2.236067977 |
| 6 | 2 | 2 | 2.236067977 |
| 8 | 5 | 5 | 2.472833909 |
| 10 | 19 | 19 | 2.524337799 |
| 12 | 85 | 80 | 2.618033989 |
| 14 | 509 | 448 | 2.666594580 |
| 16 | 4,060 | 3,563 | 2.632022249 |
| 18 | 41,301 | 36,256 | 2.663559802 |
| 20 | 510,489 | 449,503 | 2.675269252 |

The largest value grows slowly and does not grow at every order. At order
20 it is still $0.153$ below $2\sqrt2$. [maxima.csv](maxima.csv) gives a
graph that attains each value, in graph6.

## Small instances of Xu's construction

Xu's graph uses a seed $H_h$ (a triangle, a root, and three binary trees of
height $h$), joins seeds $j$ times, and closes the leaves in triples.
`xu_small.py` builds it for small $h$ and $j$.

| $h$ | $j$ | Vertices | $s(G)$ |
| ---: | ---: | ---: | :--- |
| 0 | 0 | 28 | 2.601182370, exact |
| 1 | 0 | 52 | at most 2.666290226 |
| 0 | 1 | 58 | at most 2.635302510 |

The larger two are upper bounds from a local search over signings. All
three stay well below $2\sqrt2$, so the construction needs deep trees before
every signing exceeds the bound.

## Method

Switching the signs of all edges at one vertex conjugates $A_s$ by a
diagonal $\pm1$ matrix and leaves the spectrum unchanged. Every signing is
therefore switching equivalent to one that is $+1$ on a fixed spanning tree.
A connected cubic graph on $n$ vertices has $n/2+1$ edges outside a spanning
tree, so $2^{n/2+1}$ signings cover all classes: 2,048 at order 20.

`bilu_linial_census.py` reads graphs from nauty's `geng -c -d3 -D3`. For each
graph, a local search over the signs outside the tree gives an upper bound
$u(G)\ge s(G)$. If $u(G)$ exceeds the largest $s$ found so far, the script
tries all $2^{n/2+1}$ signings. A graph whose bound does not exceed it cannot
raise the maximum, so the largest value stays exact. With `--full`, every
graph is searched in full. Orders 4 to 18 ran with every graph searched in
full.

For the best signing found, $\|A_s\|\le2\sqrt2$ holds exactly when
$8I-A_s^2$ is positive semidefinite. That matrix has integer entries, and the
script checks it with an exact $LDL^\top$ factorization over the rationals.
Every one of the 556,471 graphs passes.

A graph is Ramanujan here when every eigenvalue of its unsigned adjacency
matrix other than $\pm3$ lies in $[-2\sqrt2,2\sqrt2]$. These graphs pass too,
so the open Ramanujan case has no counterexample on at most 20 vertices.

## Reproduce

The scripts need Python 3 with NumPy, and nauty's `geng`.

```sh
for n in 4 6 8 10 12 14 16 18; do
  geng -cq -d3 -D3 $n | python3 bilu_linial_census.py --full > census-$n.txt
done
geng -cq -d3 -D3 20 0/2 | python3 bilu_linial_census.py > census-20-0.txt
geng -cq -d3 -D3 20 1/2 | python3 bilu_linial_census.py > census-20-1.txt
python3 xu_small.py 0 0
python3 xu_small.py 1 0 10
python3 xu_small.py 0 1 10
```

Each run prints one line per graph and a summary with the largest $s(G)$ to
standard error. Order 20 took about 25 minutes in two shares.

## Prior work

[prior-work.md](prior-work.md) holds the search made before the work.

- homeomorphic/bilu-linial (2013) checks the conjecture for all regular
  graphs on at most 10 vertices by brute force.
- shengtongz/bilu-linial-opus (October 2026) formalizes in Lean that the
  excess over $2\sqrt{d-1}$ is positive and polynomially small in $d$.
- lefttosolve2/open-math-agents states the Ramanujan case and splits it into
  a bipartite part, which follows from Marcus, Spielman, and Srivastava, and
  a non-bipartite part.

No source found here reports $s(G)$ for all cubic graphs of a given order.

## Limits

The eigenvalues come from floating-point LAPACK, so the values in the table
are numerical. The exact check covers only the claim that matters for the
conjecture: every graph has a signing with $\|A_s\|\le2\sqrt2$. The
maximum at order 20 relies on the local search only through the pruning
rule, which never skips a graph that could raise it.

[xu]: https://arxiv.org/abs/2609.15591v4
[every]: https://arxiv.org/abs/2611.37383v1
