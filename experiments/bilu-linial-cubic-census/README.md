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
most 22 vertices, so the smallest cubic counterexample has at least 24
vertices. For each graph $G$ it finds a signing with
$\|A_s\|\le2\sqrt2$ and checks it with exact integer arithmetic. For each
order it also finds the exact largest value of

$$s(G)=\min_s\|A_s\|.$$

Graphs that cannot reach that largest value get only an upper bound on
$s(G)$; see Method.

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
| 22 | 7,319,447 | 6,453,948 | 2.680876173 |

The largest value grows slowly and does not grow at every order. At order
22 it is still $0.148$ below $2\sqrt2$. [maxima.csv](maxima.csv) gives a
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

## Why Xu's graph is so large

Xu's proof works with rooted branches. For a rooted graph $X$ with root $o$
and a signing $s$ for which $2\sqrt2I\mp A_s$ are positive definite, put
$g_\pm=[(2\sqrt2I\mp A_s)^{-1}]_{oo}$ and

$$x(X,s)=\frac{g_++g_-}{\sqrt2}=4\,[(8I-A_s^2)^{-1}]_{oo}.$$

Let $x(X)$ be the minimum over signings. In Xu's argument, a cubic graph
with a vertex whose three branches have values of $x$ summing to more than 4
has no signing with $\|A_s\|\le2\sqrt2$. A binary join, a new root on two
branches with $x=1+1/N$, gives a branch with $x\ge1+1/(N-1)$. A complete
binary tree of height $h$ has $x=(h+1)/(h+2)$, below 1.

`xu_seed_response.py` computes $x(H_h)$ for Xu's seed exactly. It is $23/31$
at $h=0$, first exceeds 1 at $h=30$, equals $140300416/138131009$ at $h=62$
as in the paper, and tends to $32/31$ as $h$ grows. Each join lowers $N$ by
one, so the seed needs the fewest $j$ joins with $j>N-3$. For every height
$h$, $h+j$ is at least 123, with equality at $h=60$ to 65. The graph has
$3\cdot2^{h+j+3}+6\cdot2^j-2$ vertices by our count. Xu's choice, $h=62$ with
61 joins, gives $3\cdot2^{126}+3\cdot2^{62}-2$. The fewest come from $h=65$
with 58 joins, $21\cdot2^{59}$ fewer, and both are about $2^{127.6}$. These
bounds hold for this seed within Xu's argument, that is, the three-branch
inequality at the centre and the join bound.

The small excess $1/31$ of the triangle is what costs the most.
`padded_cores.py` looks for a seed with more: a core on a few vertices with a
binary tree hung on every missing edge, in the limit of tall trees. Among
all cores on at most 12 vertices and all roots, the largest value is $32/31$,
from Xu's triangle, up to 8 vertices. From 9 vertices on it is $31/30$, from
two of Xu's cores joined at a new root. Both values are recomputed exactly
in $\mathbb Q(\sqrt2)$. No small core gives a seed with more excess than
Xu's triangle and its joins.

## Method

Switching the signs of all edges at one vertex conjugates $A_s$ by a
diagonal $\pm1$ matrix and leaves the spectrum unchanged. Every signing is
therefore switching equivalent to one that is $+1$ on a fixed spanning tree.
A connected cubic graph on $n$ vertices has $n/2+1$ edges outside a spanning
tree, so $2^{n/2+1}$ signings cover all classes: 2,048 at order 20.

`bilu_linial_census.py` reads graphs from nauty's `geng -c -d3 -D3`. For each
graph, a local search over the signs outside the tree gives an upper bound
$u(G)\ge s(G)$. The search stops once $u(G)$ is at most the largest $s$ found
so far. If $u(G)$ still exceeds it, the script tries all $2^{n/2+1}$
signings. A graph whose bound does not exceed it cannot raise the maximum,
so the largest value stays exact. With `--full`, every
graph is searched in full. Orders 4 to 18 ran with every graph searched in
full.

For the best signing found, $\|A_s\|\le2\sqrt2$ holds exactly when
$8I-A_s^2$ is positive semidefinite. That matrix has integer entries, and the
script checks it with an exact $LDL^\top$ factorization over the rationals.
Every one of the 7,875,918 graphs passes.

A graph is Ramanujan here when every eigenvalue of its unsigned adjacency
matrix other than $\pm3$ lies in $[-2\sqrt2,2\sqrt2]$. These graphs pass too,
so the open Ramanujan case has no counterexample on at most 22 vertices.

## Reproduce

The scripts need Python 3 with NumPy, and nauty's `geng`.

```sh
for n in 4 6 8 10 12 14 16 18; do
  geng -cq -d3 -D3 $n | python3 bilu_linial_census.py --full > census-$n.txt
done
geng -cq -d3 -D3 20 0/2 | python3 bilu_linial_census.py > census-20-0.txt
geng -cq -d3 -D3 20 1/2 | python3 bilu_linial_census.py > census-20-1.txt
for r in 0 1 2 3 4; do
  geng -cq -d3 -D3 22 $r/5 | python3 bilu_linial_census.py > census-22-$r.txt
done
python3 xu_small.py 0 0
python3 xu_small.py 1 0 10
python3 xu_small.py 0 1 10
python3 xu_seed_response.py
for k in 1 2 3 4 5 6 7 8 9 10 11 12; do
  geng -cq -D3 $k | python3 padded_cores.py
done
```

Each run prints one line per graph and a summary with the largest $s(G)$ to
standard error. Order 20 took about 25 minutes in two shares. Order 22 took
one to two and a quarter hours per share in five shares. The shares run
independently, so their summaries combine by sum and maximum.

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
maxima at orders 20 and 22 rely on the local search only through the
pruning rule, which never skips a graph that could raise them.

[xu]: https://arxiv.org/abs/2609.15591v4
[every]: https://arxiv.org/abs/2611.37383v1
