# The smallest subcubic partial Petrial counterexample has 31 vertices

Among trees of maximum degree at most three, the smallest order whose
partial Petrial polynomial fails log-concavity is 31. The counterexample
is unique up to isomorphism and is the [tree previously given by AFTD][aftd-tree].
It has a central vertex with three identical ten-vertex branches. In each
branch, the root has a pendant path with
two new vertices and a second child. That child has a leaf and a fork,
whose two children each start a two-vertex path.

Extending a terminal leaf of either path below that fork by any number
of vertices gives a counterexample at every order from 31. The polynomial
along this family is strictly unimodal on its support.

## Exhaustive classification through order 32

| Orders | Unlabeled trees of maximum degree at most three | Failures |
| --- | ---: | ---: |
| 1–30, combined | 305,411,031 | 0 |
| 31 | 392,658,842 | 1 |
| 32 | 901,842,517 | 1 |

The order-32 witness is the one-vertex extension of the order-31 witness.
The [recorded run](enumeration.csv) gives the per-order counts and the
shapes of the witnesses. Each parenthesis pair represents a vertex, and
immediately nested pairs represent its children. The counts agree with
[OEIS A000672][tree-counts] at every order.

[The enumerator](enumerate.cpp) builds rooted branches from unordered
multisets of zero, one, or two smaller branches. For each order it then
uses the centroid decomposition. Moving across an edge toward a
component with more than half the vertices strictly decreases the size
of the largest component, so the walk reaches a centroid. If a centroid
has a component of exactly half the order, the opposite endpoint is also
a centroid. Every other vertex has a component toward that edge with
more than half the vertices. Such a tree is determined by the unordered
pair of rooted halves. Otherwise, every component at the centroid is
smaller than half, and every other vertex has a component toward the
centroid with more than half the vertices. Such a tree is determined by
the multiset of branches at its unique centroid. These two cases
enumerate every tree once up to isomorphism.

The enumerator evaluates the [two-state corank recurrence](README.md#lean-verification-for-one-path)
with integer arithmetic. Its polynomial coefficients count diagonal
choices and are bounded by $2^n$ on an $n$-vertex tree. The comparisons
of coefficient products use 128-bit integers. The support is an
interval because flipping one diagonal entry changes the corank by at
most one and the graph of diagonal choices is connected.

The small-order check compares the actual isomorphism classes through
order 12 with a generator that attaches one leaf at a time and
canonicalizes over all roots. It independently recomputes every
coefficient through order 12 using leaf deletion. Through order 8 it
also computes the ranks of all diagonal perturbations directly.

## Arbitrarily long single-path extensions

The order-31 corank coefficients, from corank zero upwards, are

```text
560820429  876263103  530790732  156016800  22309128  1274976  8416  64
```

Deleting the chosen leaf gives coefficients $742144,7136,64$ at
coranks 5, 6, and 7. Both polynomials have degree seven. The
[leaf-extension recurrence](README.md#proof) gives normalized
coefficients $c_i=[t^i](C_T+xC_{T-v})$ for some $x\in[0,2]$ at
each path length. The deficit at corank six is

$$
c_5c_7-c_6^2=10769408+8982528x-3425280x^2.
$$

It is concave, and its values at $0$ and $2$ are $10769408$ and
$15033344$. Thus it is positive throughout the interval. Each
adjacent difference of coefficients is affine in $x$, and their
signs at both endpoints give the unique mode at corank one.

[Lean](../../TruthMines/PartialPetrial/PathExtension.lean) checks the
order and the deficit inequality for the rooted-tree recurrence at
every extension length. The axiom audit passed with Lean 4.33.1 and
the standard axioms. The lower bound of 31 and both uniqueness
claims come from the C++ enumeration. The connection from the corank
recurrence to the matrix definition follows from the
[linear algebra argument](README.md#lean-verification-for-one-path).

## Reproduce

Run from the repository root with a C++20 compiler supporting OpenMP
and 128-bit integers. The full run checks about 1.6 billion tree shapes.

```sh
g++ -std=c++20 -O3 -fopenmp experiments/partial-petrial-trees/enumerate.cpp -o /tmp/petrial-enumerate
python3 -B experiments/partial-petrial-trees/verify_enumeration.py /tmp/petrial-enumerate
python3 -B experiments/partial-petrial-trees/minimum_certificate.py
OMP_NUM_THREADS=5 /tmp/petrial-enumerate 1 32 > /tmp/petrial-counts.csv
diff -u experiments/partial-petrial-trees/enumeration.csv /tmp/petrial-counts.csv
lake build TruthMines.PartialPetrial.PathExtension
python3 tools/verify_lean.py --json TruthMines/PartialPetrial/PathExtension.lean
```

The Python certificate rechecks the recorded tree counts, the witness
coefficients by leaf deletion, the isomorphism at order 32, and the
polynomial inequalities needed for the single-path family.
To compare with the prior witness, download the [pinned AFTD candidate][aftd-tree]
and pass its local path as `--aftd-candidate` to the certificate.

## Prior work

[Feng and Yan][feng-yan] stated the log-concavity question. AFTD
reported a [36-vertex example][aftd] and published a [Lean theorem
for the 31-vertex example][aftd-theorem] on 2026-11-22. The thirty
edges of its [candidate graph][aftd-tree] agree exactly with the
edges from the order-31 enumeration. Its theorem establishes existence
at order 31. The exhaustive classification here gives the lower
bound and uniqueness at orders 31 and 32. Applying the single-leaf method
from [TrureTuring issue #27651][trureturing] to AFTD's 31-vertex tree
gives a counterexample at each higher order. The
[three-path family](README.md) starts at order 33.

[tree-counts]: https://oeis.org/A000672
[feng-yan]: https://arxiv.org/html/2611.07503v1
[aftd]: https://rainwangphy.github.io/aftd-platform/blog/2026-11-17-op-1239/
[aftd-tree]: https://github.com/rainwangphy/aftd-platform/blob/82a31943662cb4f0379326c3aef0b9e4d0fd929d/lean/AFTD/Kb/Tcs/Op1239Candidate31.lean
[aftd-theorem]: https://github.com/rainwangphy/aftd-platform/blob/cbd5dd269d091796112d499b01ed55040eee6fae/lean/AFTD/Kb/Tcs/Op1239SubcubicTreeCounterexample31.lean
[trureturing]: https://github.com/the-omega-institute/trureturing/issues/27651
