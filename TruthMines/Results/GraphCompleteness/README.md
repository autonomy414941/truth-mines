# The infinite graph space is incomplete

**Problem 7.2 of [de Boer, Buys and Zuiddam](https://arxiv.org/abs/2404.16763)
has a negative answer.** There is a Cauchy sequence of countable graphs
with clique cover number three that has no limit in the entire graph
space, even allowing uncountable graphs of cardinality at most the
continuum with arbitrary finite clique cover.

The Lean theorem is `spectrum_incomplete` in
[Solution.lean](Solution.lean) (specified as `Claim.spectrum_incomplete`
in [Statement.lean](Statement.lean), using [Incomplete.lean](Incomplete.lean)). It uses the supremum distance over
all spectral points of the infinite graph class. Both its Cauchy
condition and its exclusion of every possible limit pass unchanged
to the quotient by distance zero.

## Construction

As in [GraphSpectrum](../GraphSpectrum/README.md) we store the
distinguishability graph, the complement of the graph in the question.
An edge means a pair must remain distinguishable. In this convention
clique cover becomes proper colouring.

For $k\ge 0$, let $b_k=(k+1)(k+2)$ and $d_k=2b_k+2$. Form a finite
shift graph $S_k$ on increasing windows of length $d_k$. Join two
windows if one is obtained from the other by dropping the first entry
and appending a larger one. Choose the alphabet large enough that
$\chi(S_k)>k$. Indeed an $r$-colouring of windows induces a colouring
of the shorter windows by the sets of colours of all left extensions,
using at most $2^r$ colours. Iteration reaches a complete graph.

Let $X_n$ be the disjoint union, in this convention, of a fixed edge
and the categorical products $K_3\times S_k$ for all $k\ge n$.
The product requires adjacency in both factors. Earlier components
remain as isolated vertices to keep the vertex type fixed.

## Why the tails are Cauchy

Order the alphabet of $S_k$ by a uniformly chosen permutation.
Keep windows for which the least entry in this order is interior.
Adjacent retained windows have the same least entry in consecutive
positions. Colour by the parity of that position. Each window survives
a fraction $b_k/(b_k+1)$ of the choices.

This gives partial homomorphisms from $X_k$ to $X_{k+1}$. Map the
retained part of the removed component to the fixed edge and keep
everything else unchanged. [Cover.lean](Cover.lean) bounds every
spectral evaluation using these maps. The crucial finiteness is that
the number of possible sets of valid maps for a vertex is finite, even
on an infinite graph. Taking products of maps and counting uncovered
sequences of these sets gives a cover of each power with only linear
overhead over the fractional cost.

For every spectral point $F$ we obtain

$$
0\le F(X_k)-F(X_{k+1})\le \frac{F(X_{k+1})}{b_k}
\le \frac{3}{k+1}-\frac{3}{k+2}.
$$

Thus $d(X_m,X_n)\le 3/(N+1)$ whenever $m,n\ge N$.

## Why no graph represents the limit

Two spectral points suffice to exclude a limit.

- The finite-palette fractional cost equals three on every tail.
  A palette defines a profile at each window, consisting of the
  three sets assigned to its three labels. There are finitely many
  profiles. For sufficiently large $k$ two adjacent windows in
  $S_k$ have the same profile. Its three sets must then be disjoint.
- The supremum of fractional costs over finite subgraphs tends to
  two. Every finite image uses finitely many components. The same
  telescoping estimate on the truncation ends at the fixed edge,
  giving an upper bound $2+3/(n+1)$.

For an actual graph the second evaluation being at most two forces a
two-colouring. On a finite subgraph choose a palette of cost sufficiently
close to two. The colours missing both ends of any fixed edge form a
small fraction, so some colour hits every edge exactly once. Compactness
then gives a global two-colouring. This contradicts the first evaluation.

## Related results

[Vrana, Proposition 5.30](https://arxiv.org/abs/2609.31021) models
Cauchy sequences by an abstract semiring completion. The
[Oli Research density counterexample](https://github.com/skishore23/Oli-Research/blob/HEAD/conjectures/graph-spectrum-accumulation/DENSITY.md)
separates one infinite graph from all finite graphs using a shift graph,
a categorical product and two spectral extensions. The proof here uses
finite shift graphs of increasing window length, assembled into tails
with summably small deletion costs. It rules out all infinite graph
limits. The sequence itself consists of infinite graphs. Whether every
Cauchy sequence of **finite** graphs has an infinite graph limit is a
separate question.
