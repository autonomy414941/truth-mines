# Sharp metric wire ceiling and quadrilateral expanders

[Statement](Statement.lean) · [Solution](Solution.lean) ·
[Proof guide](../../../papers/hadamard-ceiling/quadrilateral.md) ·
[Why this arises in circuit lower bounds](../../../papers/hadamard-ceiling/README.md)

## The first-power wire theorem

The theorem `wire` gives a **unit** star inequality on one graph
of maximum degree three with $O(N\sqrt{\log N})$ edges for each
$N\ge2$. Any $N$ among the chosen labels can carry exterior stalks.
For every placement in any complete CN space there is a vertex whose
total distance to the exterior leaves is at most the total length
of the edges. The vertex may depend on the placement. The graph is
chosen first. The [first-power proof](../../../papers/hadamard-ceiling/first-power.md)
includes the diagram, constants, all sizes and the reason the total
wire budget has coefficient one. The [finite checks](../../../papers/hadamard-ceiling/wire_check.py)
include a one-branch counterexample and a counterexample to a direct
square-root inference.

The statement uses the standard midpoint inequality CN, which holds
in Hadamard spaces. Larger universes can be handled by closing the
finite configuration under midpoints and then taking metric closure.
The resulting separable space is complete and closed under midpoints
by midpoint contraction. It has an isometric copy in the stated
universe, for example by coding distances to a countable dense set.
Those observations about larger universes are outside the formal claim.

* [Comparison](Comparison.lean) derives midpoint contraction, the
  quadrilateral inequality and nonexpansive ball projections from CN.
* [Averaging](Averaging.lean) constructs means permitting every
  translation coupling of two lists.
* [RowMixing](RowMixing.lean) proves a dimension-free variance bound
  by induction on the number of rows.
* [Clipping](Clipping.lean) controls the cost of bringing the image
  into a ball by testing the square root of the excess radius.
* [Profiles](Profiles.lean) tracks the movement, means and variances
  of upper bounds on directional lengths.
* [Directions](Directions.lean) averages both direction coordinates
  with two translations.
* [FirstMoment](FirstMoment.lean) deduces the affine first-moment
  bound with leading coefficient one.
* [Quotient](Quotient.lean) preserves the top row and projects any
  number of other bits to obtain the two partitions.
* [Intervals](Intervals.lean) and [Join](Join.lean) prove the
  initial-slice estimates with repeated intervals.
* [LengthScale](LengthScale.lean), [Windows](Windows.lean) and
  [AllSizes](AllSizes.lean) bound the total loss uniformly.
* [Branches](Branches.lean) gives the trivalent conversion, including
  the hub estimate with coefficient one. [Solution](Solution.lean)
  chooses the sizes and closes the theorem.

## The squared-distance theorem

The theorem `optimal` proves the **general existence** part of
[Tomar, *Nearly optimal Hadamard Poincaré inequalities for explicit bounded-degree expanders*, Question 8.1, v2](https://hexagonmath.org/pdf/2612.08893v2).
It gives graphs of unbounded order $n$ with bounded degree, uniform
vertex expansion and
$$
 \mathbb E_{x,y} d(f_x,f_y)^2
 \le C\log n\,\mathbb E_{xy\text{ edge}} d(f_x,f_y)^2
$$
for **every** map into **every** pseudometric satisfying the
quadrilateral inequality. There is one absolute constant and one
graph choice at each stage, made before the target and map. Only
unbounded orders are asserted here. No specific symmetric group
generators are prescribed.

For a CAT(0) target, the comparison with a Euclidean midpoint gives
$d(a,c)^2/4+d(b,m)^2\le(d(b,a)^2+d(b,c)^2)/2$ for the midpoint
$m$ of $a,c$. Add the same inequality at the fourth vertex and use
$d(b,d')^2\le2d(b,m)^2+2d(m,d')^2$. Thus the hypothesis covers all
Hadamard targets, including configurations in the spectral metric
spaces used in wire lower bounds. This geometric interpretation is
separate from the formal theorem, which states the four-point
hypothesis directly. The type universe suffices even for larger
targets by pulling their pseudometric back to the finite vertex set.

One undirected edge is listed for each pair of a vertex and one of 26
permutations. A 2-cycle therefore contributes two parallel edges.
Loops count twice in degree. Every vertex has degree 52, and using
both orientations leaves the edge mean unchanged. The formal
expansion condition counts distinct forward images of every set
of size at most half the graph. There are at least half as many
new neighbours outside any such set as there are vertices in it.
One may forget multiplicities for bounded-degree expansion, with
at most an absolute loss in the unweighted Poincaré inequality.

## What is new

[Wang and Wu, Theorem 1.1, v1](https://hexagonmath.org/pdf/2612.02768v1)
state a matching lower order for every bounded-degree graph, even for
one separable Hadamard target. Tomar gives an upper bound with an
additional factor $\log\log n$ for an explicit family and asks whether
the lower order is attainable. The theorem here is an upper bound
independent of both manuscripts. The construction uses an affine
rank-one walk and an asymmetric recursion. The proof of uniform vertex
expansion by counting permutations is included. No external formal
repository is imported.

### Modules for the squared-distance theorem

* [Rectangles](Rectangles.lean) proves the comparison with coefficient
  $m+1$ by averaging a translated coordinate simplex.
* [Fibres](Fibres.lean) passes to two fibre partitions, with relative
  error tending to zero on the larger one.
* [Paths](Paths.lean) controls the cost of placing repeated copies in
  time intervals with shared endpoints.
* [Construction](Construction.lean) implements the two-child recursion
  using one permutation per time and the time paths.
* [Scale](Scale.lean) proves the loss is at most a factor
  $1+287/q$ in a single large step.
* [Growth](Growth.lean) supplies the sizes and a uniform cost bound.
* [Expansion](Expansion.lean) gives 24 permutations with the stated
  forward expansion by a finite counting argument.
* [Solution](Solution.lean) closes the time paths to cycles, installs
  the expansion layer, normalizes the means and proves the claim.

## Boundary of the formal results

The [tensor and circuit consequences](../../../papers/hadamard-ceiling/README.md),
[general-field construction](../../../papers/hadamard-ceiling/geometry.md),
[full moment and simple degree bounds](../../../papers/hadamard-ceiling/degree.md)
and [additional checks](../../../papers/hadamard-ceiling/check.py)
are separate. Neither formal assertion assumes or proves a spectral
duality theorem or a Boolean circuit separation.
