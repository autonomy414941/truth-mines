# Logarithmic Hadamard Poincaré inequalities and a unit star ceiling

[Statement](Statement.lean) · [Solution](Solution.lean)

## The first-power wire theorem

The theorem `wire` gives a **unit** star inequality on one graph
of maximum degree three (counting parallel edges) with
$O(N\sqrt{\log N})$ edges for each $N\ge2$. Any $N$ among the chosen labels can carry exterior stalks.
For every placement in any complete CN space there is a vertex whose
total distance to the exterior leaves is at most the total length
of the edges. The vertex may depend on the placement. The graph is
chosen first. The exact graph is the pair of branches in the definition
`branchCost`: roots have one edge to each branch and at most one exterior
stalk, and the interior time slots have at most three incident edges
(counting multiplicity). There are exactly
`|S| + 2(1+3L)|I|` edges, where `N ≤ |I| ≤ 2N` and
`L ≤ K sqrt(log N)`. The right-hand side of `Claim.wire` is precisely
this graph's total edge length, rather than a square-root bound
on its second moment. This is the upper bound only.

The statement uses the standard midpoint inequality CN, which holds
in Hadamard spaces. Larger universes can be handled by closing the
finite configuration under midpoints and then taking metric closure.
The resulting separable space is complete and closed under midpoints
by midpoint contraction. It has an isometric copy in the stated
universe, for example by coding distances to a countable dense set.
Those observations about larger universes are outside the formal claim.
The midpoint-only predicate `CN` used here is stated directly on metric
spaces; `Core.NumberTheory.Transcendence.Schanuel.CAT.Space` instead
requires the existence of comparison points at every chord parameter.
The original proofs derive the needed geometric facts from midpoint
comparison (and completeness when necessary) without assuming an
all-parameter chord API or importing code from another repository.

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
In the resulting simple graph, forgetting multiplicities and loops
retains the distinct outside neighbours, maximum degree at most 52,
and hence a uniform vertex-expansion bound. Since each non-loop edge
occurs at most 52 times and the simple graph has at most 26n edges,
the mean over the listed multigraph edges is at most 52 times its
unweighted simple-edge mean. Thus the same logarithmic estimate holds
for the associated simple bounded-degree graph. This elementary graph
interpretation is not a separate formal theorem, and we do not claim
a simple regular family or the prescribed symmetric-group construction.

## What is new

[Wang and Wu, Theorem 1.1, v1](https://hexagonmath.org/pdf/2612.02768v1)
state a matching lower order for bounded-degree regular graphs,
including regular multigraphs, in one separable Hadamard target.
Tomar gives an upper bound with an
additional factor $\log\log n$ for an explicit family and asks whether
the lower order is attainable. The theorem here is an upper bound
independent of both manuscripts. The construction uses an affine
rank-one walk and an asymmetric recursion. The proof of uniform vertex
expansion by counting permutations is included. No external formal
repository is imported. In the wider quadrilateral target class the
lower order already follows from Tomar's Remark 3.4 and
Corollary 4.4: for a connected graph take the square root of its
graph distance. This is a metric, and its squared diagonals satisfy the
four-point bound by the triangle inequality in the graph metric.
With bounded degree, balls of logarithmic radius with a sufficiently
small constant contain at most half the vertices. Mean squared target
distance is thus of order at least log n, whereas every edge has
squared distance at most one. Wang–Wu is needed for sharpness in
genuine Hadamard targets, not for this larger class.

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

## Independent scope and prior work

The two formal claims use different constructions and control different
moments. The squared-distance construction uses only the quadrilateral
inequality; it does not impose geodesic structure, completeness, or
a center of mass. The first-power construction controls the actual
sum of edge lengths against a common vertex with coefficient one,
not merely the second moment of the same placement.
The scope distinction is important: a uniform first-moment
Poincaré inequality of order sqrt(log n) on a regular graph
would imply a second-moment inequality of order log n for the
same target, by the p=1, q=2 case of the upward extrapolation
theorem already proved in
[UniversalMetricMomentExtrapolation](../UniversalMetricMomentExtrapolation/Statement.lean).
Thus the first-moment diagram construction and the same time-cycle
closure/expansion argument can also give the Hadamard part of
Tomar's question at the right order. We do not formally assert
that extra graph theorem here. The separate squared-distance
proof establishes the wider quadrilateral class without requiring
a CN midpoint, completeness or barycenters.

For the first-power application, Wang–Wu's Theorem 1.1 is a lower bound
on squared Poincaré constants (their proof includes regular
multigraphs in Section 2.3). Their communication consequence and
[Zhou, *Asymptotic Spectral Geometry and the Complexity of Tensors*,
v3](https://arxiv.org/abs/2611.38525v3), Theorems 3.19 and 3.23 motivate
the metric wire obstruction. Those
theorems describe graph costs minimized over auxiliary positions and
the star cost minimized over a common center, respectively. A unit
star inequality therefore certifies at least the unit geometric-median
cost even after the auxiliary positions are minimized. The formal
statement here is the upper bound for a fixed trivalent topology,
not spectral duality, arbitrary tensor restriction, a communication
algorithm, or a Boolean circuit lower bound.
A general moment comparison, such as
[Graph-independent nonlinear Poincaré extrapolation (2026),
Theorem 1.2](https://hexagonmath.org/2612.09531v1), does not by itself
provide the square-root first-power order or the stated unit star
inequality. See also [Mendel–Naor, *Nonlinear spectral calculus and
super-expanders*](https://arxiv.org/abs/1207.4705) for the graph
product framework.

### Matching first-moment scale in the same metric model

[Li and Hong, *All-pairs linear communication on graphs of growing
degree*, v1, Theorem 2.3 and Lemma 6.2](https://hexagonmath.org/pdf/2612.08386v1)
give a direct comparison for the metric upper bound. In their notation,
take a symmetric pair law `alpha` on the edges of an arbitrary finite
trivalent graph (with relays allowed), and the uniform terminal law
`pi` on its N distinct terminals. If a universal unit star inequality
holds, the terminals must be connected: otherwise a real-valued map
constant on each connected component separates terminals at zero
edge cost. Choose an edge uniformly and orient it by an unbiased coin,
so the conditional entropy of its endpoint given its start is at most
log₂ 3, since repeated neighbors do not increase the support size.
The sum of the square roots of the logarithms of the terminal
mass ranks, each weighted by its mass, is bounded below by a positive
constant times sqrt(log N), using just the last half of the ranks
(and directly for N=2).

Applying Equation (7) in their Lemma 6.2 to these laws provides a
placement in a completed Hadamard flag space with mean squared edge
length at most one and mean terminal-pair distance at least
c sqrt(log N). Consequently the sum of edge lengths is at most the
edge count, by Cauchy–Schwarz. For every potential center z, the triangle
inequality gives
```
sum_i d(x_i,z) ≥ (N/2) * mean_{i,j} d(x_i,x_j).
```
Thus a graph satisfying the unit star inequality in all Hadamard spaces
needs at least c' N sqrt(log N) edges. This reasoning concerns the same
metric inequality, degree, terminal set and arbitrary auxiliary
positions as the upper bound, not a conjectural translation from a
circuit model. The lower-order comparison is a deduction from the
cited research draft, not a machine-verified theorem of this package.

The formal theorem supplies the complementary upper bound to the
first-moment scale in Li–Hong's equation (7). In particular, the
triangle inequality and the formal star bound directly give, for
the selected N terminals and every map into a complete CN space,
$$
  E_{i,j}d(x_i,x_j) \le (2|E|/N) E_e d(x_{e_1},x_{e_2})
  = O(\sqrt{\log N}) E_e d(x_{e_1},x_{e_2}).
$$
This is an edge-budget form of the sharp terminal first-moment
Poincaré comparison (as opposed to uniform sampling over all relays).
The graph interpretation of the implicit cost expression and this
elementary corollary are not separate kernel claims. The coefficient
one and vertex hub are normalizations useful for metric graph tests,
not separately optimized asymptotic constants.

For the closest known upper-side comparison, Li–Hong Theorem 5.3,
equation (6), bounds the terminal pair mean in their special flag
class by total wire length for a linear exchange. With Theorem 7.1
this gives an upper comparison in that class with any fixed exponent
greater than one half; their Theorem 8.1 is a vertex-budget reduction
used to obtain that exponent in the relay model. The formal result
instead controls every complete CN target at the endpoint exponent
one half. Neither a squared-distance bound followed by downward
extrapolation (which gives order log N) nor those restricted-target
communication upper bounds give that conclusion.

Other closely related sources are:
[Alman, *Optimal-Size Linear Circuits for the Walsh-Hadamard Transform
and all Finite Abelian Fourier Transforms*, v1, Theorems 1.1–1.2](https://hexagonmath.org/2612.12732v1)
attains the square-root log factor for binary linear Fourier circuits
over the complex field (rational coefficients for Walsh-Hadamard).
Even an endpoint communication upper bound from such circuits and
Li–Hong's transport comparison would control only the specified
flag-space class; it would not establish the present universal
Hadamard metric bound.
[Nunley, *All-pairs network coding from exact Fourier circuits*, v2,
Theorem 1](https://hexagonmath.org/pdf/2612.04518v2)
constructs sparse integer-coded networks at every fixed exponent
greater than one half.
[Dong–Fan, arXiv:2612.20597, Lemma 2.3](https://arxiv.org/pdf/2612.20597)
and
[Mingxun Zhou, *Sub-N log N oblivious sorting and permutation*, v2,
Lemma 6.4](https://hexagonmath.org/pdf/2612.04206v2)
give first-moment placement lower bounds via entropy and simultaneous
placement (the latter under Weak #ETH). These do not supply the
universal upper comparison. No complexity assumption is used in
the present proof. The external lower comparison depends on the
spectral input of Li–Hong's Theorem 2.3 and the entropy input of
their Theorem 6.1.

Prior-art comparison was checked on 2026-12-31 against the cited
primary manuscripts and the publicly indexed literature. No earlier
matching upper bound for either stated metric problem was identified.
The lower comparisons and spectral/circuit consequences are not
presented as formally proved or as a resolution of the parent Boolean
complexity problem. No external formalization has been copied.
