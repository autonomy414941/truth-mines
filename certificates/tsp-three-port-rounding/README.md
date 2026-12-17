# Three-port subtour rounding over cubic quotient graphs

**Scope.** Let Q be a finite simple connected bridgeless cubic graph.
Replace a vertex by a block with three distinct ports and four, six, eight, ten or twelve
internal slots, paired by prescribed unit edges. Each block has a
nonnegative residual vector y of degree one on every slot and zero on
the prescribed edges. Its internal LP vector x is y plus the prescribed
unit edges. A cut of a proper nonempty subset of the block must have
x-capacity at least 1 when it separates ports and at least 2 otherwise.
Join corresponding ports along each edge of Q by a unit link. Prescribed
internal edges and outer links may be independently subdivided into
unit paths. Different block sizes may be mixed.

**Result.** For every choice of real local weights satisfying the displayed
conditions (real weights through eleven slots, and half-integral weights
for the thirteen- and fifteen-slot blocks), there is a distribution of connected spanning Eulerian
multigraphs with mean edge loads at most four thirds of the displayed
subtour point, coordinate by coordinate. For a metric with an optimal
subtour point of this form, shortcutting gives the four-thirds gap bound.
This neither bounds all half-integral points nor decides the general
four-thirds conjecture.

**Unbounded closure.** [Port insertion](port-insertion.md) enlarges any
certified block indefinitely at a port carrying two half-edges and
covers the entire feasible family whose residual half-edges form one
cycle with noninterleaving prescribed unit chords. [Internal-slot
insertion](interior-insertion.md) permits the same enlargement at a
slot carrying a prescribed unit edge and two residual half-edges,
even for an arbitrary real robust law. This is an
analytical closure, not a larger finite enumeration.

**Unbounded crossing examples.** [Braided path blocks](braided-paths.md)
have path-shaped chord intersection graphs of arbitrary length; the
padded examples are not reducible by single-slot insertion in reverse.
[Bidirectional transfers and leaf reversal](braided-internal-port.md)
cover every feasible port placement on the standard braided word.
A 36-city strict metric built from their base blocks has a unique
half-integral optimum with a degree cut outside the two cited subclasses.

## Reduction to local certificates

For a block, let an even port designation be chosen uniformly among
the three ports. A local certificate gives a connected spanning
multigraph conditional on this designation, odd at exactly the two
other ports. In the aggregate, the expected internal multiplicity is
at most four thirds of x. The verifier charges prescribed unit edges
one in odd states and two in even states regardless of their printed
multiplicity. Thus a unit edge can be subdivided: a printed odd edge
uses its path once, a doubled edge uses its path twice, and an omitted
edge uses two copies except for one omitted segment. The remaining
fragments are attached to existing endpoints, preserving connectivity.
Feasible points that are convex combinations use the same mixture of
local certificates conditional on each port designation.

For global gluing, draw a perfect matching M of Q with marginal 1/3 on
every edge. The vector of all 1/3 satisfies the perfect matching
polytope constraints: it has degree 1 and every odd set in a cubic
bridgeless graph has an odd cut of size at least 3. Apply the
[matching polytope theorem](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p125_A1b.pdf).
The matched link at each block defines its even port. Each outer
unmatched path is used once. Contract the cycles of Q minus M; select a
tree of matched links connecting those contracted components. The
selected matched paths use two copies; the others use two except for
an omitted segment. With an unsubdivided matched link, omission simply
means zero copies. All vertices are attached; parity agrees at the
ports, and the walk is connected. An outer segment has mean load at most
(2/3)*1+(1/3)*2. The internal expectation follows from uniform port
designation.

To verify subtour feasibility before subdivision, note every slot has
degree 2 after adding the outer links. A global cut splitting two blocks
gets capacity at least 2 internally; a cut splitting none is a cut
of Q. If only one block is split and its ports are not separated it
contributes at least 2 internally. Otherwise Q with this block's node
deleted is connected: a cut vertex in a bridgeless cubic graph
would have a component reached by only one of its three edges, a
bridge. If no outer link crossed, all remaining blocks would be on one
side and all ports of the split block would be there too, contradiction.
Subdivision of a unit edge preserves degree 2 and feasibility: a
cut separating old slots crosses at least one segment of each old
crossing edge; a cut separating only new slots crosses at least two
unit segments.

[Seven-slot enumeration and proof](seven-proof.md) and
[nine-slot enumeration and proof](nine-full-proof.md) cover the entire
real local region at their respective sizes. The latter checks 62,760
labeled extremes across 240 orbits. It uses the earlier
[half-integral replay](nine-half-proof.md),
[unit contraction](nine-extra-proof.md), and 158 pinned direct
integer laws, including the [eighth-integral example](three-port-nine-eighth.md).
[Eleven-slot half-integral rounding](eleven-half-proof.md) treats all
585 eligible unit-free orbits, with residual-unit contraction covering
the others. It also gives the exact matroid-union test for coupling
three fixed odd-edge states. [Thirteen- and fifteen-slot rounding](larger-half-proof.md)
adds all half-integral blocks at those sizes. The mathematical reductions are written
out, not Lean-formalized.

[The real eleven-slot partial classification](eleven-real-progress.md)
covers the complete region having a residual unit edge. Its integer
orbit count is 1,250 extreme orbits. It also supplies 109 further distinct
non-half-integral unit-free extreme orbits, with strict-metric
exposure on a cubic quotient. That latter search is not exhaustive. The same note proves the
complete real subregion of eleven-slot residual supports of maximum
degree two, including five additional quarter-integral extreme orbits.

The [general local support bound](local-support-bound.md) gives at
most n+m-1 positive residual edges at an extreme with m >= 1 prescribed
pairs. This limits unit-free eleven-slot supports to fourteen edges
and removes any need to search larger supports.

[The twelve-edge enumeration](eleven-excess-one-enumeration.md)
covers 2,803 unit-free extreme orbits, [the thirteen-edge
enumeration](eleven-excess-two-enumeration.md) covers 8,727,
and [the fourteen-edge enumeration](eleven-excess-three-enumeration.md)
covers all 7,593 maximal-support extreme orbits. These exhaust all
real eleven-slot blocks together with the preceding smaller-support
and unit-chain results. An [explicit maximal support example](fourteen-port-triangle-example.md) has all three port-triangle edges
positive and exactly saturates the rounding budget. The
[tight-pair structure](eleven-fourteen-tight-pairs.md) and its
[fixed-law obstruction](tight-pair-fixed-law-obstruction.md) identify
a remaining difficulty for an analytic recursion to larger sizes.


[Diagonal pair refinement](diagonal-pair-lift.md) gives a sharp
fixed-law lifting criterion, applies to unequal real diagonal
weights, and can be iterated to arbitrary depth once a split is
admissible. The exact mixed-weight seed creates new edges of
weights 1/5 and 4/5 at every expansion, not only at the root.


[Four-cell refinement](orientation-four-cell-lift.md) handles
general two-by-two residual bundles, including zero cells.
The exact joint boundary-law criteria give universal lifting
over two regions, with a matching obstruction for the abstract
type bounds outside the regions. In particular both diagonal
orientations having total mass at least 1/4 suffices. An
all-positive asymmetric example gives an actual fixed-law
obstruction outside this range. This does not obstruct freely
choosing a different law on the expanded block.


[Thirteen-slot two-factor residual supports](thirteen-two-factor.md)
are covered for all real weights. The additional 176 non-half-integral
extreme orbits are quarter-integral and have exact three-state laws.
[The maximal-support hierarchy](maximal-support-merge-tree.md)
gives a binary tree of tight whole-pair unions at every maximal
support. Near maximal support it bounds the arity of the merges
when the projected forest mass is full. An actual [ternary prism obstruction](ternary-prism-obstruction.md) shows a failure of
preserving a fixed exterior law while keeping a connected interior,
not a failure of local four-thirds rounding.


[Thirteen slots through fourteen residual edges](thirteen-support-fourteen.md)
are now covered at every real weight. The smaller-block cases,
53,443 universal pair contractions, and 33,961 checked irreducible
laws exhaust the 87,404 non-half-integral fourteen-edge orbits.

[The full equal ternary prism criterion](ternary-prism-full.md)
characterizes fixed-law connected lifts by the three exact
exterior discrepancy bounds. It includes an actual Hall obstruction
to choosing an attachment matching for an arbitrary fixed law.
[Equal complete prisms of arity at least four](equal-prism-arity.md)
instead permit every robust exterior law and iterate without a
law-selection condition.


## Comparison and review question

- [Boyd–Carr](https://doi.org/10.1016/j.disopt.2011.05.002) includes a
  four-thirds theorem for triangle points. The printed local classes
  here also have half pentagons and heptagons, and quarter-integral
  examples. A concrete unique LP optimum with half edges forming
  7-cycles lies outside the triangle-point theorem.
- [Jin–Klein–Williamson](https://arxiv.org/abs/2211.04639) proves
  four-thirds for half-integral cycle-cut instances and asks about
  extending the class. The proof here uses a cubic quotient and a
  three-port parity interface, rather than assuming an all-cycle-cut
  hierarchy. It applies to the stated real seven- and nine-slot points.
  [Two 28-city strict metric witnesses](literature-separation.md)
  establish separation from the two cited subclasses, including a
  unique half-integral optimum whose hierarchy has a degree cut.
- [Cook–Hougardy–Petrich v5](https://arxiv.org/html/2603.12995v5#S3)
  verifies finite-size bounds up to 16 cities generally and 18 cities
  for half-integral extreme points; our computations are local and are
  glued into graphs with no bound on total city count.

Early review is requested on whether the explicit subclass separation
and the
exact local real-weight theorem with robust subdivision advances that
literature enough to meet the repository's per-result significance bar.
No priority or strict separation claim is made here.

## Sparse complete-bipartite column refinements

[The bipartite-prism argument](bipartite-prism.md) extends the arbitrary-law
lift to balanced complete-bipartite columns with at least two vertices in
each part and one-vertex-unbalanced columns with at least four vertices
in their larger part, including specified nonuniform real horizontal
weights. Its projected connected parity laws use prescribed-degree
bipartite trees and exactly checked small motifs. The resulting feasible
supports need not be extreme points. The [bounded-deletion refinement](bipartite-prism-deletions.md)
uses degree-preserving swaps in spanning trees to retain each edge budget
when the complete bipartite columns have a bounded-degree forbidden graph.

## Recoupling exterior laws on cycle columns

[Cycle-prism recoupling](cycle-prism-coupling.md) preserves the two
sets of exterior edge marginals for the one-incidence-per-column
interface, gives a general parity-overlap condition for several
incidences, and identifies exactly when a fixed rotation-invariant
law can be lifted. An explicit nonrotation witness shows why the
total-cost test without the edgewise constraints is insufficient.

## Simultaneous coupling on a quotient Euler tour

[Quotient coupling](cycle-prism-quotient-coupling.md) transfers an
edgewise four-thirds Euler law from a quotient to mixed-size
two-column cycle atoms with arbitrary rectangular seam transports.
A single Euler traversal synchronizes the seam labels even at
branching and revisited atoms. The starting quotient Euler-law
hypothesis is essential and does not resolve the general gap.

## Articulation chains and a mixed-path formulation

[Articulation recoupling](articulation-prism-recoupling.md) rounds
a class of noncycle prisms via their block chain, including every
subtour-feasible cactus prism with an articulation. The internal
blocks need a mixture of path and Euler modes rather than a
pure path approximation.
[The mixed-path equivalence](mixed-path-four-thirds-equivalence.md)
shows that the universal form of that two-terminal condition is
equivalent to the four-thirds conjecture. The standard two-rail
pure-path lower-bound instance itself has the required mixed law.

## Canonical laws at narrow-cut terminals

[Canonical terminal laws](canonical-mixed-theta.md) preserve the
fractional terminal label distribution in both odd and even modes,
using a single edge once or doubled. They apply to cactus and theta
cores of arbitrary arm length and can therefore glue across tight
path cuts. Independent replay checks the shortened building blocks;
the structural reductions restore arbitrarily long mandatory runs.

## A cycle-rank three canonical family

[The K4 core extension](canonical-mixed-k4.md) permits one
arbitrarily subdivided arm with nonunit weights and arbitrary
unit subdivisions on all other arms. The theorem uses exact
aggregate deficit vertices and respects every unit core edge
in every certified state. A fully positive counterexample
shows why the simpler core-Hamilton decomposition does not
suffice even with one subdivision.

## Canonical Hamilton-core laws and exact core pricing

[The Hamilton-core theorem](canonical-mixed-hamilton.md) gives an
explicit exact law for every path point whose terminal-deleted core
is a convex combination of Hamilton paths. The two-path construction
has no exchange-distance bound and covers every unit edge in every
state. [Core pricing](canonical-mixed-pricing.md) gives a necessary
and sufficient cost inequality beyond this class, and shows that
simple narrow-cut requirements never obstruct its labels.

## Replay

From the repository root:

```sh
python3 -E -B -O tools/verify_certificates.py certificates/tsp-three-port-rounding --tier standard
```

Replay uses C++20 and the Python standard library, exact rational
arithmetic and integer exhaustive search; no optimization software is
needed to replay the checked certificates.

- [Arbitrary four-regular factor quotients](four-regular-factor-quotient.md):
  a spanning-tree coupling handles the doubled mode without a cactus restriction.
- [Zero-fragment transition transport](zero-fragment-transport.md):
  exact winding-three/four forbidden-pair transport and unrestricted hub
  degrees when the selected adjacent transition partition is Eulerian.
- [Arbitrary even factor quotients](arbitrary-even-factor-quotient.md):
  separate direction trees remove the single-circuit transition constraint,
  with [all-winding forbidden-pair transport](retained-pair-hall.md).
- [Direct weighted four-regular reduction](direct-weighted-four-regular-reduction.md):
  every subtour vector lifts to direct winding-three weighted seams;
  this is a reduction, not a bound for the lifted class.
- [Cubic three-tree cover](cubic-three-tree-cover.md): a sufficient
  partition condition and exact obstructions to stronger alternatives.
- [Cubic tree gluing](cubic-piece-tree-cover.md): one-sided tree
  exchange across three-sums and repeated-colour closure across
  four-sums with pairwise nonadjacent cap pairs.
