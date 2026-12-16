# Three-port subtour rounding over cubic quotient graphs

**Scope.** Let Q be a finite simple connected bridgeless cubic graph.
Replace a vertex by a block with three distinct ports and four or six
internal slots, paired by prescribed unit edges. Each block has a
nonnegative residual vector y of degree one on every slot and zero on
the prescribed edges. Its internal LP vector x is y plus the prescribed
unit edges. A cut of a proper nonempty subset of the block must have
x-capacity at least 1 when it separates ports and at least 2 otherwise.
Join corresponding ports along each edge of Q by a unit link. Prescribed
internal edges and outer links may be independently subdivided into
unit paths. Different block sizes may be mixed.

**Result.** Suppose every four-internal-slot block satisfies the
above conditions, and every six-internal-slot block is half-integral
or is a convex combination of certified local points (55 saved
non-half-integral orbits are also certified). Then there is a distribution
of connected spanning Eulerian multigraphs with mean edge loads at
most four thirds of the displayed subtour point, coordinate by
coordinate. For a metric with an optimal subtour point of this
form, shortcutting gives the four-thirds gap bound. This neither
bounds all half-integral points nor decides the general four-thirds
conjecture. The complete non-half-integral nine-slot polytope is open
in this submission.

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

[Seven-slot enumeration and proof](seven-proof.md) covers all real
local weights with two prescribed pairs.
[Nine-slot enumeration](nine-half-proof.md) covers all half-integral
local points with three prescribed pairs, using
[unit contraction and the independent sixth-integral example](nine-extra-proof.md).
The mathematical reductions are written out, not Lean-formalized.


The pinned [supplementary certificate data](nine-slot-nonhalf-samples.json)
contains 55 distinct non-half-integral local extreme orbits with no
unit residual edge: 43 of denominator 4, 11 of denominator 6, and one
of denominator 8. These were found by exploratory LP objectives
rather than a complete enumeration. The verifier independently checks
all cuts, extreme-point ranks, support symmetry, parity, connectivity,
and coordinate loads. The [eighth-integral example](three-port-nine-eighth.md)
needs at least six equally weighted states, and six suffice. For further
enumeration, the [nine-slot cut reduction](three-port-nine-cut-reduction.md)
reduces the full local cut rule to 40 inequalities in addition to
the degree constraints.

## Comparison and review question

- [Boyd–Carr](https://doi.org/10.1016/j.disopt.2011.05.002) includes a
  four-thirds theorem for triangle points. The printed local classes
  here also have half pentagons and heptagons, and quarter-integral
  examples; this is not a claim that the full instance classes are
  disjoint.
- [Jin–Klein–Williamson](https://arxiv.org/abs/2211.04639) proves
  four-thirds for half-integral cycle-cut instances and asks about
  extending the class. The proof here uses a cubic quotient and a
  three-port parity interface, rather than assuming an all-cycle-cut
  hierarchy. It applies to the stated real seven-slot points.
- [Cook–Hougardy–Petrich v5](https://arxiv.org/html/2603.12995v5#S3)
  verifies finite-size bounds up to 16 cities generally and 18 cities
  for half-integral extreme points; our computations are local and are
  glued into graphs with no bound on total city count.

Early review is requested specifically on the external class inclusion
relative to Boyd–Carr and Jin–Klein–Williamson, and on whether the
exact local real-weight theorem with robust subdivision advances that
literature enough to meet the repository's per-result significance bar.
No priority or strict separation claim is made here.

## Replay

From the repository root:

```sh
python3 -E -B -O tools/verify_certificates.py certificates/tsp-three-port-rounding --tier standard
```

The verifiers use only the Python standard library, exact rational
arithmetic and integer exhaustive search; no optimization software is
needed to replay the checked certificates.
