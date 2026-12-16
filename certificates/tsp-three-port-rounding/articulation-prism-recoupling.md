# Articulation-chain prism recoupling

Consider two identical copies of a connected simple weighted graph W
on k>=3 indices. Join corresponding vertices by unit edges, and
each copy of index i to one common exterior vertex by weight
gamma_i=1-deg_w(i)>=0. Assume sum gamma_i=1 and that this full
point is subtour feasible. Assume W has an articulation. In an
exterior state use exactly one edge in each copy, once, and give
their index marginals mu and nu, with mu_i,nu_i<=4gamma_i/3.
The two indices may be recoupled; keeping the original joint law
is not claimed.

The block-cut tree of W is a path. Double the edge weights of each
internal block and regard its articulation vertices as terminals.
For an end block, double its edge weights, and augment it with a
new terminal adjacent to its non-articulation vertices of edge
weights 2gamma_i; the other terminal is the articulation. These
vectors are feasible path subtour points. Assume that the two augmented end vectors are convex
combinations of Hamilton paths between their terminals, and that
each internal vector y has a mixed parity law (terminals odd with
probability 2/3, even with probability 1/3) with edge load at most
(4/3)y. Then the prism has a connected Euler lift with every edge charged at
most four-thirds of its fractional value, preserving mu and nu.
In particular this holds if W is a cactus with an articulation;
a cactus here has only bridge and simple-cycle blocks.

This removes the single-cycle support restriction for a family of
noncycle atoms and shows how their boundary can be recoupled along
an articulation chain. The path-vector hypothesis is substantial:
an arbitrary path subtour LP cannot be assumed to have a pointwise
four-thirds bound. The standard metric path relaxation has a known
3/2 lower bound (see also the upper-bound claim in
[The Integrality Gap for Path TSP is 3/2](https://arxiv.org/abs/2612.22861)).
This is not a rounder for arbitrary 2-connected blocks or for the
general metric TSP gap.

## Cut structure and path points

Let Gamma(S)=sum_{i in S} gamma_i. Cutting both copies of S and placing
the exterior vertex on the better side gives the necessary inequalities

    w(delta S) >= max(Gamma(S),1-Gamma(S))

for each proper nonempty S. At an articulation r, consider every
component of W-r. Each has cut weight at least one half; these
weights sum to deg_w(r)<=1. Thus there are exactly two, both have cut
weight and exterior mass one half, and gamma_r=0. A block with
three different articulations would have three disjoint outside
branches each carrying exterior mass one half. Therefore the
block-cut tree is a path. Both end branches have exterior mass one
half; internal vertices have zero exterior mass.

For cuts inside an internal block extend each selected articulation
by including its full branch on the other side of the block. A cut
separating its two articulations then carries original exterior
mass one half and any nonseparating cut carries zero or one.
Consequently doubling the block weights gives cut lower bound one
for terminal-separating cuts and two otherwise, with degrees
one at the terminals and two elsewhere.

For an end block with articulation r, attach a new terminal z'
by weights 2gamma_i and double the original weights. Degree
conditions are immediate. To check cuts take the side S not
containing z'. If r is not in S, its cut weight equals
2w(delta S)+2Gamma(S)>=2, where in the original W one excludes
the whole exterior branch beyond r. If r is in S, take the
original W cut on S together with that entire outside branch;
its exterior mass is 1/2+Gamma(S) and its w-cut is the same
as the w-cut in the block. Therefore the augmented cut,
of weight 2w(delta S)+2Gamma(S), is at least one.
These are the path-subtour inequalities in the claimed cases.

## Couple the two exterior labels and round

Let a,b be the probabilities in mu,nu of an attachment in the
first end. Each belongs to [1/3,2/3] by the two end capacities.
Couple end choices so that the opposite-end probability is exactly
2/3; the feasible disagreement interval is
[|a-b|,1-|a+b-1|], which contains 2/3. Recover the labels given
the chosen ends using the original conditional marginals.

In every internal block use its mixed-law state conditioned on this
shared mode. In particular, if the internal vector is a convex
combination of Hamilton paths, use its sampled path once in odd
mode and twice in even mode. Its expected multiplier is 4/3.
Within an end block,
delete the added terminal from each sampled Hamilton path;
conditioning on its last real index i gives a spanning path
from the articulation to i. Its conditioning probability under
the full path law is 2gamma_i. If there is one exterior incidence,
use its conditioned path; if two, use the union of the two
conditioned paths. This ensures the correct parity at the end
and charges a convex combination of the path-edge loads.
An index i receives total occurrence mass g_i=mu_i+nu_i<=8gamma_i/3.
If zero-incidence states occur with probability z0, select a
conditioned path and double it in those states. Its extra
endpoint occurrence mass can be assigned within the nonnegative
bounds 8gamma_i/3-g_i. Their sum is exactly 2z0, because
the expected attachment count is the mass of one-incidence
states (2/3) plus twice the mass of two-incidence states.
Hence across all states the expected weight of the conditioned
path at i is at most (4/3)(2gamma_i), and every edge of the
end block is charged at most (4/3)(2w_e).

Each projected block is connected. At an articulation shared
by two end blocks or internal blocks, their degrees have the
same parity, namely whether the total attachments are at opposite
ends. Thus the combined projection has exactly the symmetric
difference of exterior parity sets as its odd set. Choose unit
multiplicities all one, doubling a uniformly chosen unit if
necessary to make the number of odd unit edges odd, because each
column has exactly one exterior incidence. The extra unit load
is at most 1/k<=1/3. Use a spanning-tree parity join to split the
projected horizontal edge copies according to the required first
column parity, then fairly complement the split. The second
column parity follows from the projected odd set; each horizontal
copy gets at most four-thirds of its local weight. Positive units
and connected projection ensure connectivity.

## Why every cactus articulation chain qualifies

In a cactus only bridges or simple cycles are blocks. A cycle
block internal to the chain would have two articulations r,s,
each contributing just one half of its incident weight to that
cycle; other vertices have weighted degree one and no exterior
mass. Each of the two r-s arcs alternates weights p,1-p. An
even-length arc must have both its endpoint weights one half
(each is at most one half); the other arc would then have a
zero endpoint weight, contradicting positivity. Thus both arcs
have odd length. Since the cycle is simple, at least one has
length at least three. Use the subset of its internal vertices:
its two equal endpoint weights are strictly below one half
(each articulation has another positive edge), whereas this
subset has exterior mass zero and needs cut weight at least one.
This is impossible. Hence all internal blocks are bridges of
weight one half and have an integral doubled path vector.

An end bridge has doubled weight one and exterior mass one half
at its leaf; the augmented path is integral. In an end cycle
the articulation contributes one half and the other vertices
have total degree equal to their count minus one half, giving
cycle weight (length-1)/2. Every edge not incident with the
articulation has weight at most one half: apply the cut
inequality to its endpoint pair on the end side (the exterior
mass there is at most one half) and expand the degree sum.
Consequently every such edge has weight exactly one half.
The two articulation edges have weights p and 1/2-p, and the
only nonzero exterior weights are at its two neighbors, equal
to the opposite articulation weights. After augmentation and
doubling, this end-cycle vector is the mixture of its two
spanning terminal paths with probabilities 2p and 1-2p.
