# Boundary recoupling for two-column cycle prisms

Take two copies of the k-cycle, k>=3, with horizontal weight
(k-1)/(2k) and a unit edge between each pair of corresponding
vertices. Join each vertex to one common outside vertex by an
attachment edge of weight 1/k. Consider exterior laws that always
use exactly one attachment in each column, once. The two attachment
indices may coincide. Write mu and nu for their one-column
marginals. Robust attachment budgets are exactly
mu_i,nu_i<=4/(3k). The result concerns this two-incidence
interface; it does not preserve a more detailed joint law with
another atom's internal state.

**Toward general metric TSP:** a sparse cycle atom can fail for
a prescribed correlation even when all exterior edge marginals fit.
Recoupling repairs that failure without changing either set of
exterior edge marginals. General degree atoms may need more than
two boundary incidences, whose simultaneous recoupling is open.

## Feasibility and projection

The fractional graph is subtour feasible. A cut with at least two
vertical edges already has weight at least two. If exactly one
vertical edge crosses and both column subsets are nontrivial, the
two horizontal cut loads total at least 2(k-1)/k>=1. If one
column subset is trivial, the other is a singleton or co-singleton,
with horizontal load (k-1)/k and at least 1/k on an attachment
edge. If no vertical edge crosses, the column subsets coincide;
when that subset is nontrivial, the horizontal load is at least
2(k-1)/k and at least 2/k crosses on the stars. In the nontrivial
remaining case, both column subsets are empty or both full and
the outside vertex is separated by total star load two.
Every vertex has fractional degree two.

Contract each unit pair to its index. If the attachment indices
are distinct i,j, they are the projected odd vertices; if equal,
the projected odd set is empty. The projected horizontal bound
on an edge is b=4(k-1)/(3k), twice the bound in one column.
For distinct endpoints, one of the two i-j arcs is odd on every
edge and the other is even on every edge. The exterior vertex
cannot reconnect a disconnected projected horizontal graph,
since both attachments already belong to the component containing
the odd arc. For coincident indices only one projected vertex
can attach outside. In either case a globally connected lift
requires a connected horizontal projection.

Conversely, given a connected projection of the right parity,
choose vertical multiplicities one at all indices when k is odd.
When k is even, choose exactly one vertical edge with multiplicity
two. If the attachment indices differ choose it uniformly among
those two; otherwise choose it uniformly over all k. With this
choice, the desired parity of the horizontal subgraph in the
first column is an even vertex set (one exterior incidence plus
an odd number of odd vertical edges). Split copies of projected
edges into two columns via a T-join in a projected spanning tree,
then use a fair coin between that split and its complement.
Each split yields both column parities: the projected parity is
the xor of the prescribed column parities. The expected load in
each column is half the projected load. Every vertical edge is
present and the connected projection ensures global connectivity.

## Same marginals, feasible new coupling

For k>=4, couple on the diagonal with mass min(mu_i,nu_i) for
each i and couple the remaining masses arbitrarily. The off-diagonal
mass is t=1-sum_i min(mu_i,nu_i)<=1/3, since
sum_i max(mu_i,nu_i)<=4/3. In a diagonal outcome use the whole
horizontal cycle once. In an off-diagonal outcome use a longer
arc once, and use the shorter arc twice except for one uniformly
omitted edge. This is connected and has the required projected odd
set. Its conditional expected projected load on each edge is at
most 2-4/k: the shorter arc has at most k/2 edges, and all other
edges have load at most one. Thus the full expected horizontal
load is at most 1+t(1-4/k)<=b. When k is even the extra vertical
load is at most (1-t)/k+t/2<=1/3. This works for arbitrary
admissible marginals, not just uniform ones.

For k=3, a coupling avoiding all diagonal entries exists by
weighted Hall: each singleton satisfies mu_i+nu_i<=8/9 and
every larger row set has all columns as neighbors. The probability
of any unordered pair {i,j} is 1-mu_l-nu_l>=1/9 for its omitted
index l. Use the two-edge path avoiding the direct edge ij.
Every projected edge load is at most 8/9=b, and all vertical
edges are used once.

## Several exterior incidences when parity laws overlap

For k>=4 assume that the two column marginal laws have a common
boundary mode with the same distribution in both columns, and
conditional on any mode the parity of the exterior incidence count
is the same fixed bit in both columns. Keep each column's full
marginal law, including its mode and its exterior information.
Let t be the average (over modes) of the total-variation distance
of the two conditional parity-set laws. If t<=1/3, a lift is
possible by recoupling these two columns. No bound on the number
of incidences in an exterior state is needed.

Maximally couple the parity sets within each mode and then recover
the two exterior states from their original conditional laws given
mode and parity set. This changes only the coupling of the full
column marginals. The projected odd set is the symmetric
difference of the parity sets, and is always even. When it is
empty, use the projected cycle once. Otherwise there are two
complementary edge parity vectors on the cycle with this odd set.
Choose the vector with at most k/2 even edges, double those even
edges except for one uniformly omitted, and use all odd edges
once. This has the same projected load bound 2-4/k as before,
and is connected. Use all vertical edges once unless needed
to correct the parity of the number of odd vertical edges to
match the mode. If correction is needed, double one vertical
edge chosen uniformly from the symmetric difference, or from
all indices if the difference is empty. Its excess marginal
is at most (1-t)/k+t/2<=1/3 since a nonempty symmetric
difference has at least two indices. The fair column complement
is then unchanged. This condition does not follow from the
marginal attachment-edge budgets for arbitrary exterior states.

## Fixed laws: sharp rotation-invariant test

Suppose the attachment indices are always distinct and their
unordered pair is rotation-invariant, regardless of column
orientation. Let D be their shorter cyclic distance. Given a
connected parity state, the even arc can omit at most one edge.
The least total projected horizontal load is therefore k+D-2
(attained by making the longer arc odd). A necessary condition
to preserve this fixed exterior law is E[D]<=(k+2)/3. It is also
sufficient: use that cheapest arc construction, break ties
uniformly, omit one even edge uniformly, and average using the
rotation invariance of the pair. The horizontal load is uniform,
and the vertical excess for even k is 1/k. The fair complement
then implements a lift of the original whole labeled law.
For even k>=6, the uniformly rotated antipodal pair violates
the bound despite valid exterior marginals. At k=6 the least
horizontal total is 7, whereas the total budget is 20/3.

The total-cost test alone fails without rotation invariance.
At k=7, assign weights 1/6, 1/3, 1/3, 1/6 to the unordered
pairs (0,3),(1,4),(2,5),(3,6), and orient each pair to the columns
fairly. Both marginals are (1,2,2,2,2,2,1)/12, below the cap 4/21.
Each pair has D=3, so the projected lower bound saturates the
total budget. Each state must use the longer arc once, giving
edge (6,0) load exactly one, strictly below the per-edge cap 8/7.
The other edges therefore cannot all fit. A recoupling with the
same marginals chooses one of the six adjacent pairs from 0 to 6
uniformly and orients it fairly. Its projected path already fits
edgewise. Thus the failure is a correlation effect, not a
marginal or fractional-feasibility obstruction.

## Fixed laws more generally: an exact flow criterion

For distinct endpoints, split the unordered-pair probability
between the two choices of odd arc. A choice gives a type of
mass alpha with baseline load one on its odd arc and two on
its complementary even arc. Let L_e be the expected baseline.
We must omit at most one even-arc edge per type, so require
omission demand d_e=max(0,(L_e-b)/2). The fixed law lifts if and
only if an arc split exists such that, for every edge set S,

    sum_{e in S} d_e <= sum_{types whose even arc meets S} alpha.

Indeed this is precisely the supply inequality for the flow
from types to permitted edges. A feasible flow gives how often
to omit each edge, with unused supply retaining the full arc.
Conversely any projected connected outcome can be trimmed to
this baseline/omission form by reducing odd multiplicities to one
and positive even multiplicities to two, preserving both parity
and connectivity. The orientation choices and omissions can be
sampled conditionally on the pair, retaining its original column
orientation and any other exterior randomness in this model.
For even k the unit load excess is at most
(mu_i+nu_i)/2<=4/(3k)<=1/3. The flow criterion here is for laws with distinct attachment
indices; the universal recoupling handles diagonal outcomes directly.

The weighted-cycle support and margin-preserving recombination
here are distinct from the half-integral cycle-cut guarantee
of [Jin--Klein--Williamson](https://arxiv.org/abs/2211.04639);
we do not assert a general three-port composition or a general
integrality gap bound.
