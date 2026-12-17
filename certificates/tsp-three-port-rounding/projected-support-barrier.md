# Cost and coordinate barriers to cubic support as a universal metric carrier

This concerns a proposed proof route for the symmetric metric Held–Karp
4/3 conjecture, not the conjecture itself. A coordinate-preserving
cubic reduction would use a law of 3-edge-connected support graphs with
expected projected edge counts at most 3x/2, then apply an ordinary
8/9 cover. Fibers may comprise zero-cost clones. Any 3-edge-connected
support projects to a 3-edge-connected spanning multigraph on the
original vertices because each projected cut pulls back to a cut.
A weaker cost-only route would require the projected support cost at
most (3/2)c(x). Both fail even when max x_e<=2/3.

## Exact bounded-aspect-ratio ten-point metric

Use two shores of five vertices, four labeled ports and a center per
shore. Cost one within a shore, 1-epsilon on the four disjoint
like-labeled port seams, and 1+epsilon on the other cross edges, with
0<epsilon<=1/2. This is a strict metric: a two-edge path on distinct
vertices uses at most one cheap edge, so has cost >=2-epsilon >=
1+epsilon. The capped feasible vector x assigns 5/18 to each
within-shore port pair, 1/2 to each center-port edge, 2/3 to the four
cheap seams and zero elsewhere. All degrees are two. If a shore
contributes a ports to a cut, its internal cut contribution is at
least (5/18)a(4-a)+(1/2)min(a,4-a); for interior a=1,2,3
this is >=4/3. If both shores have interior a, the cut is ample.
If exactly one does, crossing seam contribution is at least 2/3.
If neither does, distinct all-in/all-out portal choices contribute
8/3, while equal portal choices in a nontrivial cut separate at
least one center from all its ports, contributing two. Thus x
is subtour feasible. Its cost is 10-(8/3)epsilon.

For any spanning 3-edge-connected multigraph omit loops, write
m=15+s and d(v)=3+delta(v). Then s>=0 and sum delta=2s. The
two-vertex cut at the endpoints of any designated cheap seam implies
its multiplicity r<=floor((3+delta(u)+delta(v))/2), which is at most
1+delta(u)+delta(v). The cheap seams are disjoint, so cheap count
<=4+2s. If s>=1 the cost is at least
    15+s-epsilon*(4+2s) >= 16-6epsilon.
If s=0 the multigraph is cubic, all cheap edges are simple, and
the five-vertex shore cut has odd size >=3. Its discount relative
to baseline 15 is at most 3epsilon: either the cut uses only three
edges, or it uses at least five and has a noncheap cross edge.
The cubic cost is therefore >=15-3epsilon. Both bounds are attained
by fixed graphs. For the cubic bound take K_(2,3) in each shore,
using the three degree-two vertices as cheap seam ports, and join
these by the three cheap edges; this is a three-sum of two K3,3
torsos. For the 16-edge bound take within-shore edge lists (labels
0,1,2,3 are ports and 4 is the center)
  left 03,04,14,23,24
  right 04,13,14,23,24
and use each cheap seam once, plus a second copy of seams 0 and 1.
The exact cut replay verifies three-edge-connectivity. Hence the
exact optimum 3EC support cost is min(15-3epsilon,16-6epsilon),
which strictly exceeds (3/2)c(x)=15-4epsilon for 0<epsilon<1/2.
For coordinate domination the obstruction is simpler: total
expected degree cannot exceed 3 at any vertex, hence all outcomes
are cubic; each cheap seam then must appear exactly once, forcing
a forbidden even cut of the odd five-vertex shore.

The optimal subtour value is actually 10-4epsilon: each x_e<=1 by
the vertex-pair subtour cut, so the four discounts are at most
4epsilon, and a Hamilton cycle uses all four and no expensive
seam. For example use L0,R0,R4,R1,L1,L4,L2,R2,R3,L3 in order
and close to L0. At epsilon=1/2 the metric has aspect ratio 3,
Held–Karp value and tour optimum 8, and min 3EC support cost 13.
This is not a 4/3 counterexample: the metric has an optimal tour
already attaining its LP.

## Classical larger gap survives the coordinate cap

The odd-k cycle cut-LP gap is classical; see Gabow, Goemans,
Tardos and Williamson, [Approximating the Smallest k-Edge Connected
Spanning Subgraph by LP-Rounding, section 5](https://math.mit.edu/~goemans/PAPERS/GabowGoemansTardosWilliamson-2009-SmallestKEdgeConnected.pdf).
The following embeds that simple obstruction in a capped optimal
solution, so the bounded-coordinate premise is not a remedy.
Use an N-cycle of clusters of three vertices. Within each cluster
the distance is eta in (0,1); between clusters it is their unit
cycle distance. This is a strict metric. Assign 2/3 to the three
internal edges of each cluster and 1/3 to one fixed bijective
matching between every two adjacent clusters. Then all degrees
are two. Any cut splitting at least two clusters gets >=8/3
internally; if precisely one splits, its internal 4/3 is
supplemented by >=2/3 from the two adjacent links to unsplit
clusters. If none splits the original unit-capacity cycle cut has
size >=2. Thus x is feasible at cap 2/3. Every subtour point has
total mass 3N and intercluster mass >=N by summing cluster cuts,
so the optimum is N+2N*eta, attained both by x and by a tour
visiting each cluster consecutively. Any projected 3EC graph can
be routed on original cycle edges, preserving cut lower bounds
and with no larger cost. The resulting multiplicities satisfy
m_i+m_j>=3 for every distinct pair of cycle edges by interval cuts,
so total >=2N-1. The support/HK ratio is at least
(2N-1)/(N+2N*eta), arbitrarily close to 2. The standard classical
cycle obstruction therefore already rules out the metric
cost-only reduction, and the bounded-aspect ten-point witness
and capped-coordinate variant specify refinements rather than a
new approximation record.
