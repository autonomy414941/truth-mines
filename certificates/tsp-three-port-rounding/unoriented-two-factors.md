# Two unoriented factor cycles with one cut of mass two

Let x be degree-two on a support consisting of two vertex-disjoint
cycles and edges between them. Suppose the total cross mass is two.
For each internal cycle write h=1-x on its edges. The internal
degree equations imply sum(h)=1 and the seam mass at a vertex
equals the sum of h on its two incident internal edges. Assume
on each cycle that max(h)<=3/5 and the sum of its two largest
entries is at most 4/5 (in particular this holds when all internal
x>=3/5). Then there is a connected spanning Eulerian law with
expected use at most 4x/3, exactly x on the seams. Neither cyclic
orientation, port separation, matching seams, nor even cycle
lengths are needed.

Choose one of the two cycles with probability 1/2. Open it at an
edge sampled by h; at each endpoint sample a seam from its
conditional x distribution. Use both sampled seams once. Each
seam is sampled with probability exactly x because its chosen
side port is an endpoint with probability equal to its incident
seam mass. The opened cycle is internally connected and has
edge-use marginal 1-h=x.

In the other cycle, the seam endpoints specify an odd incidence
set with two or zero vertices. The two complementary internal
odd-edge possibilities give two modes indexed by their *even*
edge sets D. For H=sum_{e in D} h_e, set t_D=(2-H)/3. The two
probabilities add to one. Place one copy of every odd edge and
two of every even edge, except omit at most one even edge.
For each e in D allocate (5h_e-H)_+/6 probability to omitting e.
This is exactly the omission demand associated with use at most
(5/3)x: pre-omission usage equals 1+t_D at e. The omitted side
may be empty, in which case no demand is allocated.

To see that these demands fit in t_D, let S be the sum of the
h-values with positive demand and k their number. We need
5S-kH<=4-2H. For k=0 the assertion is immediate; for k=1 use
5S+H<=3+1=4; for k=2 use S<=4/5; and for k>=3 use
5S+(2-k)H<=(7-k)H<=4. Use any excess mode mass without omission.
Both internal pieces remain connected spanning paths or cycles;
the two sampled seams glue them into a connected Eulerian
multigraph even when they meet at the same far endpoint.
Averaging the two choices of opened side gives x/2+5x/6=4x/3
for every internal edge. The companion exact nonmatching fixture
uses cycles of lengths five and six.

## Fixed boundary obstruction with the same x

Take two identical n-cycles for any even n>=6, with a matching
between corresponding vertices of weight 2/n and factor edges
of weight 1-1/n. In fact x is a convex mixture of Hamilton cycles:
choose two *adjacent* matching edges uniformly and open the
corresponding adjacent edge on both cycles. If instead a
boundary rule chooses two antipodal matching seams uniformly,
the seam marginals are still exactly x, but on each factor both
parity classes have n/2 edges. An internally connected completion
must use at least n/2+2(n/2-1)=3n/2-2 internal copies, strictly
above the 4/3 budget of 4(n-1)/3. Thus the marginal feasibility of
a fixed seam law does not imply that it can be lifted. This is a
boundary-law obstruction, not a statement about the rounded
optimum.

## Removing the deficit condition altogether

For each vertex v make states v_H and v_S. For an internal edge
uv, put arcs u_H->v_S and v_H->u_S, each of flow h_uv/2.
For a seam edge, put arcs u_S->v_H and v_S->u_H, each of flow
x_uv/2. This is a nonnegative circulation by the degree
equations, and can be decomposed into positive multiples of
simple directed circuits. A circuit uses k internal transitions
in each factor and 2k seams. Give every occurrence flow 1/k
in its direction, and sum directions to recover its ray h and
seam mass. Normalize the coefficients of the ray decomposition
to sum to one using the total h-mass in either factor.
An individual internal edge is used at most twice (once in
each orientation). Thus h<=1 even in each normalized ray:
when k=1 there is only one internal occurrence per factor.
The reconstructed x obeys degree two and sum of h one in each
factor. It is cut feasible: two split factors each contribute
at least one internally (deficit sum one); if just one factor
is split, take the cut side not containing the whole other
factor and use that its induced edges form paths with weights
at most one; if neither is split the cut value is two.

For each ray, for k=1 open both factors at their marked edges
and join the paths via the two seams. For k>=5 the deficit cap
above applies since each mark contributes at most 2/k. For
k=2,3,4 with all marked occurrences distinct, the forced path
certificates of the oriented winding case apply after splitting
any vertex shared by consecutive marked edges into two copies
joined by a zero-length compulsory path. The original vertices
are restored by contracting those forced edges; connectivity
and Euler parity are preserved. In any ray, an unmarked path
of positive length can be compressed to one compulsory edge
and expanded at its assigned multiplicity; the ray budget of
all path constituents is one.

At k=2 with a repeated mark on each side, each h=1 mark is
deleted and leaves a compulsory path. The seam mass has
marginal one at each endpoint of the two paths. Every 2x2
nonnegative matrix with these row/column sums is a mixture of
perfect matchings, yielding a Hamilton law at x. If just one
side repeats, its two h occurrences are in opposite directions.
Thus the adjacent endpoint pair of each of the other side's
two marks connects to a single endpoint of the compulsory
path, and the marks correspond to opposite path endpoints.
With probability 1/3 use one of the two adjacent pairs with
equal probability, open its mark, and double the compulsory
path on the repeated side. With remaining probability use a
cross pair, one endpoint from each mark, choosing uniformly
between the two pairs that separate the marked edges into
opposite parity arcs. These two choices use each mark endpoint
once; if the marks meet, treat their endpoint occurrences
separately and contract the zero-length gap afterwards.
Traverse the repeated-side path once. On the other side
equiprobably choose which arc is odd and omit the one marked
edge on the even arc. The unmarked paths on that side use
1 in adjacent mode and 3/2 in cross mode, giving 4/3.
Each nonrepeated mark has marginal 1/2; seam marginals are
1/2 per occurrence; the repeated-side path has usage 4/3.

At k=3 when a mark repeats, and k=4 when two marks repeat in
one factor, use the compact repeated-winding certificates.
Every occurrence partition within a factor consists of
singletons and pairs, with the two occurrences in a pair
traversed in opposite directions. Choose the cyclic order and
orientation of distinct marks in each factor and attach seams
between successive normalized circuit occurrences. A gap
between marks becomes a compulsory edge, including an
artificial edge to contract when the original gap is empty.
The verifier generates all occurrence matchings and cyclic
orders/orientations and independently computes the orbits by
renumbering the two factor cycles from either end of each mark.
There are 8 and 69 orbits, respectively, for which the exact
Euler laws satisfy coordinate cap 6/5 and contain all compulsory
edges. If k=4 with at most one repeated mark in each factor,
the largest deficit is at most 1/2 and the two largest sum to
at most 3/4, so the analytic cap already applies.

Combining the ray laws proves the 4/3 coordinate guarantee on
the entire unoriented two-factor face with seam mass two.
This does not assert that a quotient with three or more factors
can be treated by the same circulation decomposition: an
individual circuit can then omit factors.
