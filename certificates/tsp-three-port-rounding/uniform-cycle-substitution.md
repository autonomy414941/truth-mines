# Exactly which uniform vertex degrees admit arbitrary-law cycle substitution?

Fix d>=3. At a vertex of degree d with all incident subtour
weights 2/d, replace the vertex by a d-cycle, keeping one old
edge per new vertex in any specified order and giving new
cycle edges weight 1-1/d. The lifted x is subtour feasible.
Consider the following state-preserving cover template:
retain every multiplicity on the old edges, and sample a
connected spanning internal multigraph on the new cycle,
conditional on the old tour, to recover even degrees and
the coordinatewise 4x/3 cap. The ability to do this for
**every** parent law satisfying the cap holds exactly when
d is four or five. A failure of this template says nothing
about a new parent law or the unrestricted 4/3 conjecture.

## Feasibility of the point

The inserted vertices have degree two. A proper cut
splitting the inserted cycle has internal mass at least
2(1-1/d)>=1. If the old vertices on both sides are nonempty,
contract the cycle to the side incurring the smaller loss
possible from external incidence weights. That loss is at
most one, covered by the internal cut. If all other vertices
are on the same side, cut mass is at least two: for a
nonempty proper subset I of the cycle, its attached edges
plus its internal boundary have total
2|I|-2x(E(I))>=2, because the induced graph is a forest and
every edge has value at most one. Cuts not splitting the
cycle are unchanged.

## Four and five ports

The odd subset of boundary incidences has even size. On the
new cycle there are two complementary parity masks solving
the degree-parity equations; each specifies which internal
edges have odd use. Choose a mask with the larger number of
odd edges. Let t be its number of even edges. For four or
five ports, t<=2. If t=0, use the cycle once. Otherwise
omit one of the t even edges at random and double the
other even edges, leaving odd edges single. It is connected
and spanning, corrects the boundary parity, and has
conditional expected load one on every odd edge and
2(t-1)/t<=1 on each even edge. The cap is one for d=4 and
16/15 for d=5. Ties may be broken uniformly.

There is a nonuniform five-port version: given exterior
weights p_i summing to two, the unique pentagon degree-two
solution has internal edge weights
x_{i,i+1}=p_{i-1}+p_{i-3} with indices modulo five.
If every such weight is between 3/4 and one, the same
conditional load bound proves the cover. The feasibility
proof above still works since a nontrivial internal cut
costs at least 3/2 and the attached-edge total is two.

## Further triangle substitutions after the four-port case

Select the larger parity mask on the square, breaking ties
uniformly. At each new vertex the port weights are
p=(1/2,3/4,3/4). The old edge's odd marginal is at most
2/3 because its total marginal is capped. For either new
square edge with endpoints u,v, take A to be the probability
that precisely u,v have odd incidences, O the probability
of either opposite pair, and D that of all four. Its odd
marginal is 1-A-O/2-D/2. Since the sum of the exterior odd
marginals at u,v is at least 2A+O+2D and at most 4/3, this
internal odd marginal is at least 1/3. At a new vertex z,
the probability of no odd incidence, is at most 1/3:
only the opposite pair excluding that vertex can contribute,
with probability at most 2/3 and with a factor one half
from the mask tie.

For completeness, the triangle substitution replaces a cubic
vertex by a triangle giving edge opposite port i the old
weight p_i. In each odd-pair state use the path excluding
the edge opposite the unselected port. Let s_i be the
probability of that state, and in all-even states use a
doubled path, omitting edge i with an unconditional
probability q_i. The capacity condition is
q_i >= max(0,z-u_i)/2, sum q_i=z,
where u_i=4p_i/3-1+s_i. It holds exactly when
u_i+u_j>=0, z>=-min u_i, and sum u_i>=z, by summing subsets
of the three lower bounds. Here each internal u_i is s_i,
each pair involving the external label has nonnegative sum
by the internal odd marginal >=1/3, the external even
marginal gives z>=1/3-s_external, and sum u_i=2/3-z>=z.
This permits the substitution. It preserves the entire old
parity table at each descendant, with each port retaining
its weight and its label (the triangle edge opposite i
inherits label i). Thus it can be repeated indefinitely.
The HK feasibility argument for this triangle is the same:
each singleton internal cut is 2-p_i>=1, and dominates the
loss from contracting to the appropriate shore.

## Failure at degree three and all degrees at least six

For d=3 use the 2/3-uniform K4. With probability 2/3 choose
a uniformly doubled spoke at a fixed centre and use the
outer triangle, and with probability 1/3 use a symmetric
doubled spanning tree with two spokes and one rim edge.
Every edge has mean 8/9. The centre is always all-even.
A replacement triangle then needs at least three internal
uses, more than its total budget 8/3.

For larger degrees use a wheel with spokes 2/d and rim
weights 1-1/d. It is subtour feasible by the same cycle
cut argument. Pick a pair adjacent on the outer rim and
replace its rim edge in an outer Hamilton circuit by its two
spokes; this gives a parent tour. We choose an explicit law
on such pairs with each endpoint probability <=8/(3d).
Every rim edge is used with marginal at most one, hence at
most its cap for d>=4.

For even d>=6, use a uniformly chosen matched pair and
order the new ports so each selected pair is antipodal.
The outer rim can place the matching pairs adjacently.
The minimum internal use for each state is d/2+2(d/2-1),
strictly greater than 4(d-1)/3. For odd d=2m+1>=9,
choose the pairs {i,i+m} uniformly for i modulo d.
These pairs form a Hamilton cycle (gcd(m,2m+1)=1), so
can be the outer rim's adjacency. In the new order the
minimum internal load equals (m+1)+2(m-1)=3m-1, again
greater than 4(d-1)/3. In either case the bound follows
because the two between-port paths have constant and opposite
edge parities; at most one link can be missing in the even
path without disconnecting a vertex. All outer states use
exactly two boundary incidences, so the patch indeed has to
be connected.

For d=7 choose pairs (0,3),(1,4),(2,5),(3,6) with respective
probabilities 9/50,8/25,8/25,9/50 in the new port order.
They are all distance three and can all be adjacent on the
outer rim because they form a path and two singleton edges
together covering its vertices. Endpoint probability is
at most 9/25<8/21. The minimum internal total is eight,
which equals the cap budget. Therefore every internal
solution must take the length-four odd path (multiplicity
one) and double two links of the length-three path.
All four length-three paths avoid edge 6--0, so its load
is exactly one, strictly below its cap 8/7. The aggregate
budget cannot be attained under all the edge caps.

These failures concern only arbitrary-boundary lifting by
connected internal repairs on the inserted cycle. They do
not exclude relabelling a particular application, modifying
a parent law, or proving a TSP guarantee by another method.
