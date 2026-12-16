# Simultaneous seam coupling by a single quotient Euler walk

This is a pointwise transfer theorem for weighted undirected subtour
points assembled from two-column cycle prisms. Its contribution
toward four-thirds is to eliminate consistency of local boundary
recouplings as an extra obstacle on this assembled class, including
branching quotient graphs and unequal column sizes. It does not
construct the initial four-thirds law on an arbitrary quotient.

## Statement

Let Q have m>=2 vertices and directed arcs a, no loops. Let y>=0
have in- and out-degree one and directed cut load at least one
in each direction on proper nonempty vertex sets. Replace vertex
v by two k_v-cycles (k_v>=3), with corresponding vertices joined
by unit edges. In each column use horizontal weight
(k_v-1)/(2k_v). Arc a:v->w is replaced by a rectangular nonnegative
seam matrix M_a between the right column of v and the left
column of w. Its row sums are y_a/k_v, and its column sums are
y_a/k_w. Resulting edges carry weights, not orientations.

If y has a distribution of balanced, connected spanning directed
Euler multigraphs with E[N_a]<=4y_a/3 for every a, then the
resulting subtour point has a distribution of connected spanning
undirected Euler multigraphs with the analogous edgewise bound.
All expected seam loads are E[N_a] M_a/y_a, with y_a=0
arcs simply omitted. Neither seam matrices nor column sizes
need agree at different vertices.

For the symmetric directed version of an undirected quotient
point x, take y_{v->w}=y_{w->v}=x_{vw}/2. An undirected
four-thirds Euler law gives the required directed law by choosing
an orientation of each Euler traversal and reversing fairly.
Conversely, contracting every atom in any expanded four-thirds
law gives an undirected four-thirds law for x. This is an
equivalence for the pointwise domination property, not a claim
about arbitrary optimal subtour points.

## Fractional feasibility

Each weighted vertex degree is two. For a cut let A_v and B_v
be its selected left and right index sets. If one atom has
|A_v symmetric-difference B_v|>=2 then its vertical edges suffice.
Call atoms with any selected vertices but not all vertices
partial. A partial atom with A_v=B_v contributes at least
2(1-1/k_v) horizontally. A partial atom with one differing index
contributes at least 2-1/k_v including its one vertical edge.
Thus two partial atoms suffice.

If no atom is partial, use the quotient cuts in both directions.
With one partial atom and A_v=B_v, the incoming and outgoing
seams each contribute at least 1/k_v: their other endpoints are
whole or empty atoms and each row or column weight is uniform.
With one partial atom and one differing index, each seam cut
contributes at least the absolute difference of its selected
row and column masses. By the triangle inequality their total
is at least the absolute value of
sum_v (|B_v|-|A_v|)/k_v, which is 1/k_v here.
These cases exhaust the cuts.

## Common label process

Condition on a connected directed Euler multigraph of Q, and
choose a single Euler tour of it. At every visit pair the incoming
seam occurrence with the outgoing occurrence. For each arc with
positive y, subdivide every equal-length row-label interval in
[0,1) into subintervals of lengths M_a[i,j]/y_a; subdivide each
column-label interval into the corresponding lengths. Piecewise
translations give a measure-preserving bijection from the row
to the column intervals. A uniform parameter therefore selects
a seam edge with exactly the required normalized mass. The
construction works directly for real matrices.

Break the Euler traversal at one or more visits. Start each
resulting segment with an independent uniform parameter and
propagate the parameter along its arcs using the bijections.
At every non-break visit the incoming and outgoing labels at
the atom coincide. At a break visit each incoming and outgoing
label is still marginally uniform. All uses count as labeled
edge occurrences even when a physical seam edge is used several
times. This gives the claimed expected seam charges.

If all k_v>=4, choose one atom uniformly, and break one visit
there. If there are at least two k_v=3 atoms, break every visit
to every such atom. If there is exactly one k_v=3 atom, with
probability one half break all its visits and one visit to a
different atom; otherwise break just one visit to the
three-index atom. Under all policies every k_v>=4 atom has at
most one break visit and is chosen as a break with probability
p<=1/2. All break choices can be made before sampling any
parameters.

## Rounding atoms of size at least four

The symmetric difference of the two exterior parity sets is
the projected horizontal odd set O. Every non-break visit
cancels from O. If O is empty use the cycle once. If nonempty,
it has two indices: the potentially mismatched incoming and
outgoing labels at the unique break. The two complementary
horizontal parity vectors each prescribe an even-edge set; each
option uses its odd edges once and its even edges twice except
one uniformly omitted. Each projection is connected.

If the smaller even set has size at most two, choose that
option and each conditional edge charge is at most one. Otherwise
write a,b>=3 for the even-set sizes (a+b=k). Choose proportions
of the two options so that their edge-load increases balance.
Their common increase is at most

    1/[ (1-2/a)^(-1)+(1-2/b)^(-1) ]
       <= (k-4)/(2k),

since 1/(a-2)+1/(b-2)>=4/(k-4). Thus the unconditional projected
horizontal load is at most 1+p(k-4)/(2k)<=4(k-1)/(3k).

All vertical edges are used once unless a parity correction is
needed. If needed, double one edge chosen uniformly from O,
or uniformly from all indices if O is empty. Its correction
ensures that the parity of the odd vertical count is the
parity of the number of visits to this atom, as required in
both columns. If q is the conditional probability of label
mismatch at a break, the extra charge at a fixed index is at most

    (1-pq)/k + (p/2) min(q,2/k)
       <= [1+p(1-2/k)]/k
       <= 5/16 < 1/3.

The inequality maximizes the expression over q at q=2/k and
the final bound uses k>=4. To split horizontal copies into the
two columns, take a T-join in a spanning tree of the projection
for the first column's prescribed horizontal parity, then use
a fair coin to complement the split. The other column parity
follows from O and every horizontal edge gets half the expected
projected charge. Vertical edges preserve connectivity.

## Three-index atoms

For O empty use the three-cycle once. Otherwise use the
two-edge path avoiding the edge directly joining the odd pair.
A projected edge load at most 8/9 thus follows if each of the
three nonempty parity sets has probability at least 1/9.
Choose the vertical parity correction when necessary uniformly
among the three indices, for extra load at most 1/3.

Whenever at least two distinct atoms are used as break atoms
and all visits of a given three-index atom are broken, there
is a segment departing it for a distinct break atom and a
different segment arriving from a distinct break atom. Each
of these independent segments contributes exactly one uniform
label to the parity difference at this atom. The other segments
are independent of these two and contribute an even parity
vector in total (there are an even number of exterior
incidences). The xor of the two independent uniform labels
has mass 1/3 at the empty set and 2/9 at each other even set;
adding an independent even vector preserves that pointwise
lower bound. With one three-index atom this situation is ensured
by the extra break in the other atom with probability one half,
so each nonempty parity set still has mass at least 1/9.
The fair column split applies as above.

Each local realization is connected, all global vertex degrees
are even, and the selected seams project to a connected spanning
quotient. Thus the assembled realization is the claimed
connected spanning Euler multigraph.

## Relation to previous local construction

The two-column recoupling argument addresses one atom.
This theorem supplies a specific global law on all shared seam
edges, so it does not assume independently chosen local
couplings are mutually compatible. The quotient may branch and
its Euler tour may revisit atoms; the method needs balanced
directed traversal of the quotient, rather than a tree of atoms.
It neither certifies all quotient points nor claims a new
unrestricted approximation algorithm. The local support need
not be half-integral, unlike the setting of
[Jin--Klein--Williamson](https://arxiv.org/abs/2211.04639).
