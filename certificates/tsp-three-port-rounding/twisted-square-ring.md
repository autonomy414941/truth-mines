# Square ring: obstruction to support factors and a nonuniform repair

This concerns the support-based method of starting with a spanning degree-two factor and adding doubled edges in the [4/3 conjecture and uniform-cover framework](https://arxiv.org/abs/1707.05387v4). It separates a failure of that template from a constructive cover on the same support.

## Fully even twisted ring defeats the support-factor template

Take k>=4 blocks, each a 4-cycle with vertices 0,1,2,3 in cyclic
order. Let 0,1 be the incoming ports and 2,3 the outgoing ports.
Between block i and i+1 use edges (2+j,1-j), j=0,1, with the ends
understood on their respective blocks. At the final seam instead
use (2+j,j). Give every internal edge x=3/4 and every seam edge
x=1/2. Every vertex has x-degree two.

A cut splitting at least two blocks has internal cut mass at least
3. If it splits no blocks, a nontrivial cut of a cycle crosses at
least two complete bundles. If it splits exactly one block, its
internal mass is at least 3/2. There must be a seam-edge crossing:
if none, all unsplit blocks along the complementary path are in one
shore, so both ports in each boundary bundle of the partial block
must be on that same shore. This contradicts being split and gives
at least another 1/2. Thus x is a feasible Held--Karp vector.

Let F be any spanning degree-two multigraph supported by G, even
allowing odd cycles and repeated edges. For each seam define a
signed imbalance at each of its two ends, number of incidences
at even-numbered vertices minus number at odd-numbered vertices,
counting multiplicities. Within a block there are two vertices of
each parity and the F-degree is two at each. Each internal edge
contributes equally to both parity loads. Thus its two boundary
imbalances sum to zero. An ordinary seam reverses the sign of the
imbalance between the two ends, while the exceptional seam
preserves it. Propagation once around the ring forces every
imbalance to zero. Every seam load in F is therefore even.
Any connected multigraph formed by adding doubled edges to F
has even loads on each seam and must touch at least k-1 seams.
Its total seam load is at least 2(k-1)>4k/3. This excludes
every support 2-factor-plus-doubled-tree edge cover at 4x/3,
even with arbitrary factor marginals and arbitrary randomization.

Give internal edges length zero and seam edges length one. The
LP and metric tour costs are both k: the LP lower bound is the
sum of block cuts divided by two, and a spanning Eulerian walk
can use each seam once and connect the chosen two ports in each
square using a tree with its port-to-port path single and its other
edges doubled. The factor template lower bound concerns the
support Eulerian walk before any metric shortcut, not the
unrestricted metric tour or an algorithm allowed to use
off-support edges or shortcut arbitrarily.

Exact small replay: with denominator four, the minimum cut is
eight for k=4 and k=5. Exhaustive perfect-matching counts by the
first seam's crossing load (0,1,2) are (34,0,13) and (89,0,34),
respectively. The all-k degree-two obstruction is the signed
imbalance proof, not the finite count.

## A 5/4 nonuniform coordinatewise repair

On each square, give the two horizontal edges 01,23 weight
a_i in [1/2,1], and give the vertical edges weight 3/2-a_i.
Allow each seam to have any two-by-two nonnegative mass matrix
between its port pairs, of total mass one and with both row and
both column sums 1/2. Every such matrix is a convex combination
of the two permutation wirings with weight 1/2 on the chosen
edges.

For any fixed wiring all these vectors are subtour feasible.
Two split squares contribute at least two internal cut units;
a cut splitting none crosses two full bundles. For one split
square and a singleton or triple local shore, the internal
mass is 3/2 and at least one external edge crosses, as before.
If the local shore size is two, its internal mass is at least
one, and the seam edges are a perfect matching. The number of
crossing edges of that matching is even (the whole shore has
even size) and nonzero, hence their mass is at least one.
Convex combination proves feasibility for the mixed wiring.

Randomly select a permutation wiring for each seam according to
its convex decomposition. Choose one lane per seam, and call a
block defective if the incoming and outgoing selected ports
have equal local colour parity. One can prescribe any subset
of defects of the parity determined by the wiring: propagate
the lane from each seam across the desired block relation,
to obtain exactly two complementary closed assignments.
Conditionally on the wiring, choose an equiprobable pair of
complementary assignments. Mix admissible sizes of the defect
set, then draw a uniform set conditional on size, so that its
mean size is 3k/4. Both cardinality parities allow this for
every k>=4.

In a nondefective block the selected ports are adjacent along
a vertical edge. Use the other three edges as a Hamiltonian
path; averaged over lane complementation its horizontal
multiplicities are one and its vertical multiplicities 1/2.
In a defective block choose either two-edge path across the
square equiprobably. Attach the fourth vertex by a doubled
edge; both a horizontal and a vertical option are available.
If the horizontal option is taken with probability q_i, its
conditional expected horizontal multiplicity is 1/2+q_i and
its vertical multiplicity is 3/2-q_i. With
q_i=(10a_i-5)/6, which lies in [0,5/6], mix the defective
and nondefective cases in proportions 3/4 and 1/4. Each
horizontal edge has expectation 5a_i/4 and each vertical edge
5(3/2-a_i)/4. Each original seam edge has expectation x_e.
The local walks cover their squares and have odd degree only
at the selected ports; sewing them gives a connected Eulerian
multigraph. This proves the claimed coordinatewise 5/4 cover.

This factor is sharp in the class of tours using every seam
exactly once: take all a_i=1/2 and price each horizontal edge
at two, each vertical edge at one, and each seam edge at zero.
A block's internal tour restriction must be connected: a
component with no external incidence disconnects the tour,
and one incidence is inconsistent with parity. In a
nondefective block, the horizontal cut separates the two
non-port vertices from the ports and has even positive load;
at least one vertical edge is also needed. In a defective
block that cut has odd load; if its load is one, at least
three vertical edges are needed, since a connected three-edge
walk covering a four-vertex square with two odd ends would be
a Hamiltonian path with opposite-parity ends. The minimum
price per block is five in both cases, against four for x.
This does not give a lower bound for arbitrary seam usage.

The exact checker verifies the obstruction's small cuts and
matching counts and constructs a nonuniform 4-block repair
over 5,760 positive-probability outcomes, checking edge
marginals and spanning Eulerian conditions with rational
arithmetic. The all-size obstruction and repair follow from
the arguments above, not from this enumeration.
