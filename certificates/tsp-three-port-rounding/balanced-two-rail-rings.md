# Balanced two-rail rings: a polyhedral reduction

Take a cyclic sequence of at least two blocks. Each block has two
vertex-disjoint positive-length unit-weight paths, and different blocks
have disjoint vertex sets. At seam i put a cap of weight a_i between
the two ends on each side, and a nonnegative 2-by-2 matrix
[[b_i,c_i],[c_i,b_i]] of crossing edges, with a_i+b_i+c_i=1.
Zero weight edges are absent. If x satisfies the subtour cut inequalities,
then there is a distribution of connected Eulerian spanning multigraphs
with componentwise expected load at most 4x/3.

In fact x is a convex combination of Hamilton tours and half-square
rings with pure seams. Pure seams extend the two unit rails and can be
absorbed along the ring. Use the explicit construction below for the remaining half-squares.
Compare Jin–Klein–Williamson (https://arxiv.org/abs/2211.04639,
Definition 2 and Theorem 1), which proves four-thirds for half-integral
cycle-cut instances. We do not infer their tight-set hypothesis from
the quotient's edge connectivity or claim a new half-integral theorem.
The k-donut geometry itself predates this argument; see Haddadan and
Newman, *Efficient constructions of convex combinations for
2-edge-connected subgraphs on fundamental classes*, §4.3.
The contribution to assess is the real-weight convex decomposition.

Label tracks consistently along every unit path. A cut taking one
entire rail per block is determined, up to global complement, by
an even binary matching pattern u across the seams. Its capacity
is 2D_u, where D_u=sum_i(1-m_{i,u_i}) and m_i=(b_i,c_i).
A cut taking both entire rails in a consecutive nonempty set of blocks
shows that a_i+a_j<=1 for every distinct pair of seams.
Only these two types of necessary cuts are used below.

For distinct even u,v, each of at least two differing positions
contributes 1+a_i to D_u+D_v. Hence D_u+D_v>=2 everywhere
in the nonnegative local domain. Cuts D_u>=1 can therefore
be imposed successively without cutting any earlier cut face.
Every final vertex is an original feasible vertex or the intersection of
D_u=1 with an original edge: an edge created when a polytope is
intersected by a halfspace is either contained in the new hyperplane
or a subsegment of an old edge.

First restrict all a_i<=1/2. The local product has four choices
per seam: a pure matching (a=0), or a half-square (a=1/2,
with one half matching). At an original vertex, the parity of
the chosen matchings around the ring is their xor. Zero squares
requires odd parity and gives a Hamilton tour. With one square,
the other pure seams being fixed, even parity violates D_u>=1.
Odd parity gives the average of two Hamilton tours, using either
the full matching at the square or both caps. A vertex with two
or more squares is a half-square ring. On an edge of the product,
D_u changes by at most one; the only strict crossing is 1/2 to
3/2. The low endpoint has one square aligned with u and all
pure seams also aligned; one pure seam flips on the edge.
The intersection is the mean of the Hamilton tour using both caps
and the aligned pure seam, and the Hamilton tour using the square's
full matching and the flipped pure seam.

Otherwise choose the unique heavy seam h with a_h>=1/2 and impose
a_i<=1-a_h for every other seam. Before the D cuts this sector is
the convex hull of its base a_h=1/2 and apex a_h=1 products.
Indeed for t=2a_h-1 the base caps are a_i/(1-t) at i!=h,
and the apex caps there vanish. The prescribed nonnegative matching
masses at each such seam have sum equal to the sum of the required
scaled base and apex matching totals; split the two masses to meet
those totals. At h all cross mass comes from the base. The endpoint
t=1 is the apex itself. Every apex vertex is a Hamilton tour: one
gap where the two caps join the open pair of rails and no other caps.

Base vertices and edges were treated above. Apex edges are not cut.
For another edge, the only possibly excluded endpoint is in the
base with a single square (at h), with its matching and all pure
matchings aligned to u; then D_u=1/2. At the apex D_u=1+k,
where k counts the other seams with matching opposite to u.
For a strict crossing k>=1 and the intersection has t=1/(2k+1).
Use the Hamilton tour with both caps at h and all other matchings
aligned with probability (1+t)/2. Use one Hamilton tour per changed
seam with probability t each, with the full matching at h and only
that changed seam reversed. Each latter tour has odd parity. Their
masses sum to one; cap loads are (1+t)/2, the matching at h has
load kt=(1-t)/2, and each changed seam has its switched matching
with probability t, as required. This proves the decomposition.

The reduction removes the fixed-label synchronization obstruction
for balanced width two. It does not handle arbitrary seam width or
constitute a solution of the general metric TSP four-thirds problem.

## Direct rounding of a half-square ring

There are k>=2 squares. In mode of probability 2/3, pick one odd
rail per block. Require labels to be opposite across the matching of
every square, except at one uniformly chosen square if the parity
around the cycle requires a defect. Take the initial rail label fairly.
Use odd rails once and the other rails twice. At an opposite-label
square join the odd endpoints by one cap and one crossing matching
edge, choosing all these caps on the same side via a fair coin. At the
aligned defect, join the odd endpoints by both caps and the other
crossing matching edge. This forms a cyclic connected walk on the odd
rails; each doubled rail attaches to that walk at its cap on the
selected side. The graph has even degrees. Every matching edge has
conditional load 1/2 by label symmetry. A cap has conditional load at
most 1/2+1/(2k).

In mode of probability 1/3, use both rails once and both matching
edges at all squares. If this makes two cycles, at one uniformly
chosen square replace the two matching edges by the two caps to
join the cycles. Each rail has total expected load 4/3, a matching
edge at most 2/3, and a cap at most 1/3+2/(3k)<=2/3.
All modes are spanning connected Eulerian multigraphs.
