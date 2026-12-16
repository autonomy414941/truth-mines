# Universal lifts for sparse complete-bipartite prisms

The fair column-complement lemma of the equal-prism note is not
restricted to complete columns. Suppose there are k prescribed
pairs and the two columns have the same horizontal graph W and
edge weights w. At the two copies of index i attach exterior
mass gamma_i=1-deg_w(i), with sum gamma_i=1 and
0<=gamma_i<=1/4. If every even odd set has a connected projected
law with per-edge load at most (8/3)w, the same fair
column-complement proof lifts any robust exterior law whenever
k>=4. Indeed each external odd bit has probability at most
4 gamma_i/3, hence delta_i/2<=1/3 and the total expected number
of exterior odd bits is at most 8/3. Tree T-joins implement
the required column parity selection. Feasibility of the
fractional expansion is guaranteed if each nontrivial column
cut has weight at least max(Gamma(S),1-Gamma(S)), where
Gamma(S)=sum of gamma_i on its selected indices.

## Balanced columns

Take W=K_{r,r}, r>=2, with uniform w=(2r-1)/(2r^2) and
gamma_i=1/(2r). Its minimum cardinality cut is r, so
w(delta S)>=1-1/(2r)>=max(Gamma(S),1-Gamma(S)).
The projected capacity is 4(2r-1)/(3r^2) on each edge.

For r>=4, resolve an even total odd set O as follows.
If both sides contain an odd number of odd vertices, choose
on each side independently an equiprobable subset of its
odd vertices of size (ell-1)/2 to have degree three, give
the other odd vertices degree one, and give the even vertices
degree two. The degree sums on each side are 2r-1, as needed
for a spanning tree. Sample a uniform bipartite labeled tree
conditional on the degrees. If both sides have even odd
counts, choose one endpoint uniformly from each side,
toggle those two vertices, use the preceding tree law, then
add the edge joining the chosen endpoints. Connectivity and
the requested odd set are preserved, and a second copy of
an edge is permitted.

For fixed positive tree degrees, in K_{r,s} the edge ij
has probability p_i+p_j-p_i p_j, where p_i=(d_i-1)/(s-1)
for a left vertex and p_j=(d_j-1)/(r-1) for a right vertex.
One proof uses edge weights x_i y_j. Write X=sum x_i,
Y=sum y_j. The weighted spanning-tree polynomial is
(product x_i)(product y_j) X^(s-1) Y^(r-1), by the
matrix-tree determinant and its diagonal Schur complement.
The weighted edge marginal is x_i/X+y_j/Y-x_i y_j/(XY):
inject a unit at i and extract it at j; all other
potentials on each side equal the opposite weighted-average
potential, and these two averages differ by 1/(XY).
The resulting effective resistance is
1/(x_i Y)+1/(y_j X)-1/(XY), which gives the marginal by
the derivative of the matrix-tree determinant. Taking the
coefficient for the prescribed degrees gives the stated
probability formula.

In the balanced construction each vertex has expected
d_i-1 at most one on each side. The side randomizations are
independent. Thus the tree marginal is at most
2/(r-1)-1/(r-1)^2; the optional uniformly chosen edge adds
at most 1/r^2. This sum is no greater than the projected
capacity for r>=5, since the numerator of the difference,
with denominator 3r^2(r-1)^2, is
2r^3-14r^2+22r-7, positive and increasing from r=5.
For r=4 with toggling, the largest expected d_i-1 is
11/12 (an initially even vertex on a side with two
initially odd vertices). On a side with zero or four
initial odds the bound is 3/4; an initially odd vertex
in the two-odd case has expectation 7/12. The resulting
edge bound is 47/81<7/12. Without toggling the earlier
tree-only bound is 5/9<7/12.

At r=3 the independent checker lists the six small
parity-class mixtures and verifies projected edge cap
20/27. At r=2 the projection is a four-cycle with cap
one. With no odds use that cycle; with adjacent odd
vertices use the three-edge complementary path.
With opposite odd vertices choose one two-edge arc with
unit multiplicity and double one edge of the other arc,
uniformly over the four choices. With all four odd
choose one of the two alternating perfect matchings
and double one edge of the opposite matching, uniformly.
Every nontrivial state is connected and the averages
fit cap one. This gives balanced bipartite columns for
every r>=2.

## One-vertex unbalanced columns

Take W=K_{r,r-1}, r>=4, with w=1/r. Assign gamma_i=1/r
on the larger side and zero on the smaller, so the degree
and group budgets hold. The minimum cut has at least r-1
edges. Thus it suffices whenever Gamma(S) lies between
1/r and 1-1/r. If one side of the cut has no large-side
vertex, every selected small-side vertex contributes its
entire weighted degree one to the cut, also sufficient.

The projected odd set lies entirely on the large side.
If nonempty, it has even cardinality. Make the small-side
degrees all two. On the large side choose (ell-2)/2
odd vertices to have degree three, the others degree one,
and give all even vertices degree two. This gives the
correct degree sums 2r-2 for a bipartite spanning tree.
The conditional tree formula and side-independent choices
give load at most 2/(r-1). If there are no odd vertices,
use a cycle through all small-side vertices and r-1
large-side vertices, and attach the last vertex by one
doubled edge. Symmetrization gives exactly 2/(r-1)
on every edge. The common projected edge cap is 8/(3r),
which is at least 2/(r-1) for r>=4.

Both families therefore lift any robust exterior law
and can be iterated by partitioning exterior weights into
the stipulated attachment group masses. They give sparser
horizontal supports than complete columns. The theorem
does not assert extremality of the resulting feasible points.

## Nonuniform bipartite columns

The same projected laws allow unequal real edge weights in
the two identical columns. In the balanced case r>=5 it
suffices to put every allowed weight at least
(3/8)(2/(r-1)-1/(r-1)^2+1/r^2), or at least 47/216
when r=4. In the unbalanced case r>=4 the floor is
3/(4(r-1)). Set exterior masses equal to one minus the
weighted column degrees, and assume they lie in [0,1/4]
and sum to one. In the unbalanced case these sums force
all exterior mass onto the larger part. The projected
parity laws did not use the weights, except for their
budget lower bound, so their edge charges still fit.
Admissibility follows for singleton cuts from the
weighted degrees. Every other cut has at least
2(r-1) allowed edges in the balanced case and at
least 2(r-2) in the unbalanced case, by the complete
bipartite cut formula and taking the smaller side.
The stated floors make all these nontrivial weighted
cuts at least one. Thus the same exterior-type argument
still proves universal connected lifting.

## Scope and related work

The proof preserves the entire input exterior law, not merely its edge
marginals. It requires two identical supported bipartite columns and one
prescribed unit edge per pair. It does not characterize arbitrary bipartite
atoms or their extreme points. The balanced uniform horizontal weights are
strictly between zero and one half, so these local refinements are not the
half-integral cycle cuts of [Jin–Klein–Williamson](https://arxiv.org/abs/2211.04639).
The result is a weighted local extension, not the unweighted graph-TSP result
of [Mömke–Svensson](https://arxiv.org/abs/1104.3090).
