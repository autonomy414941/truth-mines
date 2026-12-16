# Capless three-rail rings with binary matchings

Each block consists of three vertex-disjoint unit-weight paths of positive
length. Consecutive blocks are joined by a seam which is a convex combination
of two permutation matchings. A seam may be pure. Suppose at most one nonpure
seam uses matchings with a common edge. Every feasible subtour point of this
form, with arbitrary real mixing probabilities and any cyclic length at least
two, admits an edgewise four-thirds distribution of connected Eulerian
spanning multigraphs. This is a restricted class for the metric TSP conjecture,
not a claim about arbitrary width three or arbitrary half-integral points.

A cut splitting two unit edges already has weight at least two. If exactly one
unit edge is cut, incoming and outgoing block cardinalities at that block
differ by one, so some seam pays another unit by row/column balance.
Otherwise each layer's cardinality is shared by its input and output.
Unequal consecutive cardinalities contribute at least their absolute
difference; around a cycle their total is at least two unless all are equal.
Thus only cuts taking one complete rail per block (or two, by complement)
remain. For such a closed trace, with label j_i on layer i, the inequality is
sum_i (1-P_i[j_i,j_(i+1)]) >= 1. A trace using any zero entry imposes no
constraint. Absorb pure matchings into rails and relabel across them; no
budget changes on the absorbed edges. A single or zero remaining nonpure
seams may equivalently be treated by retaining pure seams as binary variables
fixed to an endpoint.

## Edge-disjoint binary seams

At each such seam the two permutations differ by a 3-cycle. Thus choices
do not change the parity of the total product, and a supported trace
specifies a unique binary word. Its inequality asks that the L1 distance
to that word be at least one. Precisely the words with a fixed point in the
product are forbidden.

If the total parity is even, the forbidden words have identity product.
They are pairwise at Hamming distance at least two: a one-bit change
multiplies the product by a conjugate of a nonidentity 3-cycle. Truncate
the cube at each forbidden corner by its distance-one inequality.
Each new cut face is untouched by the other strict truncations by
the triangle inequality. An original cube edge cannot meet a truncation
in its relative interior because the distance changes between integer
values that differ by at most one. The remaining vertices therefore are
allowed binary words, all with cyclic product a 3-cycle and hence all
Hamilton tours.

If the total parity is odd, every word has a fixed point. The feasible
region is exactly sum min(p_i,1-p_i) >= 1. Split the cube into half-cubes:
in each, the inequality truncates a box of side one-half at a half-grid
threshold and introduces no vertices outside the half-grid. A point with
more than two half coordinates is strict for every trace and is not an
extreme point of the full feasible region. Consequently each extreme
point has exactly two half seams and the rest pure. Collapse the pure
seams. By independent relabeling of the resulting two blocks the first
pair becomes (I,C), C=(012); the other pair consists of two odd
permutations and has the form (T,T C^e), T=(01), e=1 or 2 (rotate labels
by powers of C to fix T). Both types are covered by the exact checker.

## One shared-edge seam

The other seams have edge-disjoint choices. Let s be the probability
of taking the option at the shared-edge seam that makes the total
product odd. For a word w on the other seams write d_w for its L1
distance. Call w special if the even product is the identity. In that
case the odd word's fixed label uses the shared edge, so the constraint
is d_w>=1 with no contribution from the shared-edge seam. Otherwise
only the odd word has a trace and that trace takes a non-shared edge,
giving d_w>=s. Special words are again not adjacent.

Choose a nearest cube word w0 and coordinates y_i in [0,1/2] measuring
distance from it; Y=sum y_i. Always s<=min(Y,1), a redundant bound when
w0 is special as Y>=1 in that case. A special word at distance at least
two from w0 imposes no extra constraint on its half-cube. Each special
one-bit neighbor at position i imposes y_i<=Y/2. In the sector Y>=1
these inequalities are automatic and the box/sum vertices are half-grid
points. In the sector 0<Y<1, fix Y. The y_i have lower bound zero and
upper bound either Y/2 or 1/2, with sum Y. At a full vertex s is an
endpoint of [0,Y]; in the slice at most one y_i can be strictly between
bounds. If exactly one is strictly between, perturb Y and that coordinate
while following the other bounds; hence it cannot be a full vertex.
If every coordinate is at a bound then Y=aY/2+b/2 with nonnegative
integer a,b. A unique solution in (0,1) requires a=0,b=1, giving
Y=1/2 and exactly one half coordinate. If the equation is an identity
one can again perturb Y preserving those active bounds. The limiting
sectors Y=0 or Y=1 have half-grid vertices. Thus if s is not integral
the only new case is one shared-edge half seam and one disjoint half seam,
others pure. (Integral s reduces to the first part.)

After collapse and relabeling the disjoint seam is (I,C). The second
pair has one common edge, so take any permutation and swap two of its
outputs to list all eighteen ordered pairs. The checker enumerates all
cuts at doubled scale; six pairs survive. Together with the two
previous types, each has an explicit law of three equiprobable
Eulerian multigraphs on the six contracted rails. On lifting, use
each unit rail once if the outgoing seam count is odd, twice otherwise.
The checker checks equal incoming/outgoing parity, connectivity,
and the four-thirds bound including arbitrary positive rail lengths.

## Relation to earlier work

Compare Jin–Klein–Williamson (https://arxiv.org/abs/2211.04639),
Definition 2 and Theorem 1, for half-integral cycle-cut instances.
Here the contribution to review is the arbitrary-real convex reduction
and the factor-one even class, not a new general half-integral bound.
No tight-set classification or priority over that paper is assumed.
