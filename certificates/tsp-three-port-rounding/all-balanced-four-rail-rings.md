# All balanced capless four-rail rings

For any ring length with four positive-length unit rails per layer,
and arbitrary nonnegative real doubly stochastic 4-by-4 seams, every
subtour-feasible point has an edgewise four-thirds law of connected
Eulerian spanning multigraphs. This includes seams that mix more than
two permutations and points whose vertices are not half-integral.

## Scope and relation to the general conjecture

The arbitrary-width analogue of this class is equivalent to the
general metric conjecture, even with one active seam. Given an ordinary
subtour point x on n cities, take two blocks with n rails each. Put
P=x/2 and Q=I at the seams and use zero costs on the fixed unit rails
and identity edges. All matrices are doubly stochastic. A cut with
different cardinalities already pays the subtour bound from balance
unless it splits unit rails; a single unit split also forces a seam
cardinality change. For equal selected layer subsets S,T, the identity
seam pays loss at least one if they differ. If S=T and nontrivial,
the P-seam loss is x(delta S)/2>=1. Thus the expanded point is feasible.
Collapsing each city's two rails and associated identity edge sends the
arcs with P weights to the original unoriented edges with total x
weight. A four-thirds law therefore gives the general one. Conversely,
the general metric bound gives every fixed support point an edgewise
four-thirds Euler law: for arbitrary nonnegative edge prices, pass to
shortest-path distances, expand a Hamilton cycle back into a closed
walk, and use separation by nonnegative prices of the upward Euler
hull. This argument uses width n, not width four.

## Bounded residuals and complete finite coverage

The support face has dimension at most five at its feasible extreme
points. See the laminar rank reduction in
[two-arbitrary-width-four-seams.md](two-arbitrary-width-four-seams.md):
orient the basis away from a root, discard cuts whose lower bound
is ensured on the support face already by unit rails and balance, and
restrict the remaining laminar family to the other three rails in
the root layer. Pure seams can be absorbed, leaving at most five
nonpure ones. At most two are handled by the preceding result.

For a residual of length three to five, let D be the sum of the
dimensions of the local Birkhoff support faces. We describe all
vertices with exactly these positive supports. There is a laminar
basis of D independent active losses on that product of faces. The
basis, oriented away from the root, contains at most one two-rail
set (a laminar family of subsets of three elements cannot contain
two different two-element sets). A three-rail cut can instead be
written as its complementary singleton. All singleton traces in
the basis are then disjoint. The optional pair set either contains
or is disjoint from each singleton trace, consistently around the
ring. This remains true after complementing a three-rail set:
the other sets nested in that three-set lie outside the new singleton.
Relabel separately in each layer so that the singleton labels and
the optional pair labels are constant. A tight trace using a zero
edge has constant loss on the positive-support face and can be
discarded; hence every selected singleton requires its diagonal edge
to have positive support at every seam.

Enumerate every local 16-bit support mask equal to the union of the
perfect matchings that it contains. Each such face is explicitly
affinely spanned by its supported permutations; the checker chooses
an independent basis of differences. Enumerate the number of
singleton cuts and the optional pair so their total is D and
D<=5. Taking the pair to be {0,1}, try every choice of counts of
singleton labels in each side (within a side relabeling is symmetric).
If there is no pair, all singleton label sets of the same size are
equivalent. Enumerate the support faces of total dimension D with
the prescribed positive diagonals; use cyclic symmetry to begin
with a minimum-dimensional face. For each tuple the named basis is
one exact linear system on the face coordinates. Reject dependent
systems, nonpositive entries on a claimed positive support, or
any closed singleton or pair trace with loss below one. This is
a complete test because every residual vertex has such a basis.
Conversely an independent system and feasible point determines a
vertex on that support face, hence of the original feasible region.

Canonicalization uses all independent permutations of layer labels
and cyclic shifts and reversal. To compute a minimum lexicographic
key for a fixed shift/reversal and first labeling, enumerate all
labelings at the next layer tied for the smallest current matrix.
Larger current matrices cannot improve any continuation. Repeat,
closing the last layer to the first fixed labeling. This is an
exhaustive lexicographic minimization. The initial implementation
gave 274, 178 and 40 orbits for lengths three, four and five.
The committed verifier independently reproduces these keys using
supported-permutation affine bases, augmented fraction-free
elimination and a DFS over closed traces (the discovery used
fundamental cycles, Cramer's rule and minimum-cost dynamic programs).

## Exact laws

Each normalized instance is accompanied by a rational law on its
contracted rails. Expand any rail using one copy for odd outgoing
multiplicity and two for even outgoing multiplicity, including zero,
preserving connectedness and even degree. Its expected use is checked
separately. All crossing-edge upper bounds are checked in integers
after multiplying by the law denominator. The record of five-seam
laws need not use canonical labels: its keys are independently
normalized before the complete set comparison.

Among the three- and four-seam residuals, five rational prices
separate the entire restricted family consisting of a full matching
per seam plus doubled edges of a tree connecting the resulting
cycles. The replay verifies separation by enumerating all matching
covers and computing each cheapest component tree with Kruskal.
Exact unrestricted Euler laws still pass the four-thirds budgets in
these five cases. All other residual laws use each rail once.
Neither the positive laws nor the negative restricted-family
certificates depend on the numerical solvers used to discover them.

Convexity, absorption of pure seams, and the two-seam certificates
complete the theorem for width four. No claim for width five or for
general metric TSP is made.
