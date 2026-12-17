# Finite six-vertex universal transfer test for eligible fresh four-sums

Fix a rooted cubic bipartite three-edge-connected fresh torso B with
a chosen cap edge and its four named ports. For a parent cap with a
uniform matching law, write m=1/3, a for each of the two matching
masks of one opposite-port pairing, and m-a for each of the other
two. In the empty mask write p_1,p_2 for the unconditional masses of
the two opposite-color factor-path types. Remaining mass m-p_1-p_2
is the same-color type 0, whether or not the parent tree used its
selected center edge. The parent tree is only required to have
marginal <=1/9 and be coupled with its matching.

Enumerate each fresh matching N. Separate nonempty matching masks and
empty factor-port-pairing types. Enumerate its allowed fresh spanning
trees by category as follows.
* Nonempty mask: trees of its ordinary factor quotient avoiding the
  two selected removed cap edges.
* Empty mask parent type i=1,2 and fresh opposite type i: trees of its
  split quotient, whose two path vertices stay distinct.
* Other empty cases: trees of ordinary quotient avoiding the selected
  removed center (it may already be a loop).
This is an exact finite local enumeration for the specified canonical
construction, not a restriction on all possible global tours.

Use one nonnegative variable per (fresh N, fresh tree, parent empty
type), omitting parent type for nonempty masks. Impose the four
nonempty mask mass equalities and the three parent empty type mass
equalities above. Impose uniform fresh matching edge marginals m
and each surviving fresh tree-edge marginal <=1/9. Extra linear
constraints can impose lower bound h in each of the four profile
cells on every designated surviving fresh internal edge; those
profiles depend on fresh matching statuses alone. Any solution can
be realized by sampling a local variable conditional on the parent
mask/type, ignoring category of zero mass. Nonempty masks replace
used parent cap edges with the corresponding new seam edges, which
attach detached parent branches to the intact fresh tree. Split
fresh trees join the two parent forest pieces, and all other cases
merge or glue already connected pieces. If both parent and fresh
empty types are same-color and parent center was used, the fresh
center-avoiding tree has a path between both shared quotient vertices,
so dropping the old used center is valid. Thus old surviving tree
marginals do not increase, and seam tree use is inherited just from
the corresponding parent edges. 3-edge-connectivity for iteration
may need separately checking for the topology of B-minus-cap; for
example a bridgeless connected fresh fragment suffices.

The feasible set projected onto (a,p_1,p_2) is convex. An entire
fixed-wiring eligible domain a in [h,m-h], p_1,p_2>=0, p_1+p_2<=m
is certified by solutions at its six vertices (only three distinct vertices when h=m/2).
Any intermediate parent law admits a solution by convex mixing of
local quantities: write its coordinate vector as a convex
combination of the corners, mix variables, then disintegrate
conditional on its actual mask/type. No assumption that the parent
law itself decomposes or has matching states at all corners. A
certificate can be rational even though the derived universal input
law may have real probabilities. Optional preserved fresh profiles
allow recursive attachment of tested torsos. The LP would also test
the unrestricted cap profile interval [0,m], omitting the optional
h-eligibility constraint unless needed for iteration.

K3,3 example: all complementary factors are Hamilton cycles. Its
six perfect matchings are permutations of the bipartition classes.
Uniform marginals force equal masses within each sign class:
each row's and each column's marginal is m, and the equations
w_even+w_odd=m for the two permutations supporting each fixed edge
form a connected bipartite equation graph. Each sign class's proper
3-coloring has its two nonempty masks in the same open path profile
as its center-selected matching. Thus the two fresh empty opposite
type masses are a_1=a and a_2=m-a. The necessary least overlap
of each bad diagonal is d_i=max(0,p_i+a_i-m), and both lower bounds
are simultaneously realized by weighted Hall. In each diagonal
the split quotient of K3,3 has exactly two parallel matching
connectors, disjoint from the two for the other type. Every nonempty
factor quotient is trivial. Each diagonal's own edges have
two-edge total tree budget 2/9, so the fresh-only lift is feasible
exactly when p_i+a_i<=5/9 for both i. This sharpens the prior sufficient
profile bound for that canonical lift: high a_i can be tolerated when
p_i is smaller. It does not assert any general restriction on the
4-sum graph's tours. All fresh internal square profiles have entries
a and m-a, preserving eligibility when the parent had it.

## Complete eligible fresh transfer for orders 10 and 12

Take h=1/9. For order 10 and 12, the supplied JSON gives one exact
matching/tree law at each of the six corners for every cap of every
3-edge-connected simple bipartite cubic graph. The checker enumerates
the sorted row multisets of 3-subsets of the opposite bipartition with
column degrees three. It generates column-permutation orbits of the
listed representatives (row permutations disappear on sorting) and
checks every uncovered matrix has a cut smaller than three. There are
two representatives at order 10 and five at order 12. For all
30 and 90 rooted caps, respectively, the open fragment is bridgeless,
so attaching it preserves three-edge-connectivity as in the cube
proof. The [fresh four-sum lifting argument](fresh-four-sum-qsplit.md)
and the LP disintegration above turn the 180 and 540 exact corner
certificates into closure under arbitrary finite fixed-wiring tree
assemblies with disjoint cap vertices and initially eligible seed
caps. Together with the analytic K3,3 and cube cases, this covers
every simple bipartite cubic 3-edge-connected fresh torso up to
order 12. No statement is made about a newly created seam profile.
The numerical generator only found candidates; the replay uses exact
rational arithmetic to check perfect matchings, cap masks and path
types, quotient spanning trees, all edge budgets and all outgoing
profiles. A perturbed weight is rejected.

## Heawood admits arbitrary input and all prospective outputs

Use vertices L_i,R_j for i,j modulo 7, with edges j-i in {0,1,3}.
The executable certificate gives nine equal-weight perfect matchings
at the extreme a=0 for incoming edge (L_0,R_0), such that all sixteen
edges disjoint from the input edge have profile cells >=1/9. The input-
fixed automorphism listed in the verifier swaps the two other edges
at exactly one of its endpoints, so produces the other extreme.
A simultaneous translation of the two index sets and the affine
map L_i to L_(2i), R_j to R_(2j+1) act transitively on edges;
hence all input caps are covered by transport and convexity.
The checker verifies all these incidence and budget facts and a
corrupted weight test as well as the needed cyclic cut bound.
By the high-girth fresh tree lift no extra old-edge costs arise.
This extends a fixed-wiring eligible assembly to mixtures of the
low-order torsos and Heawood, since any compatible chosen disjoint
outgoing caps are among those sixteen simultaneously eligible edges.
Neither this nor the finite torso classification solves arbitrary
cores or the general 4/3 conjecture.
