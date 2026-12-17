# Prescribed modulo-three perfect matchings in very dense graphs

**Research backup, not a submission.** The argument below uses the finite
calculation implemented in verify.py. General exact integer matching is not
claimed. The theorem is that for every simple even n-vertex graph with
minimum degree greater than 31n/32, one can decide and find a perfect
matching of any specified sum of arbitrary edge weights in Z/3 in
deterministic polynomial time.

Normalize the target to residue 2 by translating matching sums. A
translation can be performed by including a constant term in every reported
matching value. If a template has no matching of residue 2, its labels
are 0/1. Adding a constant does not affect existence of an affine lift.
Complementing 0/1 if required normalizes the first matching label to zero.

## Local certificate and compatibility
The verifier considers all 64 eight-vertex templates with four designated
universal vertices. It enumerates all attainable normalized binary matching
labels using F3 elimination, and tests rational affine representability.
The constant column is redundant since each matching has cardinality four.
Row rank of the incidence matrix is at most m-7: the connected non-bipartite
template has eight independent degree constraints, and differences of
matching rows are in their kernel. The augmented rank is at most 22;
each row has norm at most sqrt(5). Hadamard gives 5^11 as a bound on the
absolute value of all relevant minors. The prime in the verifier exceeds
this bound, so the prime-field test gives the true rational rank.

A swap is a four-cycle difference vector between its two two-edge
matchings. For each template occurrence, compute one perfect matching
outside the eight vertices and inspect all its unions with template
matchings. If any union hits the target, output it. Otherwise the
template certificate gives a real lift. The signed swap increment
(-1,0 or 1) is then determined by the residue difference, independent of
the chosen matching outside the swap.

On any induced set H on at least eight vertices having four universal vertices (relative to H),
the swap increments agree with one real linear functional on the
degree-zero edge vectors of H. Delete the coordinates at a universal
anchor z. This maps the degree-zero integer lattice isomorphically to
integer vectors on the remaining edges with coordinate sum zero: use
each non-z vertex degree equation to reconstruct its z-edge, and the
last degree equation is twice the sum condition. Use a reference edge
rs between two other universal anchors. Edge differences e-rs form
an integer basis after projection. Each e-rs is a sum of at most two
differences of incident edges, using an intermediate edge from an
endpoint of e to an endpoint of rs if the edges are disjoint.
Those differences lift to swaps through z. Define the linear
functional by evaluating these basis paths. For an arbitrary swap
the equality with its expansion is supported on the four swap
vertices plus z,r,s. There are at most four vertices without the
universal property; enlarge the support to eight vertices including
all four designated anchors, using extra vertices from H if needed.
The template affine lift proves the relation for the signed increments.

## Global candidate
Fix a vertex r0 and edge e0. For each v other than r0 choose a common
neighbor t_v of v and r0. Put P_v=e_(v,t_v)-e_(t_v,r0), P_r0=0, and
R_uv=e_uv-P_u-P_v-e0+P_a+P_b when e0=ab. Each R has degree zero.
Adjoin four common neighbors forming a clique to its support. By the
integer-basis construction above, express R as an integer sum of swaps
and take its evaluated increment as the candidate integer weight of uv.
For the four edges of any swap, the union of those expansions uses
at most 29 vertices (four swap vertices, r0, two reference endpoints,
six t_v, and sixteen local anchors). Add a fresh common-neighbor
four-clique. A closed non-neighborhood has size n-delta, so the last
greedy selection avoids at most 32(n-delta)<n vertices. This gives
the larger H for local compatibility. The signed sum of its four R
vectors is the original swap; therefore the candidate changes by the
true lifted increment on any swap whose endpoints both avoid the target.

For every matching, the candidate sum differs from its residue, modulo
three, by a constant independent of the matching: sum the R formula;
the P_v sum and the contribution of e0 are fixed by the degree and
cardinality constraints. Normalize it to the actual label of one base
matching (or report that base if it is a witness). If the candidate
minimum and maximum lie in [0,1], no target exists. If either falls
outside, reconfigure the base matching to that extreme along
four-vertex swaps. If no target is encountered, the true {0,1}
increments must agree at every step with the congruent candidate
increments, contradicting the extremum. The result returns a witness.

The eight-vertex complements have perfect matchings by Dirac's theorem:
the nonvacuous hypothesis has n>=34 and delta>31n/32>n/2+4. For
reconfiguration, use Theorems 3.1 and 3.3 and the intervening simulations
of arXiv:2604.17911. Their proof uses O(n) symmetric-difference reductions
and a bounded number of successive smaller switches to simulate each
reduction. A bounded-depth search also finds the simulation in polynomial
time, and the weighted extrema use ordinary weighted perfect matching.
There are O(n^8) template checks.

## Prior art and limitations
Goel arXiv:2612.04427 handles the same prescribed Z/3 labels on general
graphs in deterministic subexponential time. The method above gives
polynomial time only on the stated high-degree class. Theorem 4 in
arXiv:2401.03924 solves integer red-blue exact matching under constant
Pshort. The high-degree hypothesis alone does not imply constant Pshort:
join a clique to a long induced even path on about n/64 vertices and use
the alternating matching along the path, which admits no shortening
chords. The class likewise need not have bounded independence number,
bounded neighborhood diversity, or bounded bipartite hole size.
The switch-connectivity result itself does not decide modular labels.

