# Noncrossing local continuation at arbitrary winding

Let a factor cycle have 2k distinct marked edges of weight
1-1/(2k), k on each side, and compulsory unmarked paths of
weight one. Match its left marks bijectively to its right
marks such that the chords between their midpoints are
noncrossing in the disk bounded by the factor cycle. At
each paired mark, fix any bijection of its two endpoint
labels. For k>=3 there is a connected coordinatewise 4/3
law with the stipulated singleton correspondence and its
induced two-element-subset correspondence, with uniform
subsets in each respective mode. Distinct neighboring
marks may share a vertex, using a contracted compulsory
gap as usual.

Sample two distinct labels uniformly without replacement
and use three equally weighted states: one corresponding
to each singleton and one to their pair. For distinct
marked chords the parity arcs away from the other chord
are disjoint. Make these even in the two respective
singleton states, and in the pair take the odd set to
be the symmetric difference of the singleton odd sets.
Every edge is then odd in exactly two states and even
in exactly one. The three even sets partition the cycle
boundary into the three regions of the disk cut by the
two chords. If both labels are endpoints of the same
marked chord and the endpoint chords are noncrossing,
use the same three-region construction, with the two
own marked edges in the middle region. If these two
endpoint chords cross, choose the singleton even arcs
to overlap on exactly one of its two marked edges and
miss exactly the other. Omit the overlap edge in both
singleton states and the missed edge in the pair state;
this gives each of these marks a net credit of one
omission relative to the universal base usage. All other
edges have the universal base usage. These credits are
fixed and do not consume any slots of other samples.

The disk regions cut by all k midpoint chords form a
tree in the dual, with a tree edge for each chord. For
a set F of marked edges choose one representative on
each of its r represented chords; view this representative
as a token in the middle of its tree edge. A singleton
label for a chord cuts that tree edge just to one side
of its token, depending on which endpoint of the
representative mark the chosen label uses. Both choices
occur once on every represented chord. Nonrepresented
chords are not needed for the following lower bound.

Assume r>=2. Among represented tree edges, s have
another token on both sides, and the others have all
other tokens on one side. Thus r+s of their single
labels induce nontrivial splits of the tokens. Any one
unordered split is induced by at most two such labels:
in the minimal token-connecting subtree, the cuts
giving one split lie in a path segment without internal
tokens or token-bearing branches. Its two ends can
contribute one cut adjacent to a represented midpoint
each. A single represented edge cannot contribute both
labels to the same nontrivial split, since moving the
cut across its token changes its side. This argument
allows ignored subdivision vertices and unrepresented
tree edges.

For a distinct-chord sample the number of its three
even slots hitting F is at least one plus the number of
distinct nontrivial representative splits induced by its
two selected labels. Indeed the two cuts in a tree give
three connected components; two distinct nontrivial
splits put tokens in three components, whereas two equal
splits put tokens in two. Each qualifying label belongs
to 2k-2 distinct-chord samples. From this sum subtract
at most one for each split class of size two, because
a repeated contribution can occur only for the sample
selecting those two labels. Across all distinct-chord
samples the number of omission slots incident to F is
therefore at least
  2k(k-1) + (r+s)(2k-2) - floor((r+s)/2).

In each represented same-chord sample add credit or
capacity at least the number of its two marked edges
in F. For crossing this was preassigned. For noncrossing
the middle slot contains its own represented marks,
and there is another slot hit by a representative on
a different chord (that chord lies on an outside side
of the selected one). Thus if m=|F| the total Hall
capacity minus demand m(2k-1) is at least
  2(k-1)(k-r+s) - floor((r+s)/2).
Here we used m<=2r. If r<k or s>=1, the first term is
at least 2(k-1) and the subtracted term at most k.
If r=k and s=0, every tree edge is a leaf edge (the
whole tree is a star); all k qualifying splits isolate
different individual tokens since k>=3, so there is
no duplicate subtraction and the lower bound is zero.
If r=1, distinct-chord samples alone supply at least
2k(k-1)>=2(2k-1), for k>=3. The empty case is vacuous.

This proves capacitated Hall with demand 2k-1 per
mark in sample-slot units, reduced by the fixed crossing
credits. Allocate at most one eligible even mark
omission to each remaining state, obtaining connected
parity completions. Every noncrossing and corrected
crossing sample has base multiplicity at most 4/3
before these further omissions. Omitting a mark saves
two copies; the demand gives precisely loss 2/(3k)
from its base average, the required coordinate budget.

Consequently for any fixed winding k>=3, a long ring
whose factors admit such a noncrossing mark bijection
has the coordinatewise 4/3 cap for arbitrary cable
wiring: combine these local laws with the general
matching-subgroup reachability argument. There is no
bound on k in the local result. For a ring of uniform k,
adjacent normalized flip matchings form a 2k-cycle.
The alternating adjacent-swap sorting network on its
path has 2k stages, so every permutation is a product
of at most k paired subgroup steps. Thus the two-layer
growth recurrence with N=(2k)!, subgroup size 2^k,
and diameter k gives a finite sufficient ring length.
This covers progressively larger non-half-integral
classes under a fixed mark geometry. It does not
assert all bijections are valid at arbitrary
factors, nor does it handle general quotient topology.

## No additional geometric assumption is needed

Any balanced cyclic word of distinct left/right marks admits a
noncrossing perfect pairing of opposite types: while marks remain,
there are two adjacent opposite types in the remaining cyclic
order; pair them, delete them, and repeat. Their chord cuts off
an interval containing no remaining mark, so it cannot cross any
chord subsequently added. Consequently the preceding analytic
local theorem applies to every order of distinct marks, with
a factor-specific fixed mark correspondence and every compatible
choice of the endpoint flips. The arbitrary wiring phase proof
permits any such fixed mark correspondence.

For clarity, let N=(2k)!, B=2^k, and set r=B^2 after two layers
(the adjacent flip subgroups intersect trivially). If r<=N/2,
the two-layer mean-distance argument with pair diameter k gives
growth at least r/(2k) every two further layers. Indeed for
adjacent flip subgroups H,K the 2k-vertex alternating path
odd-even transposition network sorts in 2k stages. Deleting an
edge of the alternating cycle provides the requisite alternating
path subgroups; any permutation is thus a product of at most k
copies of KH. For a set R with |R|=r, writing
delta=|KH R|-|R|, every group element g satisfies
|gR minus R|<=k*delta, by telescoping along such a product.
For uniform g the left side averages r(1-r/N). Therefore
delta>=r(1-r/N)/k. The rounded growth uses multiples of B;
the bound needs no choice of special wire alignment.

After above-half reachability in each of two ring segments, the
pigeonhole intersection gives the required target phase. This
proves coordinate 4/3 for arbitrary distinct-mark uniform-winding
rings of sufficiently many factors for any k>=3, using only
analytic local laws and an O(k^2 log k) sufficient length
bound. Smaller individual thresholds remain valid when supported
by exact certificates. Repeated physical marks and mixed windings
are not covered by this general argument.
