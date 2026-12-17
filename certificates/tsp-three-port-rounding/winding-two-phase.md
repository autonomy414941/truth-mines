# Phase closure of a ring of winding-two bundles

Consider a cycle of q>=3 factor cycles, in which every bundle
is a winding-two alternating circuit of four seam edges each
of weight one quarter. At each factor the two marks from each
incident bundle are distinct and the four marks of the factor
are all distinct. Their deficits are one quarter, all other
internal edges have weight one, and all unmarked path lengths
are arbitrary. If marks share a vertex, split it into two
ports by a zero-length compulsory connector and contract
afterwards. Then there is a coordinatewise 4/3 law even
without a mixed closing bundle or product reset factors.

For each bundle, label the four ports on each side by
(a,b) in F_2^2: a names the internal mark of that bundle
and b names the endpoint. Local singleton maps on each factor
use permutations p taking (a,b) to (a+1,b+u(a)), for a
freely chosen Boolean u. At each physical bundle its matching
is transverse: the two endpoints of a mark on one side go
to different marks on the other side, since the alternating
circuit has winding two. Consequently its label map can be
written (c,d)->(a',b')=(d+f(c),c+g(a')) for arbitrary
fixed Boolean f,g determined by the matching itself.

The prescribed sequence of singleton maps can always be
chosen to close the circle. Substitution gives the recurrence
  a_(i+1) = a_(i-1) + e_i*a_i + d_i
with each coefficient e_i and constant d_i freely adjustable
through u_i. For d_i=0 its step on the two successive bits
has order two at e_i=0 and order three at e_i=1. Decompose
q into blocks of lengths two and three (q>=3) and use these
blocks of identical coefficients. The product is the
identity; the endpoint bits also return because each is
determined by its two successive mark bits and the adjacent
matching. Replacing a_i by a_i+c_i merely changes constants
d_i to d_i+c_(i+1)+c_(i-1)+e_i*c_i and preserves closure.
In particular if needed one can toggle an individual d_i
by changing c_(i+1) (q>=3), so as not to have only the reverse
permutation (3,2,1,0) at every site.

For the two-element subset mode, use at each factor either
the induced map of its selected singleton permutation or
the complement of that map. At a physical cable use its
induced permutation. Complements commute with every
permutation. Therefore the subset product is identity as
long as an even number of complements is used. The local
certificate covers both types of cyclic order (grouped and
alternating) and all eight combinations of singleton map
and complement choice except possibly one: for the reverse
singleton permutation the certificate uses only the
complement choice. The word "except" is about the supplied
certificate; no impossibility claim is needed. Thus if the
forced complement count is odd, choose one more at a
nonreverse site. If all sites are reverse and q is odd,
first use the translation of the recurrence to ensure a
nonreverse site. All local certificates are internally
connected in both modes.

Choose singleton mode with probability 2/3 and a uniform
initial label, or the two-element mode with probability
1/3 and a uniform initial two-element subset. Propagate
it by the closed permutations above, and sample every
local Eulerian completion conditioned on its determined
subsets. Each factor realizes its own verified exact law,
not merely its subset marginal. Every local piece stays
connected and every bundle is nonempty. Seam use is
(2/3)/4+(1/3)*2/4=1/3, exactly four thirds of one quarter.
Every internal edge meets the local cap. This proves the
claimed ring result without a product reset or a special
closing bundle.

The certificate checks 14 local laws, and a supplemental
script tests the algebra on all 16^3 physical transverse
three-bundle wirings and on longer rings. Mark coincidences
are not included in the theorem: some of these fixed
phase laws can fail for a collided mark. This is a new
closure mechanism for one non-half-integral ring class,
not a solution of general metric TSP.
