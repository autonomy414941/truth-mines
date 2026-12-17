# Splicing two factor rings at a four-group factor

Take a factor quotient consisting of two cycles with exactly
one common factor. Each ring has uniform winding k>=3 (the
two values of k may differ), distinct marks at all its factors,
and enough factors to apply arbitrary-wiring phase closure.
In the common factor its four bundle mark groups occur in
four contiguous blocks, with the two groups for each ring
consecutive. All other edges inside factors have weight one.
Marks from distinct groups may share an endpoint, after the
usual compulsory zero-length separation. Then this figure-eight
quotient admits a coordinatewise 4/3 Eulerian law.

Cut the common factor at two unmarked edges separating the
two rings' blocks, obtaining two paths, one carrying each
ring's pair of mark blocks. Add a weight-one virtual edge
closing each path into a cycle. Each resulting ring fits the
analytic model. The virtual edge is a gap between its groups,
called the central gap after reversing both ranks if needed.
At each ring use a local law at this factor which, conditional
on the virtual edge being used twice, has probability at most
one half of becoming disconnected when both copies are removed.
The required local assignment is proved below.

Both local virtual edges have multiplicity one with probability
2/3 and two with probability 1/3, since every unmarked edge
is odd in two of the three equally weighted states for every
label pair (including the crossing corrections). Removing
a single copy from a connected Eulerian multigraph never
disconnects it: every edge occurrence lies on a cycle and
a singly-used edge cannot be a bridge. In the twice-used
mode couple the two component laws so that they are never
both disconnected after removal. Such a coupling exists
because each conditional failure probability is at most 1/2
(join the two binary flags with disjoint failure events, then
sample each law conditionally). Removing an underlying edge
and its copies creates at most two components, each containing
one chain endpoint. At least one side stays connected and
the two actual weight-one connector edges join every piece
when given the common virtual multiplicity. They also restore
the endpoint parities. Their mean usage is 4/3. Original
other edges retain their marginal laws and bounds. This
argument uses one splice only: safety under individual
deletions does not imply safety under multiple deletions.

## Low-disconnection Hall allocation at the central gap

Use the grouped noncrossing proof. For distinct selected ranks
r<s the even regions are outside the outer chord, inside the
inner chord, and the middle. The central gap lies in the
inside region, so any omission in either other slot is safe
(for the mode of such a slot the central gap is odd). For
a same-rank crossing preset at most one slot can be unsafe
because only one of the three states has the gap even.
Ignore all same-rank slots when constructing a preferred-only
matching. The full matching from the Hall theorem still
exists after crossing credits. Any maximal-cardinality
preferred-only matching of slots to marked-edge demands can
be augmented to a full matching without unmatching its
already occupied slots. Thus an upper bound on the largest
preferred-only Hall deficit plus the at most k crossing
presets bounds the total unsafe states.

For a nonempty mark set F let r be its number of represented
ranks and a the smallest such rank. Choose one representative
per rank. The outside region is guaranteed to meet F when both
sampled ranks exceed a, or when the smaller rank equals a
and its singleton label places the representative on the
outside. This contributes at least 2(k-1-a)^2 preferred
slots. A label's cut has index equal to the number of
representatives on its outside side. The k paired ranks
produce bins of sizes n_0=2a+1 and n_r=2(k-1-a_r)+1 at the
ends, with n_j=2(a_j-a_(j-1))>=2 for interior bins, where
a_j are the ranked representatives starting at a_0=a.
The middle region meets F whenever the two selected
cut indices differ (apart from excluding same-rank
samples). This gives binomial(2k,2) - sum binomial(n_j,2)
- r preferred slots. Distinct samples contribute these
two slots independently.

Its demand is at most 2r(2k-1). For r>=2, at fixed a,r the sum
of binomial(n_j,2) is at most
 binomial(2a+1,2)+(r-2)+binomial(2+2u,2), u=k-a-r,
by convexity, allocating all remaining bin sizes to one
interior bin. For r=1 use the two bins exactly. Substitution
bounds the deficit by
 5k-3-3a-u(4k-2u-3) <= 5k-3   (r>=2),
 2(a^2-k^2+3k-1) <= 2k        (r=1).
The empty subset entails no deficit. Thus at most 6k-3 states
are unsafe, including the crossing presets. Conditional on
twice-used gap there is one even-gap state for each of the
k(2k-1) label pairs. The safety bound is therefore 3/k,
sufficient for k>=6. For k=3,4,5 an exact integer-cost
allocation replay checks every endpoint flip vector and
finds maxima 7 of 15, 10 of 28, and 13 of 45 respectively.
This completes the figure-eight splice for every k>=3.

## Sharper analytic safety, including small k

The safety bound improves to (3k-2)/(k(2k-1)) for every k>=3.
Here are the extra slots that close the previous deficiency.
Let f_i in {0,1,2} be the number of selected marks of F at
rank i; m=sum f_i. At a same-rank crossing the fixed net
credits are f_i and the unsafe preset count is one.
At a same-rank noncrossing the safe middle slot meets own
rank i if f_i>0, and the safe outside slot meets a smaller
represented rank whenever i>a. Hence the net contribution
(credits plus safe slots, minus unsafe presets) of rank i
is always at least f_i-1. After summing, our old bound for
unsafe count improves by m-k. For r>=2 substituting
m<=2r now gives
  4k-3-a-u(4k-2u-5).
For r=1 the improved upper bound is 3k-2 (use its actual
m<=2), and the empty-set case is at most k. If u>=1,
the displayed bound is at most 2k-2 since u<=k-2.

When u=0 the represented ranks form a consecutive suffix.
For each represented i>a obtain one additional unit beyond
the preceding bound as follows. If only one of its marks
is in F, the replacement m<=2r already leaves at least
2k-2 units of slack, which can pay for this index. If both
are in F and its same-rank chords do not cross, its
same-rank sample has two safe slots, not the one allowed
by the lower bound f_i-1. If both are in F and its
same-rank chords cross, select the pair of labels at ranks
i-1 and i whose cut indices are equal at their shared
boundary (successor of the former representative, predecessor
of the latter). Its middle slot was not counted by the
cut-index argument, but it contains the other mark at
rank i: crossing makes its endpoint cut follow that mark,
while the earlier rank cut cannot reach it. Hence this
middle slot is safely available. These extra slots are
distinct as i varies. Subtracting the resulting r-1
units gives at most 3k-2 unsafe states also when u=0.
This fixes the two-ring safety condition analytically
for all k>=3; the small-winding replay is an independent
check, not a premise of the bound.

## A tree of ring pieces

More generally the factor quotient may be a cactus made
from rings, with the following restrictions. At a shared
factor each incident ring contributes a single interval
of two contiguous mark groups in the physical factor cycle.
The incident ring intervals partition the marked groups
up to unmarked gaps. Cut once in each separating unmarked
gap; each interval receives a distinct virtual edge
between its two endpoints. Distinct marks can first be
split at shared vertices using compulsory zero-length gaps.
The resulting isolated rings each have a uniform winding
k>=3, possibly different among rings, and must be long
enough for their own phase closure. A factor in one
isolated ring has at most one such virtual edge.
Require at every shared factor
  sum over its incident rings of (3k-2)/(k(2k-1)) <= 1.

For an isolated ring use the low-disconnection local law
at each virtual-gap factor. This is allowed independently
at different factors: each law has its own exact
uniform singleton and pair maps, and phase composition
preserves the full prescribed local average.

At a junction sample a common virtual multiplicity, with
one and two having probabilities 2/3 and 1/3. In the
twice-used case the conditional failure marginals fit an
exclusive categorical distribution by the sum bound.
The entire block--junction incidence graph is a tree.
Root it at a ring, and couple descendant ring states at
each junction conditionally on the already sampled parent
state, using that categorical distribution conditional on
its flag and choosing each child by its own conditional
law. This preserves each full ring law and ensures at
most one unsafe side per junction.

Perform every twice-used junction splice first. To see
joint connectivity rather than infer it from separate
deletion events, note that the virtual and opposite
cross-group gaps both occur at least once. In singleton
mode they have opposite parities and their combined
multiplicity is three. In pair mode their parities agree.
Their total mean is 8/3, since each unmarked edge in the
local ternary proof is used once with probability 2/3.
Thus both gaps are odd in every pair-mode state: the
twice-used virtual gap occurs only in singleton mode.
In that mode a deleted virtual gap either leaves its
local factor connected, or separates off a fragment with
NO original bundle seam endpoints. Indeed its only
possible other missing edge is an even marked edge, and
both omissions are in the same even arc. The other
component contains both seam endpoints. Since another
virtual gap cannot be in that same isolated factor,
deleting all twice-used unsafe gaps simultaneously leaves
each ring with one connected original-seam core plus a
separate endpoint fragment at each unsafe factor.

At a twice-used junction the actual connectors join the
intervals cyclically, on both copies. All incident cores
therefore merge into a connected component: if one side
is unsafe, the connector cycle opens at just that side
and attaches its one fragment as well. Grouping all
twice-used junctions contracts a forest of the
block--junction tree. The resulting graph components
are connected Eulerian; their remaining single virtual
edges are all nonbridges. Perform the singly-used
junctions successively. Each involves distinct current
Eulerian components by the residual tree, deleting one
single edge in each preserves connectivity, and their
original cyclic connectors reconnect the components.
Endpoint parity is preserved in both stages, and every
actual connector has coordinate mean 4/3, while all
other edge marginals retain their local budgets.

This proves a cactus-quotient subclass, not arbitrary
cactus wiring: interleaved interval allocations and
junctions that violate the safety sum are not covered.
