# Mode-dependent transition splicing on an even factor quotient

Under the retained-pair law, all connected even-degree factor
quotients are allowed, provided groups are individually contiguous,
marks distinct, winding k>=3 is common and uniform, and the pure
arms are long enough for arbitrary endpoint-label permutations.
No A-trail or cactus hypothesis is needed. The retained-pair result
provides the transfer through the arms, not a statement for arbitrary
subtour supports.

## Two auxiliary graphs per orientation

Use M0 for either cyclically adjacent perfect matching of groups
at each hub and M1 for its complement. Each pure arm is represented
by a pair of groups in the perfect matching A (a loop arm still has
two distinct groups). Splitting by M0 gives artificial rings, namely
the components of A union M0. The M1 circuit partition is the
components of A union M1. A trade is indexed by an M0 interval.

Let B have the M1 circuits as vertices and one edge per trade, joining
the M1 components of its first and last groups. For a fixed side
epsilon (first or last) of the oriented interval, let C_epsilon
have the M0 rings as vertices, with the edge indexed by the trade
being the real connector in M1 touching that side. This is a bijective
indexing of the real connectors. Loops are allowed in both graphs.
Both full graphs are connected: A together with all physical hub
adjacencies is connected.

For each epsilon there exists a spanning tree T_epsilon of B whose
deletion in C_epsilon leaves that graph connected. For a proof apply
Edmonds' finite matroid intersection theorem to the graphic matroid
of B and cographic matroid of C_epsilon. With E the common index
set and c the component count on all vertices, the rank condition
for a common independent set of size |V(B)|-1 is, for every D subset E,
    c_B(E-D) + c_C(E-D) <= |D| + 2.
Indeed the graphic rank on E-D is |V(B)|-c_B(E-D), and the
cographic rank on D is |D|+1-c_C(E-D).

To prove the inequality, represent a B-component and C-component
as subsets of group positions. B uses A, all M1 and the kept M0
transitions; C uses A, all M0 and the kept epsilon-adjacent M1
transitions. Make their incidence bipartite graph, with one edge
per nonempty intersection. It is connected: arms identify both
components, and any consecutive groups at a hub belong to the
same B-component or the same C-component. Each nonempty intersection
has an even number of groups, since it is a union of A-pairs.

If D is empty there is one B-component and one C-component. Otherwise,
at a hub with d>0 deleted indices, the d missing B-transitions and
the d missing C-transitions alternate, because each missing C cut is
the consistently adjacent connector to its own missing B cut.
The resulting 2d runs have odd size, alternating singleton runs
and runs of size twice the spacing between missing indices minus
one. Each run lies in one intersection cell. A hub with no deletion
has all its groups in one cell, contributing an even number. Every
cell containing a no-deletion hub also contains a run from a hub with
deletion: follow arms through the connected subgraph of no-deletion
hubs to an adjacent deletion hub. Along these arms and inside every
no-deletion hub the cell label is unchanged. Thus every incidence
edge contains an odd run; because its total cardinality is even,
it contains at least two. There are 2|D| odd runs in total, hence at
most |D| incidence edges. Connectedness gives at most |D|+1 vertices,
which is stronger than the required inequality.

## Coupling once, twice, and pair modes

Use native excluded pairs at every grouped artificial factor and
all-crossing within-rank endpoint chords. Choose endpoint maps on
the arms so that the canonical labels match, including the allowed
pair law. Draw distinct ranks i<j and their two bits a,b uniformly,
then one of the three modes with equal probabilities. The grouped
even arcs are outside, inside, and middle. The outside singleton
(virtual gap odd) normally omits i's mark indexed a; the inside
singleton (virtual gap even) omits nothing; the middle pair
normally omits j's mark indexed b. The other mark of each of
these ranks is also available as follows: i's opposite mark is
in the middle region, and j's opposite mark in the inside
region. This follows directly from crossing the two endpoint
chords of each rank. If omitting j's inside mark detaches a
fragment after insertion, it is on the side designated by b,
with a common polarity at every oriented interval.

Choose the following three operations on a trade interval:
X cancels the outside omission in the once mode; Y adds the
inside omission in the twice mode; Z changes the middle
omission from j's mark b to i's opposite mark. For each fixed
rank pair and interval write the expected indicators as X_ab,
Y_ab and Z_ab. Mark expenditures are preserved if
    sum_b X_ab = sum_b Z_(1-a,b)  for each a,
    sum_a Y_(a,1-b) = sum_a Z_ab  for each b.
Use a common fair coin to choose T_0 or T_1 for X, use T_b
for Y, and use T_(1-b) for Z. These identities hold termwise
after summing the indicated two values, regardless of whether
the two trees have the same intervals.

In the once mode, cancelling the omission leaves its interval
connected after virtual deletion so it joins its two M1 circuits.
The chosen tree therefore joins the full graph. In the twice mode,
the selected fragments all face the same side. Real connectors
attach each fragment to a core and never to another fragment.
The unaffected core connectors form C_b minus T_b, connected
by construction. In the pair mode, an omitted mark in the middle
does not change the argument that the surviving three-seam core
connects both neighboring arms and the other piece has an arm
attachment. Original real connectors then join the artificial
rings. Restoring the virtual multiplicity preserves degree
parity at every endpoint, and the identities preserve all
4/3 marginal bounds. No change to seam label laws is needed.

The 12-ring fixed-selection obstruction disappears: its two
orientation trees can differ. Tests of a fixed common selection
do not refute the mode-dependent construction. The main theorem
does not address unequal winding or weights, short chains, or
supports that lack a factor quotient of this kind.

## Relation to prior work

The rank criterion used here is [Edmonds' matroid intersection
theorem](https://www.sciencedirect.com/science/article/pii/S0167506008708173).
The existence of a single adjacent-transition Euler circuit is a
classical A-trail problem and not automatic at higher degree; see
[Andersen and Fleischner](https://www.sciencedirect.com/science/article/pii/0166218X9580001K).
This manuscript avoids that premise by using separate direction
trees and mode-dependent omission accounting. The local numerical
conditions differ from the half-integral cycle-cut rounding of
[Jin, Klein, and Williamson](https://arxiv.org/abs/2211.04639);
the present factor points have uniform non-half-integral marks and
seams and impose long factor chains.
