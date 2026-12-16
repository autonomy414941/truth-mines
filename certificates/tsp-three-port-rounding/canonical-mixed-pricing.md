# Exact pricing of canonical path terminal laws

Let x be a path subtour point. Write w for its core vector after
deleting s and t; let alpha_i=x_si and beta_i=x_ti. The core is
connected, each terminal profile sums to one, and Gamma=alpha+beta
is the weighted core degree deficit and has total mass two.
For a nonnegative core edge-price vector c, write C_c for the
minimum price of a connected Euler spanning multigraph of the core.
Let D_c(i,j) be the minimum connected spanning price with odd set
{i,j} if i and j differ, and C_c otherwise. Let OT_c(alpha,beta)
denote the minimum expected D_c over couplings of the two profiles.

**Exact criterion.** A canonical mixed law on x exists if and
only if, for every c>=0 on the positive core support,

    2 OT_c(alpha,beta) + C_c <= 4 c(w).

If specified core edges are required to be present in all states,
take the minima C_c and D_c over those restricted states; the same
characterization holds. The shortest-path metric interpretation
below is for the unrestricted minima.

## Proof

In odd mode a canonical terminal is a leaf, and removing the
two leaves leaves a connected spanning core multigraph with exactly
the selected endpoints odd (or none if the indices coincide).
The joint law of the selected labels is any coupling of alpha and
beta. In even mode each terminal attaches by two copies of a
single label, so deleting both attachments leaves an Euler core
and their selections may be independent of that core. Conversely
every core law with these modes and label distributions gives
canonical complete states by adding those terminal multiplicities.

For given prices c the cheapest possible mixed expected core cost
is therefore (2/3)OT_c+(1/3)C_c, with no terminal price or budget
terms left to impose. Positive odd edge multiplicities and
positive even edge multiplicities may be trimmed to one and two,
respectively, preserving connectedness, parity and any compulsory
edges. Thus the set of possible expected core vectors for the
finite laws with prescribed label marginals is compact and convex.
Its upward closure is closed, and its separation from (4/3)w
would use nonnegative edge prices. This proves the equivalence.
In the unrestricted problem the prices can be computed by exact
path and cycle optimization on the shortest-path metric closure:
shortcuts preserve prescribed endpoints, and metric edges
expand to paths of the same cost in the support.

This supplies an objective separation test for the canonical
interface, but is not a polynomial-time algorithm for unrestricted
cores: the pricing minima include metric TSP itself.

## Simple cut inequalities are not an obstruction

For each proper core split S, put d=w(delta S). Core subset
inequalities give d>=max(Gamma(S),2-Gamma(S)). In even mode
each split needs two traversals; in odd mode it needs two
unless the selected labels are on opposite sides, and needs at
least one then. Thus a necessary cut condition is
Pr[opposite labels at S]>=3-2d. It is vacuous when d>=3/2.

Splits with d<3/2 are pairwise noncrossing. If two crossed,
their four nonempty sectors would have sum of cut loads at least
8-Gamma(core)=6; each intersector edge is counted twice in that
sum, and at least once by one of the two split cut loads. Thus
the same sum is at most twice the sum of those loads, less than
six, a contradiction. Choose the Gamma-mass-at-most-one side
of each such split. The selected sides are laminar up to null
labels: if two nonnested small sides cover the core, their
Gamma-intersection must be zero. Their inclusion-maximal
positive parts are pairwise disjoint. A coupling can avoid
placing both labels in the same such part: for a row set
inside one part weighted Hall follows from part mass
alpha+beta<=1; rows from different parts or an unconstrained
row have all columns as neighbors. Consequently every small
side has opposite-label probability exactly its Gamma mass,
the maximum allowed. This meets 3-2d by d>=2-Gamma(S).
So these cut-wise lower bounds can always be met simultaneously.
Neither this fact nor the pricing criterion proves the full law.

## The two-Hamilton-path specialization

For core weight (P+Q)/2 and the two half-weight terminal profiles
on the endpoints of P and Q, respectively, the tight exact
canonical law in [the Hamilton-core theorem](canonical-mixed-hamilton.md)
implies the pricing inequality for every c. This applies to
arbitrary path pairs, not just those of bounded exchange distance.
Possible obstructions therefore require a non-Hamilton-decomposable
core, or a different interface constraint. The pricing criterion
remains exact for all cores.


## A cyclic composition obstruction despite canonical laws

Consider one two-rail calibrator block, with two unit-weight
rails and its two core cap edges of weight one half. The split
between the two rails has only those two core edges crossing it.
In even mode a connected canonical state restricts to a connected
Euler core so this split needs at least two copies. In odd mode
it needs at least one if the selected endpoint labels lie on
opposite rails and at least two otherwise. The two core cap edges
have total expected budget four thirds, already exhausted by
two copies with probability one third and one copy with probability
two thirds. Thus every canonical odd state must select opposite
rail labels. This conclusion concerns every canonical law of
the block, not just the explicit construction.

Put an odd number of identical two-rail blocks around a ring,
with a width-two seam of two half-weight edges matching equal
rail labels at each adjacency. A simultaneous canonical odd
state cannot exist: traversing each block flips its rail label,
and the matching seams preserve the label. The composition
returns the opposite label instead of the original. This is an
obstruction to cyclic gluing with prescribed canonical modes,
not a counterexample to a tour four-thirds law. Other rounded
states may change the interface, rather than synchronize these
canonical modes. Linear gluing and unit-edge ring gluing do
not run into this label obstruction.
