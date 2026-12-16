# An equivalent mixed-parity formulation of the four-thirds conjecture

All laws below are distributions of spanning, connected multigraphs
on positive support, with edge multiplicities bounded in expectation.
A path subtour point for terminals s,t has degree one at the terminals,
degree two elsewhere, and cut lower bounds one for separating cuts
and two for nonseparating cuts. Call a law **mixed** if its odd-degree
set is {s,t} with probability exactly 2/3 and empty otherwise.

**Theorem.** The symmetric subtour four-thirds conjecture is equivalent
to the existence, for every path subtour point x and terminals s,t, of
a mixed law with expected multiplicity at most (4/3)x edgewise.

The ordinary pointwise tour formulation is equivalent to its
all-metric-cost formulation: from the edgewise law shortcut tours.
Conversely use any nonnegative support prices as shortest-path
metric, then expand the metric tour back to a support multigraph
of the same cost. The metric LP objective is at most the cost of
the original fractional support vector. Separation from the upward
closed convex hull of tours (multiplicities may be truncated to
zero, one or two) supplies the edgewise law.

This equivalence distinguishes pure path rounding, for which the
standard path LP has a 3/2 lower bound, from mixed parity rounding.
It does not resolve either direction of the conjecture. In the
articulation-chain module, attachments can be coupled to cross the
whole chain with probability exactly 2/3: two Bernoulli marginals
in [1/3,2/3] allow that disagreement probability. Their internal
block question is therefore exactly this mixed formulation, not
a universal four-thirds bound for pure paths.

## Mixed paths imply tours

Split one vertex v of a tour subtour point into the two terminals
s and t. Split each v-edge's weight equally between its two
copies. The two terminal degrees are one and old degrees remain
two. A cut separating the terminals receives exactly one from
terminal incidences alone, and a cut not separating them inherits
its old bound. Apply the mixed law, then identify s and t:
both parity modes become Eulerian and each original edge's
expected load is the sum of its split copies.

## Tours imply mixed paths: ring and two-rail calibration

Fix a path subtour point x. Arrange m disjoint copies of x and
one auxiliary path point in a ring, joining each t endpoint to
the next s by a new unit edge. This is an ordinary subtour point.
The new edges give every terminal total degree two. Two partial
blocks' internal cuts supply at least one each. If only one
block is partial, a nonseparating cut already supplies two,
while a separating cut also crosses a connector somewhere around
the ring (by the parity of membership changes in the cyclic
terminal sequence). A cut with no partial blocks crosses at
least two unit connectors.

The auxiliary path point is the standard two-rail path lower-bound
support (see [Traub--Vygen, Fig. 14.2](https://www.or.uni-bonn.de/tspbook/book.pdf#page=323)).
Two vertex-disjoint paths of length L have rail weights one.
At each end a triangle of three half-weight edges joins the two
rail endpoints and its own terminal. Its path LP feasibility
can also be seen directly: two crossing rail edges suffice; one
requires a nontrivial cap triangle, contributing another one;
with no rail crossings, differently selected rails give two
nontrivial cap triangles, and otherwise any changes in membership
are isolated terminal choices with the correct cut bounds.

Apply the presumed four-thirds law to the ring. All connector
multiplicities have the same parity, from the even cut around
each block. Call its odd probability p. For any state, each
component inside a block must contain a terminal. A split
block therefore has two components with different terminals.
Around a ring, there can be at most one split block or missing
connector in total, since a second such break disconnects the
global state. In odd mode each block is connected: its two
odd terminals must belong to the same component. Odd mode
uses at least m+1 connector copies, even mode at least 2m.
The total connector budget gives, for m>=2,

    p >= 2/3 - 2/[3(m-1)].

In the auxiliary block, each rail has constant edge parity by
the degree parity of its interior vertices. Their xor is the
connector parity (take the cut separating the cap terminals);
no rail can omit two edges without disconnecting an interior
piece. In odd mode one rail uses every edge at least once and
the other needs at least 2(L-1) copies. In even mode the two
rails either are both odd (at least 2L copies) or are both
even (at least 4(L-1)>=2L copies for L>=2). The total rail
budget of 8L/3 therefore gives, for L>2,

    p <= (2L/3)/(L-2).

Select a copy of x uniformly from the m such copies, and
restrict the rounded state to it. Its original edges' expected
charges are at most (4/3)x. If it is split, add twice any fixed
s-t support path, repairing connectivity without changing the
odd set. The repair occurs with probability at most 1/m and
raises each edge expectation by at most 2/m. Now truncate every
positive odd multiplicity to one and every positive even one
to two, retaining support connectivity and parity. There are
finitely many such states on fixed support. Along a convergent
subsequence as both m,L tend to infinity, the edge budgets
give exactly the mixed law and the two bounds force p=2/3.

## The calibrator itself has a mixed law

The classical pure-path lower bound is not an obstruction to
the mixed property on that same instance. In odd mode choose one
rail uniformly to use once and omit a uniformly selected edge
from the other rail and double its other edges. At either cap
use the direct rail-endpoint edge and the edge joining the
even rail to the terminal. This is a connected s-t state.
In even mode use both rails once and, in each cap, use the
two edges incident with the terminal. The resulting Euler
state is connected. Odd with probability 2/3 and even with
probability 1/3 gives cap loads exactly 2/3 per edge, and
rail loads 4/3-2/(3L). These are within the four-thirds budgets.
This provides a solvable mixed family despite its asymptotic
pure-path gap of 3/2.
