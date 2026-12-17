# Repairing a split real routing by paired omission roles

The cyclic group order AABCCB at a three-ring junction is
a minimal example where neither adjacent real matching
combines with the exterior-arm matching into one cycle.
Nevertheless, with distinct marks, uniform winding k>=5
and sufficiently long exterior arms, it admits coordinate
4/3. The proof fixes the topology left open by the
single-junction interleaving theorem, rather than imposing
its single-cycle sufficient condition.

Use M0 on positions (0,1),(2,3),(4,5). The first artificial
cycle contains ring A alone, and the second contains B and C
with two grouped artificial factors. In the second one use
the same grouped rank-reversal correspondence at both
factors, with noncrossing endpoint pairing (parameterize
each endpoint match so that the left and right occurrences
of a rank give a common cut boundary). Long arm transfer
allows the same sampled label pair and mode across its two
artificial factors. Its omission roles will differ, however.

Uniform two-label samples give two cut boundaries u<=v
on the common rank line 0,...,k. Boundary weights are one
label at 0 and k, two labels at each intermediate boundary.
Each rank has two marks, one on either side. The outside
region (ranks <u) is the even arc of the singleton with the
virtual gap used twice. The inside region (ranks >=v) is
the even arc of the singleton with the virtual gap used
once. The pair mode's even subset is the middle region,
ranks u,...,v-1. Every mark in a region is even in that
state, and both sides of a rank belong to the same region.
Every edge is odd in two of the three modes, so the
omission demand per physical mark per factor is 2k-1 in
uniform sample/state units as in the noncrossing proof.

## Doubled rank allocation

Across the two factors merge the identical-index slots.
The outside, inside, and middle slots have capacities
two, one, and two respectively. An allocated unit picks
a rank present in the region, not a particular mark.
Each rank demands 4(2k-1) units, covering both factors
and both marks. Additionally close k-1 distinct outside
slots whose lower cut is 1 (there are at least 2k-3
such slots using a fixed label at boundary 1 and a label
at boundary >1). The 2k-1 outside slots with lower
cut zero are already empty. These 3k-2 unavailable
outside slots will be used to bound the probability
that either factor is unsafe in the doubled-gap mode.

Prove the integral allocation by capacitated Hall.
Let t be the size of a nonempty rank subset, a its
minimum, b its maximum, c=k-1-b and u=k-a-c-t.
The outside slots hit by the subset are counted by
C(2k-2a-1,2), the inside ones by C(2k-2c-1,2), and
the middle ones by C(2k,2)-sum C(d_i,2), where the
cut-boundary bins relative to the subset have sizes
d_0=2a+1, d_t=2c+1, and interior sizes at least 2.
There are no same-rank exceptions here because the
cuts are allocated by actual integer boundaries and
identical choices at a boundary yield a middle of
length zero. For t>=2 the sum is at most
C(2a+1,2)+C(2c+1,2)+(t-2)+C(2+2u,2),
by putting all excess size in one interior bin.
Count capacities two/one/two, subtract 2(k-1)
even if none of the closed slots are incident, and
subtract the demand. Using k=a+c+t+u, the lower bound
on slack is
  2a^2+8ac+(4t-9)a+12au+4c^2+(8t-12)c+16cu
  +2t^2-11t+7+(12t-19)u+6u^2.
For t>=5 every coefficient and the constant term is
nonnegative. For t=4 the constant is -5 and some
a,c,u is positive, adding at least 9. For t=3 the
constant is -8 and a+c+u>=2 adds at least 10.
For t=2 the constant is -7; positive c or u adds
at least 8, and otherwise a>=3 adds at least 15.
For t=1 use only its two end bins; the slack is at
least 2a^2+8ac-5a+4c^2-4c-2, nonnegative for
a+c=k-1>=4 (check one variable zero separately).
Thus Hall holds for all k>=5.

In any slot assign its at most two units to different
factors. Choose a common fair swap of the two roles and
a common fair side (left or right mark of the allocated
rank). Every physical mark receives one fourth of its
rank's demand in expectation. These assignments preserve
each factor's 4/3 budget and local connectivity before
virtual deletion. In singleton once-used mode at most
one factor omitted an edge, so at least one retains
a connected path after virtual deletion. In singleton
twice-used mode, if both factors separate a fragment,
their omitted marks are on the same side of the common
virtual gap, so the fragments lie on the same oriented
side. The event that at least one is unsafe has conditional
probability at most 1-(3k-2)/(k(2k-1)), by the closed
and empty slots.

## Restoring the junction

The A-only ring can use the grouped safety law with
conditional failure probability at most (3k-2)/(k(2k-1)).
Synchronize its mode and virtual multiplicity with the
B/C ring, and anti-couple their doubled-mode failures.
In the singly-used singleton mode, the B/C ring has at
least one bridge left between the B and C exterior chains
when the virtual edges are removed. The real connectors
A1.end--B0.start and B1.end--A0.start then also attach the
A arm, even if its own artificial factor split. In pair
mode the earlier 1+3 terminal split argument applies.
In the doubled mode at most one of the two artificial
rings is unsafe; if it is B/C, its two fragments are on
the same oriented side. Replacing the three virtual gaps
by the original connectors attaches every fragment.
Thus the entire graph stays connected Eulerian and each
restored connector has mean usage 4/3.

This repair extends to a junction where the components
of A union M1 can be joined by a spanning tree of
duplicated available bridges: each tree edge must have
two distinct artificial factors in one repair ring that
both link its two endpoint components if they remain
internally connected. Use disjoint such factor pairs and
give each pair the complementary omission roles. With the
same labelled sample and side coin in the repair ring,
unsafe fragments have common orientation, and the same
unsafe-probability bound applies. This statement still
needs the doubled-mode safety coupling against the
other artificial ring (or some separate bound in the
case of more rings); it does not claim arbitrary
interleaving or arbitrary quotient topology.
