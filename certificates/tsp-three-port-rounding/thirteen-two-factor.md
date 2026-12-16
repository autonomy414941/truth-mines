# All real thirteen-slot 2-factor residual supports

Suppose a local block has three ports, five prescribed unit pairs,
and every slot has exactly two positive residual incidences.
The residual support is a simple disjoint union of cycles. Along
an odd cycle all weights are 1/2; along each even cycle they
alternate t and 1-t. There are at most two even cycles, since
the thirteen slots also contain at least one odd cycle and
3+4+4+4 exceeds thirteen. The strictly positive real weight region
on each support is therefore of dimension at most two before the
pair-union cuts. Support-degenerate faces with a residual unit
are independently reducible to at most eleven slots.

Enumerate the ten unordered partitions of thirteen into cycle
lengths at least three. For each support, treat every slot subset
of sizes 4,6,8,10 as a potential active pair-union equality.
All true non-half-integral positive extreme points have as many
independent active cut equations as even-cycle parameters. The
exact checker enumerates their intersections, checks strict
positivity, then assigns the five prescribed nonedges and the
remaining three port labels. During pairing it checks every union
as soon as the union is formed, and at a completed pairing it
checks full active rank. Pair-singleton cuts are automatically
equalities by residual degrees and by the assigned pair being a
nonedge. Only non-half-integral extreme representatives are retained,
since the half-integral case was verified independently.

The 7,672 normalized presentations yield 176 weighted orbits
(3,778,560 fixed-port/fixed-pair labeled points). All are
quarter-integral. Their residual cycle shapes are (3,4,6), (3,10)
or (5,8). Every orbit has an exact robust law with three
equally weighted states, one per even port. The checker
verifies rank, cut feasibility, connectivity, node parities and
subdivision-stable edge loads; dropping one orbit is rejected.
This completes all real thirteen-slot local blocks under the
degree-two residual-support hypothesis, not all thirteen-slot
blocks.
