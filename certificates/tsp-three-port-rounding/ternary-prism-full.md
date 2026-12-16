# The exact fixed-law criterion for the equal ternary prism

Expand one prescribed unit edge of a three-port block into three
prescribed pairs (A_i,B_i), i=0,1,2. The internal residual graph
has a triangle on the A slots and a triangle on the B slots,
with all six horizontal weights 1/3. Attach the original
exterior incidences in three groups of mass 1/3 on each side.
As shown in the companion obstruction note, this is a feasible
local fractional point whenever the contraction is feasible.
Fix any robust four-thirds law of the contraction, with those
exterior attachment labels.

**Criterion.** A robust lift preserving the joint exterior
multiplicity law and having a connected interior exists if
and only if, for each i, the exterior parity at A_i differs
from that at B_i with probability at least 2/9.

Necessity holds at the cut of the i-th prescribed pair inside
the prism. The horizontal crossing count is positive by interior
connectivity. It is even when the two exterior parities agree and
odd otherwise, so it has expectation at least 2 minus their
disagreement probability. Its four horizontal edges have combined
budget 16/9. This also explains the actual contraction law in
the obstruction note.

## Exact adaptive lift

A boundary type consists of the compressed unit multiplicity
s in {1,2}, plus six exterior parity bits h. The XOR of the
three bits on each side is the parity of s, so there are 32
types. Write x for their probability law. The standard unit
budget gives P(s=2)<=1/3; the six group budgets give
P(h(v)=1)<=4/9 for each outside attachment group
(each has fractional mass 1/3). The criterion gives three
additional linear lower bounds, P(h(A_i)!=h(B_i))>=2/9.
Use exactly these ten inequalities, together with nonnegativity
and normalization, to form the outer type polytope.

It has 132,972 vertices, in 11,652 orbits under simultaneous
permutations of the three pairs and exchange of the columns.
The exact fixture gives a joint distribution on boundary
types and internal states at every representative. An internal
state uses each prescribed unit once or twice, is connected,
and has odd set equal to the odd exterior slots. The checker
verifies exact type masses, all horizontal budgets 4/9,
and all three prescribed-unit budgets 4/3. No numerical solver
is used in replay. The full joint convex combination of these
vertex laws applies to every admissible type vector. Disintegrate
the combined law conditional on the type of each actual exterior
state; this preserves its original joint multiplicities, not
merely the type marginals. The connected interior then preserves
global connectivity after the expansion. This is adaptive to the
exterior law, not an assertion of one fixed per-type rule for
all input distributions.

## Complete boundary enumeration

Scale the type masses by nine. Start from the simplex on 32
types, and clip it successively by ten affine halfspaces:
the three disagreement bounds, the compressed-even bound,
and the six attachment bounds. A clip retains feasible old
vertices and adds exactly the intersections of the new
hyperplane with strictly crossing old edges. Two distinct
vertices span an edge exactly when the common active rows
restricted to their union support, including normalization,
have rank one less than that support size. This follows
because the common active constraints define the smallest
face containing both vertices. The enumerator computes the
intersection in exact rational arithmetic, checks its feasibility,
and records each completed clip. All matrices in the rank
test have entries 0 or ±1 and at most eleven rows, so any
minor has absolute value at most 11^(11/2), below 1,000,003.
Rank over that prime field therefore equals rank over the
rationals; the executable also rechecks retained edges
using an independent integer elimination in Python.
The heavy replay compares the full regenerated orbit keys
with the packaged law keys.

This theorem is restricted to the equal ternary prism and
a specified exterior law. It does not make every compressed
law admissible, nor claim that arbitrary ternary atoms or
arbitrary boundary partitions can be refined recursively.

## A real obstruction to choosing the matching

Even if the exterior incidences on each side are already
partitioned into three groups of mass 1/3, it is not always
possible to choose a permutation matching the left and right
groups so that all three disagreements reach 2/9. The separate
Hall checker gives an actual eleven-slot robust law for which
one selected left group has disagreement at most 4/27 with
every right group. Thus this law fails every prescribed
pairing of the two triples. The example is about preserving
the chosen exterior law and those groups; it does not obstruct
reselecting the law.

The standard replay reads compact XZ files through the Python
standard library. In the boundary file each record gives
a positive common denominator and the 32 numerators in
lexicographic parity-bit order, all unsigned base-128 varints.
In the law file each record gives a common denominator,
row count, then triples of type index, nine edge
multiplicities packed as a base-three integer (six horizontal
edges in lexicographic column order, then the three prescribed
units), and positive weight numerator. The independent checker
verifies both file coverage and every row; truncating the
last law is rejected.
