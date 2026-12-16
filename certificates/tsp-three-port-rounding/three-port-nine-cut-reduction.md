# A 40-inequality description for the nine-slot local cut rule

Write P for the three ports and U for the three prescribed pairs
covering the internal slots. Residual y is nonnegative, zero on U,
and has degree one at every slot. Then the 510 labeled cut conditions
are equivalent to the following 40 additional inequalities on y,
where A is a set of slots and the left side is y(E(A)):

1. A one port plus one whole prescribed pair, bound 1 (9).
2. A one port plus two whole prescribed pairs, bound 2 (9).
3. A union of two whole prescribed pairs, bound 1 (3).
4. A all three ports, bound 1/2 (1).
5. A one internal slot plus one whole other prescribed pair,
   bound 1 (12).
6. A one internal slot plus both whole other prescribed pairs,
   bound 2 (6).

For any cut let c count prescribed matching crossings. Its x-cut
capacity is c+|A|-2y(E(A)). For a cut separating ports orient the side
to contain one port. If c>=1 it already meets its bound. If c=0 the
side contains zero, one, two or three entire fixed pairs. Zero is
automatic; one and two give 1 and 2 above; three leaves the
complementary two ports, whose cut follows from 4. For a cut not
separating ports orient the side to contain none. If c>=2 the
threshold is already met. If c=0 it is one, two or three whole
pairs: one is automatic as y vanishes on prescribed edges, two gives
3, and three is the complement of 4. If c=1 there is one partial
pair plus zero, one or two whole pairs: zero is automatic by the
degree equations and the others give 5 and 6. Each of the 40 listed
inequalities is thus a necessary original cut as well. This is a
description, not a claim that every inequality defines a facet.
