## Retained-pair Hall bound for all k >= 5

Here a crossed rank means the two endpoint chords cross and their
same-rank sample contributes the fixed net credit of one per mark.
At most one rank is not crossed. Delete the samples in any perfect
matching of labels. Each mark now requires 2k-2 net omission units.
This demand comes from the new uniform sample size 2k(k-1).

For a subset F of marks, define its capacity as the number of
eligible residual slots plus its fixed crossing credits. Let r be
the number of ranks represented in F, m=|F|, let s count represented
midpoint chords with representatives on both sides, and set
d=k-r and t=2r-m. For r>=2 the existing noncrossing Hall analysis
bounds the old surplus over m(2k-1) from below by
2(k-1)(d+s)-floor((r+s)/2)+t(2k-1); the last term is the slack in
the earlier bound from replacing m with 2r. Forbidding k samples
loses at most 3k units of capacity and reduces demand by m.
Discarding s gives the new lower bound
2(k-2)d-k-floor((k-d)/2)+t(2k-2).
Indeed increasing s by one increases the preceding lower bound
by at least 2(k-1)-1. It follows that for k>=6 every proper F
with r>=2 passes: for d>=1, use d=1 and t=0 to get
k-4-floor((k-1)/2)>=0; for d=0 use t>=1 to get
k-2-floor(k/2)>=0. For r=1, the retained distinct-rank samples
alone contribute at least 2k(k-1)-k units (each such sample
partitions the boundary into three even slots), which is at least
4k-4 for k>=3. The empty subset imposes no constraint.

For full F, each surviving sample contributes at least two
units. Distinct ranks include a crossed rank because there is
at most one parallel rank. The two marks of a crossed rank
are in its own away region and the middle region, respectively:
cutting one crossing label separates the two marks, and the
other cut lies away from that rank and cannot separate its
two marks. A crossed same-rank sample has two fixed credits.
A parallel same-rank sample has one middle slot containing both
its marks and at least one outside slot with a mark of another
rank. Thus the capacity for full F is at least 4k(k-1), the
required amount.

For k=5 the only additional case not covered by these inequalities
has d=1, t=0: F contains both marks on four ranks. Charge a
baseline of two units to each retained sample. At least three
ranks in F are crossed. Every distinct-rank sample between two
such ranks hits all three slots, since both away slots and
the middle contain F. There are at least 4*binom(3,2)-5=7 of
these after deletion. The only possible deficits are the
same-rank sample on the unrepresented rank (at most two units)
and the four samples pairing that rank to a parallel rank
in F (at most one each). All other samples have two units:
a crossed represented rank supplies two distinct slots or the
two crossing credits, and the sole represented parallel
same-rank sample also sees a different represented rank outside.
The net surplus is nonnegative.

Hence all forbidden matching samples can be removed at every
k>=5 while permitting one flipped rank. Together with the
finite k=3,4 replays, this removes the winding limit in the
zero-fragment transition theorem.

## Removing the one-flip cap

The preceding coarse rank bound does not depend on the number of
crossed ranks. For k>=5 and F equal to all marks it is sufficient
if s>=1: the residual lower bound with r=k, m=2k is at least
k-2-floor((k+1)/2), which is nonnegative. If s=0, or in the
exceptional k=5 case r=4, m=8, s=0, consider only the represented
midpoint chords. Their dual after contracting unrepresented edges
is a star. They have both marks in F. For a label a of a represented
rank, let d_a be 1 if the leaf side of its endpoint chord contains
at least one of its own two marks, and 0 otherwise. Crossed ranks
give two ones, parallel ranks one each. Labels of any unrepresented
rank have d_a=0.

If both sampled ranks are represented and distinct, the middle
contains other represented marks, and each leaf slot hits F exactly
when its d is 1. If precisely one rank is represented, capacity
is at least 1+d_a: either the other chord lies on the center side,
leaving the leaf slot unaffected, or it lies on the leaf side, in
which case a leaf-side mark is separated from the central marks
and belongs to either the remaining leaf slot or the middle.
The other represented chords occupy the center side in both
cases. For a represented same-rank parallel sample the two hits
are its middle and a slot for the other represented ranks. A
represented same-rank crossed sample contributes two fixed units
instead of three. An unrepresented same-rank sample can
contribute zero and loses at most one from the 1+d_a+d_b
baseline. There is at most one unrepresented rank in the
cases under consideration.

Now every label occurs in exactly 2k-2 allowed pairs. If c is the
number of crossed represented ranks, the sum of the d_a is r+c.
Subtract the required 2r(2k-2) from the baseline sum and pay
for at most c represented and k-r unrepresented exceptions.
The surplus is at least
(k-r)(2k-3) + c(2k-3), hence nonnegative. Combined with the
non-star bounds above, this proves all endpoint flips admissible
for k>=5. For k=3,4 the exact flow checks cover all 600 and
23,520 cases, respectively, with no restriction on flips.
Consequently the established O(k^2 log k) arm length bound
for full local flip subgroups is again sufficient.

## Exact winding-three arm length

For winding three the full endpoint permutations (not only the
unlabelled forbidden matching) are universal with five internal
factors. The exact S6 checker normalizes the first flip matching,
then at each layer extends every non-full reachable set by every
following matching adjacent by a single alternating six-cycle.
A state consists of the last matching and the reachable subset of
the 720 permutations. Up to merging identical states, the counts
of non-full states through five layers are 1, 8, 45, 88, 0.
Once full, a state stays full because identity is an option at
every layer. Thus arbitrary compatible wires are covered by five
layers. The non-full four-layer states obstruct only this fixed
local-mark-bijection transport scheme.
