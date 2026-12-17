# Alternating thin and thick bundles: a visit obstruction and aligned ladders

Take the three-matching support M, A, B with x=M+aA+(1-a)B. Its blocks
are the cycles of M+B. Suppose the quotient of A on these blocks is a
cycle whose bundles alternate multiplicities r<s; there are an even
number of blocks, at least four. Write d=r+s=2m for the length of
each block. The endpoint of interest is a=1/r. By the three-matching
cut calculation in [cycle deletion](fundamental-cycle-deletion.md),
the A quotient minimum cut 2r gives this lower endpoint; feasibility
also depends on the other quotient. This note proves an obstruction
to uniformly bounded visits for r=2,3 and gives an explicit, different
family with a four-thirds law at the endpoint. It does not resolve
arbitrary port order.

## Visit lower bound

In any supported connected spanning Euler multigraph, write N for
half the number of A edge copies incident at a given block. Let k
be the number of its B edges omitted completely. Deleting k distinct
edges from its original simple cycle gives at least k components (for
k=0 the bound is vacuous); omitting some M edges can only increase
the count. Each component has positive even boundary multiplicity
because the state is connected and all vertex degrees are even.
Consequently N>=k. The B budget at a=1/r gives expected omissions
at least m*(4/r-1)/3. Thus for r=2 or 3 the expected visits grow
unboundedly with s. This already applies to feasible points: for
an even-degree connected A quotient, take Euler transitions for M
and close each block with B, choosing B so M+B is one cycle per
block. M+A is then Hamilton; hence the upper endpoint is 1 and the
lower endpoint 1/r is feasible. This obstruction is not a
counterexample to four-thirds, and is not limited to a particular
parity repair.

The necessary expected thick-bundle incidences are at least
(r+s-4)/3 for r=2 and (r+s-12)/9 for r=3, after subtracting at most
4/3 incidences from the thin bundle. Hence the variation in visit
counts must actually be realized across thick bundles.

## Aligned ladder

Here r,s are odd, with r in {3,5,7,9,11,13} and s>r arbitrary.
There are b>=2 superblocks in a cycle, each consisting of a left and
right d-cycle. Number both sides 0 through d-1. On the left,
even-starting rim edges are M and odd-starting edges B; reverse
this on the right. Thick edges join left i to right i for i>=r.
Thin edge j joins right j in one superblock to left (j+1 mod r)
in the next, for 0<=j<r. This defines the same A quotient as above,
with one thick bundle within each superblock and thin between
successive pairs.

For the feasibility check, M+A has one long cycle and, for every
interface, (r-3)/2 four-cycles: the main snake enters the paired
ladder at L_(r-1), crosses thick ports in order, and exits at R_0.
From there it follows R_0 to next L_1, then M to L_0, then back to
R_(r-1), then M to R_(r-2), then to next L_(r-1). The remaining
thin ports are paired to make the four-cycles. At a fixed interface,
the B links between these four-cycles form a chain of two parallel
links per consecutive pair, and attach both ends to the main cycle
by two parallel links. Thus the B quotient is a bouquet of doubled
cycles with minimum cut four, unless r=3, when the quotient is just
one vertex. The feasible interval is [1/r,1/2] for r>=5 and [1/3,1]
for r=3. We claim four-thirds at the lower endpoint only, together
with upward interpolation for r=3 via M+A.

### States

The integer certificate describes the base case s=r+2. Each row
is a connected internal superblock with exactly two odd vertices,
one in each thin bundle. It uses one thin edge j on the right and
so has odd terminals L_(j+1 mod r) and R_j. Repeating the same
row in every superblock and taking the corresponding thin edge
in every bundle makes a connected spanning Euler multigraph.
Thus the number of superblocks is unrestricted.

An ordinary row uses one thick edge. Rows marked snake instead use
all thick edges and thin edge r-1. Its internal path starts at L_0,
traverses the left rim through L_r, then crosses every thick port
in increasing order, alternately taking the rim edge to the next
port on the right and left. At R_(d-1) it takes the wrap edge to
R_0, and ends by following the right rim to R_(r-1). The verifier
checks the row is precisely this path. Its normalizing probability
may be zero for some r; it is positive for r=3,5,7,9. For r=3 this
supplies the unbounded average thick visit count required above.

### Odd-thick extension

For each r the certificate marks gap k between ports k and k+1,
with r<=k<d-1. Insert any even number of additional thick columns
there, with aligned thick edges. The index parity of all old ports
is unchanged. In each ordinary state subdivide the two rim edges
at the gap into paths, copying each old multiplicity onto the whole
path; both multiplicities are positive. Insert no new thick edge
in the ordinary row. The resulting state has the same thin
terminals, remains connected and even after repeating, and adds
positive even degrees at new rim vertices.

In the snake states continue the snake through the new columns.
The old positive rim edge at the gap in the snake is an M edge
on exactly one side. The extension uses M edges (never B) in the
longer interval, and uses each added thick edge once. The
certificate checks on each side that the ordinary expected
gap load is <=4(1-1/r)/3, and plus the snake probability is <=4/3.
The probability of a snake is <=4/(3r). These three checks imply
all new B, M and A budgets, respectively. All edges away from the
gap keep precisely their old loads. Hence one finite certificate
per r suffices for **all** larger odd s, rather than just for the
thick sizes explicitly replayed by the checker.

The weights are positive integers summing to 100,000,000. The
checker needs no optimization library, validates base rows by
integer support, connectivity and degree, and tests the analytic
extension hypotheses. Replays at other superblock counts are
cross-checks, not the basis of the infinite assertion. Related
half-integral results, e.g. [Jin--Klein--Williamson](https://arxiv.org/abs/2211.04639),
do not give this specific non-half-integral endpoint; unrestricted
Carr--Vempala points and arbitrary thin/thick port orders remain
open. No priority claim is made.
