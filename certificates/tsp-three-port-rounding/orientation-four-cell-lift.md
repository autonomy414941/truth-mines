# Universal four-cell pair refinement with two orientation budgets

Let uv be a prescribed unit in a three-port block with a robust law.
Partition its exterior incidences into two attachment groups at each
endpoint. Expand u and v into prescribed pairs A0,A1 and B0,B1.
Give the four new residual edges Ai--Bj weights p_ij>=0 of total
mass one. At A0 and B0, respectively, the exterior groups must
have weights 1-alpha and 1-beta, where
alpha=p_00+p_01 and beta=p_00+p_10. Complementary exterior
groups have weights alpha and beta. This guarantees degree one.
The pair-union cut calculation in the diagonal note proves local
feasibility, including zero internal cells.

**Theorem.** If p_00+p_11>=1/4 and p_01+p_10>=1/4, every
robust law of the contracted block admits a robust lift preserving
all exterior state multiplicities and using the contracted
unit multiplicity as the sum of the internal residual counts.
The two common orientation bounds are sharp uniformly, already
for symmetric bundles. They are sufficient, not asserted
necessary for each individual matrix.

## Exact joint certificate

Take the eight boundary types (s,hA,hB), where s is the
contracted unit multiplicity (one or two) and hA,hB are the
parities of exterior multiplicities at A0,B0. Let x denote
their masses. Both x and p are nonnegative with sum one.
Besides P(s=2)<=1/3, impose on each side the two bounds

    P(s=1,h=1) + P(s=2,h=1) <= (4/3)(1-gamma)
    P(s=1,h=0) + P(s=2,h=1) <= (4/3) gamma

where gamma is alpha or beta. These follow because when s
is odd, the two attachment parities differ, and when s is
even, they agree. Each odd count costs at least one traversal
against the corresponding exterior group budget.
Together with the two orientation bounds this gives nineteen
inequalities and two normalization equalities in twelve variables.

The exact checker enumerates all choices of ten active inequalities,
solves nonsingular systems with rational arithmetic and tests every
inequality. There are 216 distinct joint vertices. For each vertex
the fixture supplies weights on internal four-edge multiplicity
vectors of sum s, disaggregated by boundary type. To obtain a
lifting state, include each prescribed unit at multiplicity one
if its parity is odd, two if it is even; the parity is uniquely
determined by the attached exterior count and internal multiplicity
at its first endpoint. That also cures the parity at the second
endpoint because total internal multiplicity equals s. Both fixed
units and at least one internal edge are present, so the lifted
four-slot support is connected. Contracting it recovers the exterior
state after retaining its full joint distribution.

The checker independently verifies every type mass, both unit
even-probability budgets of 1/3, and every internal edge cap
4p_ij/3. It rejects a missing vertex. The exact joint vertex
certificates imply the result by convex combination over x and p
simultaneously; disintegrate by boundary type and apply to the
original exterior state. The use of a joint polytope is essential:
it does not assume that a boundary distribution is feasible for a
bundle with different row or column sums.

## Sharpness and descendants

The earlier fixed-law obstruction with s=1 and opposite selected
parities in every state requires off-diagonal multiplicity odd
with probability at least 1/3, so combined off-diagonal mass must
be at least 1/4. This argument applies to the symmetric family
with diagonal weights 1/2-b and off-diagonal weights b:
its exact universal interval is [1/8,3/8], by the theorem and
swapping one pair's endpoint labels. It also shows that the
uniform per-cell bound p_ij>=1/8 implied by the theorem cannot
be lowered. No statement excludes some individual matrices
outside the orientation condition from being universal.

For descendants, the pair at side gamma inherits a split into
exterior and internal groups with complementary masses gamma
and 1-gamma at each endpoint. If gamma lies in [1/8,7/8], choose
the child's diagonal weights gamma-1/8 and 1-gamma-1/8,
and its two off-diagonal weights 1/8. Both row-zero and
column-zero sums are gamma, so the child's exterior groups can
use the old exterior group at one endpoint and the old
internal group at the other, both of mass 1-gamma. Its orientation
condition holds, and both of its children's same-side margins
remain gamma. Thus these descendants can be refined to arbitrary
depth, without choosing among restricted exterior laws.
An initial matrix with all cells at least 1/8 has both side
margins in [1/4,3/4] and therefore supports unrestricted
branching by this construction.

## The exact guarantee from the eight-type constraints

The balanced-orientation condition is not the whole universal
sufficient region. Relabel the endpoint of one prescribed pair
if necessary so that the smaller orientation is the off-diagonal
one, of mass O=p_01+p_10. When O<=1/4, it suffices instead that
min(p_00,p_11)<=1/4. It is enough to test p_00<=1/4 because
simultaneously exchanging the names 0 and 1 at both pairs
exchanges p_00 and p_11 and preserves the abstract group constraints.
In the joint polytope, replace the two orientation lower bounds
by O<=1/4 and p_00<=1/4. All other conditions are unchanged.
There are exactly 85 joint vertices, and the sparse-region
certificate checks a robust lift for every one, using the same
conditional construction as in the main theorem.

These two sufficient regions exhaust the universal guarantee
that follows from just the eight-type mass inequalities. To
see the precise qualification, suppose O<1/4 but p_00,p_11>1/4.
Set s=1 in every type. Put alpha=p_00+p_01 and beta=p_00+p_10;
both lie strictly between 1/4 and 3/4. The type constraints on
x=P(hA=0), y=P(hB=0) are exactly
(4 alpha-1)/3<=x<=4 alpha/3 and
(4 beta-1)/3<=y<=4 beta/3. For any such x,y the largest possible
disagreement probability equals min(x+y, 2-x-y), by the
two-event Fréchet bounds. Write R=(2+4O)/3<1. The maximum of
x+y exceeds R because alpha+beta=2p_00+O>1/2+O. Its minimum
is less than 2-R because p_11>1/4 implies alpha+beta<3/2-O.
We can therefore choose an abstract boundary distribution with
d>R. In every disagreed state the parity of the total off-diagonal
multiplicity must be odd to avoid making at least one of the two
prescribed units even. But its probability is bounded by the
aggregate off-diagonal edge budget 4O/3, and the sum of the even
probability budgets is at most 2/3. Thus d>R is impossible for
any preserving lift. The argument concerns type vectors satisfying
the abstract group constraints; it does not assert that every such
vector is realized by a robust law of an actual contracted block.
The symmetric counterexamples above do have actual realizations.

The obstruction also occurs for an all-positive, nonsymmetric
matrix on an actual contracted block. The companion asymmetric
checker gives an eleven-slot robust law whose selected complementary
margins are alpha=7/10, beta=3/5 and whose disagreement mass
is 14/15. For example p=(23/40,1/8,1/40,11/40) in row order
has these margins and O=3/20. The necessary bound is then
2/3+4O/3=13/15, below 14/15. The same exterior law obstructs
every matrix of these margins with off-diagonal mass between
1/10 and 1/5 (open interval, all four cells positive).
The checker verifies the original law and feasibility of the
expanded point, not merely the abstract type bounds.
