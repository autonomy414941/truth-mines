# Exact fixed-law lifting test for a diagonal half bundle

Consider contraction of a tight set of two prescribed pairs into a
single unit edge. The internal residual bundle before contraction consists
of the two diagonal edges A0--B0 and A1--B1, each of weight 1/2.
Assume each exterior edge incident to a contracted vertex has a unique
original endpoint (an attachment); all exterior weights and state
multiplicities are preserved. Fix a robust law of the contraction,
write s in {1,2} for its contracted unit multiplicity, and let hA,hB
be the parities of the attached exterior multiplicities at A0,B0.

The following test is exact for lifts that send precisely s copies
through the internal bundle. Let r(s,hA,hB) lie in [0,1] and denote
the conditional probability that the first diagonal edge has odd
multiplicity. Put R1=E[1(s=1)r], R2=E[1(s=2)r]. Then such a lift
exists if and only if there is a choice of r satisfying

- E[1(hA=1)r+1(hA=0)(1-r)] <= 1/3;
- E[1(hB=1)r+1(hB=0)(1-r)] <= 1/3;
- R1+R2 <= 2/3 and R1-R2 >= P(s=1)-2/3.

The first two expressions give exactly the even probabilities of
the original prescribed units. When s=1 the first diagonal's load
is r, and when s=2 its feasible conditional load ranges from r
to 2-r: conditional on even parity it can receive either 0 or 2.
Therefore its total load ranges over
[R1+R2, R1+2 P(s=2)-R2]. The other diagonal load is E[s] minus
the first. Their common 2/3 caps require this interval to meet
[E[s]-2/3, 2/3]. That interval is nonempty by the contracted
unit budget; the intersection inequalities give exactly the last line.

Choose the first diagonal multiplicity with that expectation and
use s minus it on the second diagonal. Retain each original fixed
unit once at odd parity, twice at even parity. On both sides one fixed
unit has the parity forced by its first endpoint; the other endpoint
then has even total degree because the contracted state had even
degree there and total internal multiplicity is s. Both fixed units
and at least one diagonal occur, so contracting this connected
four-slot graph exactly preserves the original connected state.
Exterior edge loads and the three even-port mode masses are unchanged.

## Elimination of the linear conditions

In fact the single condition d=P(hA!=hB)<=2/3 is necessary
and sufficient. Necessity holds even without fixing the bundle's total
multiplicity: at every disagreement at least one fixed unit is even.

For sufficiency start with r=1 on 00, r=0 on 11, and r=1/2 at
disagreements. Both even probabilities are d/2. Let g_s and l_s
denote the 00 and 11 masses at multiplicity s, and let g=g_1+g_2.
At this choice the minimum first-diagonal load is g+d/2; the minimum
second-diagonal load is l_1+g_2+d/2. Each is at most 1-d/2.
If the first exceeds 2/3, reduce r on 00 states by exactly the
excess in total probability mass; there is enough 00 mass to do so.
If the second exceeds 2/3, increase r on (s=1,11) states or reduce
r on (s=2,00) states by exactly the excess. There is enough of these
states as well. These adjustments use at most 1/3-d/2 of each
unit's remaining even probability budget. The two minimum diagonal
loads always sum to at most E[s]<=4/3 (the inequality is
P(s=1)+2 R2 <= E[s]), so they cannot both exceed 2/3, and when
the adjusted one reaches 2/3 the other still meets its bound.
The interval criterion then completes the lift.

## Iterating a successful split

In the expanded A pair, split A again. Partition the exterior
edges at A0 using the entire former exterior half-mass group versus
the former first diagonal, and partition those at A1 using the
former second diagonal versus the entire former exterior group.
Use the former exterior group at A0 and the former second diagonal
at A1 as the selected new first-endpoint groups. Both have mass
1/2 by construction. If s is the earlier compressed unit
multiplicity, t the earlier first-diagonal multiplicity, and s'
the new prescribed multiplicity of A, the selected external
parities are hA and s-t. The unit parity of A is hA+t modulo two,
so the new discrepancy equals s+s' modulo two. Its probability
is at most P(s even)+P(s' even)<=2/3. The sharp criterion applies
again. The same reasoning applies to B after exchanging its
names A with B. Different children can be split in either order:
when one is split, the other retains the same boundary
multiplicities on its inherited edge groups, so the argument
continues to apply to it as well.

The local feasibility of these expansions does not require the
parity condition. For the pair-union cut test, a cut containing
both new pairs or neither inherits the contracted capacity.
For a cut containing only A and an external union R, let uR,vR
be the contracted external residual masses from the two vertices
to R, and C the remaining cut capacity inside the exterior.
The expanded capacity is 2-uR+vR+C. If R is empty this is 2;
otherwise uR+vR+C>=2 by the contracted union cut, and uR<=1,
so the expanded capacity is again at least 2. Swap A,B for the
other case. Degree conditions are inherited since all four
half-mass groups receive their half-weight diagonal.

An eleven-slot quarter-integral seed has residual edges in order
01,02,03,05,17,26,37,3-10,46,48,49,59,8-10 and weights
(1,1,1,1,3,3,1,2,1,2,1,3,2)/4. Its prescribed units are
34,56,78,9-10. Three equally weighted robust rows, in that
residual-edge order followed by the units, are
10001102000112111 (even port 1), 00101200100111111 (even port 2),
01011010001101222 (even port 0). For splitting 34 take at 3 the
two quarter edges to 0 and 7, and at 4 the two quarter edges to
6 and 9, as the selected half-mass groups. The two exterior
parities agree in all three rows. The resulting thirteen-slot
point stays unit-free and non-half-integral. No prescribed
pair has two endpoints each incident only to two positive
residual half-edges, so this particular first expansion has no
inverse of the earlier one-slot half-edge insertion.

## An asymmetric recursive invariant

Fix a real number a in (0,1/2]. Replace the two diagonal residual
weights by a and 1-a. On each contracted endpoint, the selected
group of exterior incidences has mass 1-a, and the other group
has mass a. Assume the compressed unit has multiplicity 2 with
probability exactly 1/3, and, in every state, both selected groups
have the same parity as that unit multiplicity s.

When s=1 put its single copy on the second diagonal. When s=2,
put both copies on the first diagonal with probability 2a and
on the second diagonal otherwise. Thus the first diagonal's
multiplicity t is always even; its expected value is
(1/3)(2)(2a)=4a/3, and the second has expectation 4(1-a)/3.
The two original prescribed units can both be given multiplicity
s, since the selected exterior parities agree with s and t is
even. Connectivity and exterior loads are inherited. At either
new pair choose its first endpoint's former exterior group and
its second endpoint's former second diagonal as the next selected
groups. Both masses are 1-a, and their parities are h=s and
s-t=s mod 2. Thus the invariant and all budgets hold for
arbitrary descendants of either pair. The pair-union feasibility
proof above still applies, without the equal-weight assumption.

For a concrete root at a=1/5, the companion checker gives an
eleven-slot feasible point with denominator 10 and a robust law
having this invariant at the unit 34. The selected groups consist
of edge 38 and edge 4--10, each of weight 4/5. Each expansion
introduces new positive residual edges of weights 1/5 and 4/5,
so the mixed weights are not confined to the root. The first
expansion has no inverse of the earlier one-slot half-edge
insertion. `verify_weighted_diagonal_iteration.py` replays odd sizes 11 through 19;
the invariant, not this test cutoff, proves arbitrary depth.

## Sharp lifting for arbitrary positive diagonal weights

The sharp half-bundle condition also holds for weights a,1-a with
0<a<=1/2. Keep the selected exterior mass 1-a at the first new
endpoint of each old endpoint. The first and second diagonal
capacities are C=4a/3 and D=4(1-a)/3. The earlier linear test has
the same first two bounds; replace the last line by
R1+R2<=C and R1-R2>=P(s=1)-D.

Here are details eliminating this linear test. For each type
(s,hA,hB), place r times its mass in one interval variable.
The vector of four resources (the two unit even probabilities
and the two minimum diagonal loads) at r=0 is
b=(P(hA=0),P(hB=0),0,P(s=1)).
Increasing a variable adds the vector
v=(2hA-1,2hB-1,1,-1) when s=1, with last entry +1 when s=2.
The target resource vector is c=(1/3,1/3,C,D).
By separation of the compact image of this box from the
componentwise upper-bound region, feasibility is equivalent to
lambda*b + sum(type mass * min(0,lambda*v)) <= lambda*c
for every nonnegative lambda. The left-minus-right is linear
on each cell of the sign arrangement of lambda*v. Its rays in
the positive orthant have either one, two, or four equal
nonzero coordinates. Indeed, on a support of size two a
nontrivial sign equality makes the two entries equal.
On three positive entries at most one sign partition can give
an equality: it equates the largest entry to the other two.
On four positive entries, a one-versus-three equality cannot
coexist with any distinct partition equality. Thus a ray
with four positive entries requires all three two-versus-two
partitions, and these make all entries equal.

The four coordinate tests are automatic. The pair of unit
coordinates gives P(hA!=hB)<=2/3. Combining either unit
coordinate with the first diagonal coordinate gives
P(h=0)<=1/3+C. Combining it with the second instead gives
P(h = s mod 2)<=1/3+D, automatic as a<=1/2.
The pair of diagonal coordinates only tests P(s=1)<=C+D.
The all-four ray tests
P(s=1)+P(hA!=hB)+2 P(s=2,hA=hB=0)<=2,
automatic from E[s]<=4/3 and the disagreement bound.
Finally P(h=0)<=1/3+C is automatic for an actual robust law:
s even has mass at most 1/3; when s is odd and h=0,
the complementary exterior group of weight a must have
at least one traversal, and its expected load is at most C.
This proves that the disagreement threshold alone suffices,
without the stronger statewise invariant used in the seed.

The recursive argument for equal weights also generalizes:
choose the old exterior first-endpoint group and the old
second diagonal as the two new selected groups. Both have
weight 1-a, and their disagreement is s+s' modulo two.
Each of s and s' is even with probability at most 1/3,
so induction applies with the same a to either child.
For a>1/2 simply exchange the two endpoint labels on each side.

For equal weights, arbitrary half-mass partitions on the two old
endpoints admit at least one of the two possible diagonal matchings.
Swapping the second endpoint's two attachment groups changes
disagreement exactly in the odd compressed states. If d_even
and d_odd are the disagreement masses by compressed parity, the
better orientation has disagreement at most
d_even + P(s odd)/2 <= P(s even) + P(s odd)/2 <= 2/3.
This orientation choice is optional when a particular split
already meets the threshold; a fixed orientation can fail.
