# Cycle deletion at a complete quotient

This gives edgewise four-thirds rounding in a structured real-weight subclass
of the three-matching carrier, and a test of the mechanism on one example
outside the most symmetric construction. It does not solve the general
metric TSP conjecture. There is no priority claim.

Let M, A, B be edge-disjoint perfect matchings, and let the cycles of M+B
be the blocks. The vector of interest is x=M+aA+(1-a)B. This includes
Carr--Vempala support patterns when A+B is one cycle. The reduction to
fundamental points is classical: R. Carr and S. Vempala, *On the
approximability of the traveling salesman problem*, Math. Program. 100
(2004), 569--587. For half-integer cycle-related results see
Jin--Klein--Williamson, https://arxiv.org/abs/2211.04639. Our analysis
below is for a different block decomposition and includes non-half-integer
points. It makes no novelty assertion about the half-integer overlap.

## Feasibility and repair

The counts of all three matchings across a cut have parity equal to that of
the cut-side cardinality. If the M count is at least two, the cut pays at
least two; if it is one, the A and B counts are both at least one. If M
does not cross and both others do, both counts are at least two. Thus the
only other checks are the A-edge cuts of the quotient by M+B cycles, and
the symmetric B-edge cuts by M+A cycles. In particular feasibility in
a is the interval [2/lambda_A,1-2/lambda_B] intersected with [0,1], with a
trivial quotient taken to have infinite minimum cut.

Choose a Hamilton cycle of the A quotient (a pair of distinct parallel edges
when there are two blocks). At a block its two incident edges specify two
distinct ports. Choose either path P between them along the original block
cycle. Delete one edge of P, double each of its other edges, and keep every
edge of the complementary path. The complementary path and the chosen
quotient cycle connect all blocks. Each fragment of P attaches at one of
the two ports, including when one fragment has no edges. Toggling every
edge of P makes the degrees odd precisely at the two ports, which are
then made even by the quotient edges. Every vertex is visited. Hence the
result is a connected spanning Euler multigraph.

With a fixed law of paths at a block and fractional edge budgets b_e,
a choice of deleted edge achieving them exists if and only if for all
sets F of block edges
```
sum_{e in F} max(0, (1+Pr[e in P]-b_e)/2) <= Pr[P intersects F].
```
Indeed the left-hand summands are required deletion probabilities; the
right-hand side is the available mass. The equivalence is the bipartite
flow cut condition, with remaining free mass assigned to any edge on its path.

## Complete multigraph quotient

Suppose all blocks have even length d>=4. With two blocks suppose all A
edges join the two blocks. With q>=3 blocks suppose the A quotient is
m K_q, d=m(q-1), and around each block the neighbor labels form a fixed
order of all q-1 labels repeated m times. The orders on different blocks
need not agree. Then (4/3)x dominates a tour law at a=2/d. If M+A is
Hamilton, the same holds for every a in [2/d,1], by convexly mixing the
endpoint law with M+A. If M+A is not Hamilton, the endpoint assertion is
still valid whenever the other quotient makes it feasible; the tour law
constructed here in any case has the stated marginal bounds. These are
edgewise bounds on graphical tours, hence imply the cost bound for every
nonnegative support metric completion.

For two blocks, draw a uniform pair of distinct A edges. For q>=3,
draw a uniform quotient Hamilton cycle, and independently select each
parallel copy uniformly. Every A edge then has probability 2/d. At any
block, the unordered port pair is uniform over all pairs for two blocks,
or over pairs of unlike neighbor labels for q>=3. Choose a shortest
cycle path between them, breaking ties uniformly. Delete a uniform B
edge on it if one exists; otherwise delete its sole M edge.

Put h=d-1 for two blocks, h=d-m otherwise. The pair law and path rule
are invariant under rotations, and the deletion rule under rotations
by two steps. The mean length mu is d^2/(4(d-1)) for two blocks. For a
complete quotient it is (d^2/4-(q-1)*floor(m^2/4))/(d-m):
from the sum d^2/4 of distance to all other ports, subtract the distances
to ports of the same label. The probability of a path with no B edge
is 1/h, since exactly the d/2 adjacent M pairs qualify. Thus every M
edge has expected load 1+(mu-4/h)/d and every B edge
1+(mu-4+4/h)/d.

For two blocks the B inequality is (d-4)(d+16)>=0, and the M
inequality is d^2-4d+48>=0, after clearing positive denominators.
For q>=3, mu<=d/4+1/2 and h>=d/2. If d>=6 then
mu+4/h <= d/4+1/2+8/d <= (d+4)/3 and mu <= d/3.
The case d=4,m=1 has the full uniform pair law. The remaining case
d=4,m=2,q=3 is handled by correlation instead: on every triangle edge
choose one of its two copies, with a bit. At each block, B-adjacency of
the chosen ports is one XOR equation on two consecutive bits, since
neighbor labels alternate. If consistent, use the two complementary
solutions. Otherwise choose a single violated equation uniformly and
enforce the other two, taking complementary solutions equally. Select
the shortest one-edge path and delete it. The A marginals are 1/2.
Every B-adjacency condition holds with probability at least 2/3, and
given it holds each B edge of its block is equally likely to be deleted,
so B marginal is at most 2/3. No M edge is doubled. This XOR argument
also applies when the entire quotient is a doubled simple cycle of at
least three blocks with alternating neighbor labels at each block.

The complete-quotient family is not just a two-block family. For example,
for odd q>=5 and m=1, take any Euler circuit of K_q. At each quotient
vertex order the incident ports so that successive port-pairs from the
Euler transitions form its M edges, and complete the alternating block
with B. Then expanding the quotient circuit through its M transitions
makes M+A Hamilton.

## A heavy-cycle obstruction and its repair

The supplied 32-city example has four 8-cycle blocks, M+A and A+B
Hamilton, and A-quotient minimum cut 8. At a=1/4, if every B edge is
retained in every tour, its budget forces multiplicity exactly one.
Parity at the M mates then forces all A multiplicities to have the
same parity via the Hamilton M+A. Odd needs all 16 copies; even needs
at least six copies to join four blocks. But the sum of the A budgets
is 16/3. Thus this restriction is infeasible. In fact when all B are
unchanged A needs at least six, otherwise at least three. Hence
probability of a nontrivial B change is at least 2/9. Expected omitted
B edges are at least 1/9 since each B edge has budget one, so increases
are offset by omissions. This is a restriction obstruction, not a
counterexample to the conjecture.

The accompanying 17-state integer certificate verifies that dropping B
edges genuinely evades the obstruction. Each state is connected,
Eulerian and within the edge support, and exact expected loads are
within all bounds. The checker also independently tests the quotient
structure and replays the local pair calculations and XOR marginals.
The infinite assertion is the preceding analytic proof, not a finite
extrapolation.
