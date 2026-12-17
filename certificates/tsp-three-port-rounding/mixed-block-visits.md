# Mixed block visits for three-matching subtour points

This is an extension of [cycle deletion](fundamental-cycle-deletion.md).
The new device is to mix states with odd boundary ports and states with
doubled connectors; the latter visit blocks more than once but leave their
cycles intact. The resulting edgewise guarantees include some
non-Hamiltonian quotients and some quotients without symmetry. They do not
cover arbitrary Carr--Vempala points or solve the 4/3 conjecture.

## Local bound for weighted port-pair laws

Let M, A, B be edge-disjoint perfect matchings, x=M+aA+(1-a)B, and let
the blocks be the cycles of M+B. In this note every block has 2m vertices,
m>=4, all its incident A edges go to other blocks, and each A edge is
attached to a distinct port at each end. The A quotient has one vertex
per block, retaining parallel edges separately.

A state on the quotient consists of vertex-disjoint single-copy cycles
and double copies of a forest connecting their vertices/components and
all other quotient vertices. The quotient is connected. At any block
on a single cycle, use the cycle-deletion repair with its two ports.
At other blocks retain the entire M+B cycle. A doubled connector
attaches to a port and does not affect parity. Thus all expanded states
are connected and have positive even degrees; the repairs connect
both ports and every internal vertex to the block. All doubled pieces
touch the lifted block, so that the quotient connectivity lifts.

Let the **unconditional** probability of each unordered pair of distinct
ports being used for the single-cycle repair at a block be at most
`beta/m^2`. There is no lower bound on the probability of visiting the
block by that mode; the other mode has zero edge increments. Then
one can repair with expected increments at every edge bounded by
`beta/2` for M and `beta*(1/2-2/m)` for B.

For even m, choose the shortest path between the ports, with a fair
choice in a tie. For a fixed circle edge, among all unordered pairs
the total shortest-path incidence (ties counted with weight one half)
is `m^2/2`: for lengths 1 through m-1 the count is the length, and
the final antipodal contribution is m/2. Delete a uniform B edge on
the chosen path, or its only M edge when there is no B edge. There
are at most m/2 B edges on a shortest path. Conditional on containing
a given B edge, its expected increment is at most `1-4/m`. For M
the increment is at most one. Multiply by the incidence bound
`beta/2`.

For odd m>=5, choose the antipodal path with fewer B edges. By rotations
by two edges, the full-pair incidence becomes `(m^2+1)/2` for M
and `(m^2-1)/2` for B: among the m antipodal pairs each favored path
has an excess of one M edge, and each edge type has m edges. There
are at most (m-1)/2 B and (m+1)/2 M on every chosen path. If both
types occur, delete a uniform M edge with probability 1/m and a uniform
B edge otherwise. If the path has only one type, delete a uniform edge
of that type. The increment multipliers are at most `1-4/m` for B
and `1-4/[m(m+1)]` for M. Both are nonnegative; the full-pair
incidence bounds give the stated result because
`(1+1/m^2)*(1-4/[m(m+1)]) <= 1`.

In particular beta<=2/3 gives the required M and B budgets at a=1/m.
The A budget is a separate condition on the quotient law.

## Hamilton law and doubled path mixture

If a quotient Hamilton law has A marginals <=1/m and port-pair masses
<=1/m^2, take this law with probability 2/3. Otherwise draw from the
same law, delete one quotient edge, and double the remaining spanning
path. Then the unconditional turn bound holds with beta=2/3, and each
A load is at most `(2/3)/m+(1/3)*2/m=4/(3m)`, as desired.
Any m-fold simple cycle of at least three blocks admits this law by
uniform independent copies. So does a t-fold complete graph on q>=3
blocks with t(q-1)=2m, by uniform Hamilton cycles and independent
copies: each pair of unlike neighbor labels has mass
`2/[2m(2m-t)] <= 1/m^2`, and equal-label pairs have zero mass.
**There is no cyclic order restriction on the ports.**
If M+A is Hamilton, interpolating this endpoint law with M+A covers
a in [1/m,1]. These statements only assert four-thirds rounding
of the specified points, not the existence of the assumed Hamilton law
on an arbitrary quotient.

## Symmetry without a quotient Hamilton cycle

Suppose the A quotient consists of t copies of a simple regular graph
G of degree k and order n whose automorphisms are transitive on edges
and on unordered turns (two incident distinct edges). Let kt=2m>=8.
Suppose G has a cycle of length ell>=2n/3. Attach all other vertices
via a doubled forest rooted on the cycle, using an automorphism of
this state uniformly. Use this mode with probability alpha=2n/(3ell);
otherwise use an automorphism of a fixed doubled spanning tree.
Copy choices are uniform, independent between different base edges;
doubled edges use two copies of one chosen physical edge.
The cycle mode has 2n-ell edges, and the whole-tree mode 2n-2, so
the average is `2n-2-alpha*(ell-2) <= 4n/3`. Edge transitivity gives
the desired A marginals. Turn transitivity gives conditional
port-pair masses at most `2/[kt(kt-t)] <= 1/m^2`, and vertex
transitivity gives unconditional repair frequency alpha*ell/n=2/3.
This is the local bound above. For instance, the Petersen graph has
a nine-cycle but is non-Hamiltonian; the example can be checked
without using symmetry software.

Alternatively, if k>=4 and G has a 2-factor with c<=n/6+1 cycles,
connect these by a doubled tree after contracting the cycles and
symmetrize the result. The count n+2(c-1) meets 4n/3 and the turn
mass `2/[kt(kt-t)] <= 2/(3m^2)` already suffices even though the
repair frequency is one. Even regular G of girth at least six has
such a 2-factor by the standard 2-factor decomposition. For k=3,
mix this mode with a doubled whole tree at weights 8/9 and 1/9.
The corresponding sufficient count is c<=(n+9)/8.

## Cubic quotients without symmetry

Let G be cubic and 3-edge-connected and let the A quotient be tG,
where t is even and at least four. By Edmonds' matching polytope,
there is a perfect matching law of edge marginal 1/3: degree equalities
are satisfied and every odd cut has at least three edges. See
[Edmonds, 1965](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p125_A1b.pdf).
The complementary 2-factor's turn at a vertex is uniform over its
three possible turns. Choose the physical copy of each factor edge
uniformly, independently. Thus the unconditional probability of
a particular pair in this mode is at most `1/(3t^2)`; equivalently
beta=3/4 for m=3t/2.

Contract the factor cycles and connect them with doubled copies of a
spanning tree. If the contracted graph has edge connectivity lambda,
tree edge marginals at most 2/lambda are possible by the spanning-tree
dominant partition inequalities: sum the cut lower bounds over the
parts and divide by two. A multiplier remains harmless when the
quotient has only one vertex, in which case no connecting edge is
used. If G is cyclically 8-edge-connected, every nontrivial cut in
this factor quotient has at least eight edges. The spanning tree
has conditional edge marginals <=1/4, and only matching edges can
connect the factor's cycles. The base-edge load is <=5/6 in this
mode. Take it with probability 8/9 and a doubled whole-tree law
with marginals <=4/3 otherwise (3-edge-connectivity). The base-edge
load is <=8/9, giving the physical A budget; the turn cap beta=2/3
gives the local budgets. No symmetry is required; the threshold is
a=1/m=2/(3t), the low endpoint of the permitted weight interval if
this point is feasible.

The essential hypothesis on the tree is its **unconditional** edge
marginal <=1/12 in the joint matching-and-tree law. For a fixed
matching law the exact condition for such a tree choice is
`|S|/12 >= E[kappa(Q_F-S)-1]` for all original edge sets S, where
Q_F is the graph of the contracted factor and kappa counts components.
This follows by adding the graphic base polytopes (the sum of base
polytopes is the base polytope of the sum of the rank functions);
the required lower rank of S in a tree equals kappa(Q_F-S)-1.
One may also bound the tree cap conditionally by
`(2/lambda)*(1-1/c)` if every factor has at most c cycles, since
partitions of its quotient have at most c parts. Thus cyclic
connectivity six with c<=4 or seven with c<=8 suffices in the same way.

The construction can also glue across a 3-edge cut under either of two
additional hypotheses. Contract the opposite side to a cubic root on
each side and couple the matching laws so they choose the same boundary
edge, each possibility having probability one third. The two factor cycles
through the roots splice through the other two cut edges. For the
matching-edge quotient this identifies the two root-cycle vertices.
It deletes the chosen matching edges incident at the two artificial roots
and adds one actual cut edge between their other endpoints.

A first sufficient hypothesis is that the constituent trees **avoid**
the chosen artificial-root edge. Then their unchanged internal edges
combine into a tree at the common root cycle. Avoidance need not hold
for arbitrary constituent laws; it cannot be dropped from this argument.

A more flexible closure uses *robust four-tree packing*: after deleting
any single edge, each factor quotient has four edge-disjoint spanning
trees. A one-vertex quotient has four empty trees. This property survives
the gluing operation above. If deleting the new cut edge, choose packs
avoiding the chosen root edge on each side, and glue corresponding trees
at the common root vertex. If deleting an old edge on the left, choose
the left pack avoiding that edge and the right pack avoiding its root
edge. The left root edge might belong to exactly one left tree. If it
does, remove it from that tree after gluing and insert the new cut edge:
on the right its endpoint has a path to the common root, and on the
left its endpoint lies in the component detached from the common root.
This reconnects precisely that tree without colliding with the others.
The right-deletion case is symmetric. Loops, if present, are never
needed by the trees. Thus conditional marginals <=1/4 are preserved by
uniformly choosing among a pack of four.

Cyclically eight-edge-connected atoms have this robust property:
every partition into p>=2 parts of a nontrivial factor quotient has at
least 4p crossing edges, so even after deleting any edge it satisfies
the four-tree partition inequalities. The Petersen graph also has this
property: every complement to a perfect matching is two pentagons,
and each matching edge joins them, giving five parallel edges in the
factor quotient. Thus iterated 3-sums of such constituent graphs
also satisfy the 1/12 unconditional tree bound. In particular, in a
tree of b Petersen constituents the order is 8b+2 and a coupled
factor has b+1 cycles. An arbitrary uniform-marginal matching law
crosses each constituent join in exactly one edge, so it has that
same cycle count. It requires b connecting edges and the maximum
edge marginal is at least b/(12b+3), approaching 1/12. Gluing cannot
preserve the Petersen's smaller 1/15 average bound. No converse to
the sufficient gluing rules is claimed.

Even without cyclic connectivity, the matching crosses every
3-edge cut in exactly one edge almost surely, since its crossing
count is odd with mean one. Therefore the factor-quotient connectivity
is at least four. Now for even t>=8 take the factor mode with weight
`alpha=(8t-32)/(9t-32)` and the doubled whole-tree mode otherwise.
The respective A base-edge and B physical-edge load bounds are
`4/3-alpha/3` and `1+3alpha/8-alpha/t`, with M <=4/3.
They suffice at `a=(7t-24)/(t(9t-32))`. If M+A is Hamilton, upward
interpolation again works. This does not reach a=2/(3t) for arbitrary
low cyclic connectivity.

For scope comparison, the unweighted cubic TSP results of
[Wigal--Yoo--Yu](https://doi.org/10.1016/j.jctb.2022.09.002) concern the
minimum length in the base graph. The proof here concerns simultaneous
edgewise bounds in expanded weighted graphs, including repair on the block
cycles; a base unweighted tour bound does not imply this turn law.

## Why the mixed visits matter

For a thick cyclic quotient, take m=48. In each 96-cycle the two groups
of ports occupy contiguous halves. Index cycle edges by their starting
vertex, M at even and B at odd indices. Give price one to
F={0,...,5} union {41,...,53} union {89,...,95}, zero elsewhere. There are
26 priced edges, 14 of them B. Under a rule that always visits each block
exactly once, the quotient is a single Hamilton cycle; since it has at
least three vertices the two ports are from distinct neighbor groups.
Inside a block, parity makes one port-to-port arc odd, the other even.
The even arc cannot omit two edges without stranding intervening
vertices, so the minimum local extra price is
`c_ij = min_{arcs P} (w(P)-2 max_P w)`.
For i,j indexed 0..47 in their respective half, the certificate checks
`c_ij >= 11-r_i-r_j`, where `r_i=max(0,6-min(i,47-i))` and sum r=42.
Each actual port is used with probability at most 1/36, by the A budget
at a=1/48. Thus the expected increase is at least 26/3, but the priced
budget only permits 149/18. This excludes even arbitrary correlated and
nonuniform port selections under the once-per-block requirement.

The example can be a feasible fundamental point: for q>=3 put M
within consecutive pairs in the halves and let B be the alternate
cycle matching. In each A bundle join outgoing local label j to
incoming j+1 modulo 48. Then M+A has one cycle per bundle, and A+B
has two large cycles. Swapping the arrivals 0 and 1 in one bundle
leaves M+A unchanged and joins the two A+B cycles, since those two
A edges connect different A+B components. The A quotient minimum
cut is 96 and B's symmetric quotient is a doubled cycle (minimum
cut four). Thus a=1/48 is feasible. The mixed law above succeeds on
this very example by allowing multiple visits.

The accompanying verifier checks local rational calculations, the
finite obstruction, and representative base graphs. The infinite
claims are analytic, not extrapolations from enumeration.
