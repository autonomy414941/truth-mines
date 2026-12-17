# Weighted coordinate 4/3 via matching-dependent tree capacities

Let x be supported on a subdivision of a simple cubic bipartite kernel.
Each nontrivial path has x=1 on all its pieces by degree two and
the subtour variable upper bound, so suppress the path as a kernel
edge of value one. The resulting x has degree two at every kernel
vertex, including if some paths were suppressed. Then y=1-x is in the
perfect matching polytope by bipartite degree equations. Sample a
matching M with edge probabilities y, and use its complementary
factor F once. A suppressed path always lies in F and lifts fully,
so there is no internal vertex coverage problem. Contract F and
double a spanning tree of this quotient.

For an edge in M assign conditional capacity x_e/[6(1-x_e)] for
a single copy of the quotient tree. Edges with x_e=1 cannot enter M
with positive probability. If for each quotient of a positive-mass
state every k-part partition has total crossing capacity at least
k-1, a tree law satisfying these capacities exists by the graphic
spanning-tree base polytope (equivalently fractional tree packing).
Consequently the combined multigraph obeys expected use
x_e+2(1-x_e)*x_e/[6(1-x_e)]=4x_e/3, with x_e=1 lifted wholly
once. One can use only a selected collection of matching states
provided it represents y. In particular if every nontrivial
quotient has even mincut >=kappa, it packs kappa/2 trees, so the
condition follows from x_e>=12/(kappa+12). This simple global
floor is not itself a new optimal-value class when the feasible
point is in the relative interior and uniform 2/3 would also
be optimal; with floor >1/2 it also cannot coexist with
adjacent kernel weights x_e=1. The heterogeneous capacity
condition avoids both drawbacks.

## Exact nonuniform optimal witness: Tutte–Coxeter support, 7/6

Use the cubic bipartite incidence graph between the fifteen duads
(unordered pairs from {0,...,5}) and the fifteen synthemes
(perfect matchings of K6). Number both in increasing lexicographic
order, with duads vertices 0,...,14 and synthemes 15,...,29. It has
288 perfect matchings, with 144 complementary Hamilton cycles
and 144 two-cycle factors. For all two-cycle factors the quotient
cut has at least ten edges, certified by complete matching census.

Perturb x=2/3 by ±1/3 alternating around the 8-cycle
0,15,9,26,3,24,13,16 (and return to 0), plus first.
Thus four edges become one, four become one third, and the other
37 remain two thirds. Degree equations hold. A Hamilton cycle
available for cut checking is
0,16,10,23,2,21,5,24,13,19,1,20,8,26,3,25,11,22,7,29,9,15,14,18,6,28,4,27,12,17.
Cuts crossing it at least six times have x>=2 from this cycle
alone. A cut crosses a cycle at a positive even number, and
the boundary set determines it up to complement. The exact
2/4-boundary replay checks all 27,840 remaining cuts, x>=2.
The same holds for intermediate perturbations by convexity.

Choose no connector tree edge when the factor is Hamiltonian.
When it has two cycles there are at least ten matched connectors,
of which at most four are low edges. Select uniformly among
the remaining connectors. At full perturbation these have x=2/3
because the x=1 edges never occur in the matched state. Thus
there is no doubling on low or high edges; a medium edge gets
expected total at most 2/3+2*(1/3)/6=7/9=(7/6)x.
The same bound works along the convex segment of perturbations
by forbidding the same four low edges: remaining edges have x>=2/3,
and still at least six candidates. This is an actual weighted
coordinate guarantee on a nonuniform point, not merely a bound
for one graph metric. To make the full perturbation optimal,
use metric costs 1-epsilon on the four x=1 edges, 1 on remaining
support, 1+epsilon on all other pairs (0<epsilon<=1/3).
Any feasible point pays at least n-4epsilon (degree sum and x<=1);
this point attains it, whereas uniform 2/3 is strictly worse.
One may subdivide any chosen value-one edges, preserving feasibility
because path boundaries either inherit the kernel cut or contribute
at least two along one path. The tour law lifts these whole paths
once and keeps the same coordinate guarantee. Discount all the
new value-one support pieces in the analogous metric if an
optimal subdivided instance is required.

No novelty priority claimed. This is not a theorem for arbitrary
cubic support, since more factor components and smaller weighted
crossing capacities may prevent the connector selection.

## Entire nonuniform color-symmetric face for at-most-two-cycle colorings

Let G be connected cubic with a proper three-edge-coloring
M_0,M_1,M_2. Suppose each complementary factor F_i=G-M_i is Hamiltonian
or consists of exactly two cycles separated by L_i>=6 edges. No
bipartiteness is needed in this statement. Set a_i=0 for a Hamiltonian
factor and a_i=2/L_i otherwise. For nonnegative lambda summing to
one, put x_e=1-lambda_i on color i. This is subtour feasible exactly
when lambda_i<=1-a_i for all i. Indeed at any cut not entirely of
color i the factor F_i crosses in a positive even number of edges.
A cut can avoid at most one factor (as the underlying graph is
connected and colors are disjoint). If it avoids F_i, its shore is
one of the two cycles and its value is (1-lambda_i)L_i, giving the
stated necessary and sufficient bound. Degree equations are immediate.

Tour template T_i consists of F_i and, if it has two cycles, one
uniformly chosen doubled bridge from its L_i candidate edges. Thus
in colors other than i its expected use is exactly one, and in
color i it is <=a_i. The clipped simplex vertices are the Hamilton
vertices lambda_i=1 (a_i=0), and the edge truncations
lambda_i=1-a_i, lambda_j=a_i, lambda_k=0. Two positive upper
constraints cannot both be tight at a vertex because a_i<=1/3.
At a truncated vertex write a=a_i, b=a_j and
    rho=(1-a*b)/(1-a+a*a-a*b).
Mix T_i with probability q=(1-rho*a)/(1-a) and T_j with
probability 1-q. Then expected use in color i is <=rho*a,
in color j <=rho*(1-a), and color k remains one. This follows
by substituting q; also 0<=q<=1 from rho>=1 and rho*a<=4/9.
Finally rho<=4/3 is equivalent to
    (1-2a)^2 >= a*b,
true for a,b<=1/3. Mix the vertex-specific tour laws to obtain
coordinatewise 4/3 for the entire clipped simplex. More precisely
the maximum of these endpoint ratios suffices. A value-one
path on a color lambda_i=0 can be subdivided without losing this
guarantee: every positively weighted polytope vertex representing
that point also has lambda_i=0, and the two template tours
at it always use that color exactly once. Feasibility under
subdivision is as in the preceding example.

In particular, if only F_0 has two cycles, the bound is
1/(1-2/L_0+4/L_0^2) on the whole color-symmetric face. This applies
to the unbounded-degree two-cycle assemblies with their given
three-coloring and may approach one with increasing L_0 while
allowing x on color zero as small as 2/L_0. Costs can make such a
nonuniform x optimal and uniform 2/3 nonoptimal: discount the
third color (where x=1), keeping all other costs one. At a
truncated vertex its cost is n-epsilon*n/2, the universal
minimum for these discounts because x_e<=1. This particular
objective may also admit an optimal Hamilton tour; the theorem
is a stronger coordinate statement, not a claimed cost gap.
It excludes general non-color-symmetric support vectors.

## Avoiding doubled-tree failure with many factor cycles

Let q>=4, p>=4, n=q p, gcd(p,q+1)=1. Define the cubic bipartite
circulant on L_i,R_j modulo n with shifts {0,q,q+1}. Color zero
denotes shift q+1; the other colors denote shifts 0 and q.
The complementary F_0 consists of q cycles, each on residues
i modulo q. The quotient consists of p parallel matching edges
on each edge of a cycle of q quotient vertices. The other two
factors are Hamiltonian because the differences of their two shifts
are 1 and q+1 respectively, both coprime to n.

For a color-symmetric vector x_i=1-lambda_i, deg=2 is automatic.
Both Hamilton factors cross every nontrivial cut at least twice.
The only additional subtour constraints are cuts that F_0 avoids,
unions of its q residue cycles; each such cut has at least 2p
color-zero edges. Thus the exact feasible domain is
0<=lambda_0<=1-1/p, lambda_i>=0, sum lambda_i=1. At either truncated
vertex x_0=1/p. A template based on F_0 and a doubled tree of its
quotient uses at least 2(q-1) zero-colored edges, against total
4q/3 permitted by coordinate 4/3. This exceeds the budget for
q>=4. The two Hamilton templates use all n zero-colored edges,
so their mixing cannot repair that restricted family.

Use instead one crossing edge L_i--R_(i+q+1) for each i from
0 through q-1. In modulus residues these edges traverse the
quotient cycle once. At each residue r=1,...,q-1 its incoming
port R_(r+q) and outgoing L_r are adjacent by a shift-q factor edge;
delete that one edge, leaving a spanning path. At residue zero
the ports are L_0 and R_(2q). The three-edge short arc is
L_0--R_q--L_q--R_(2q), of shifts q,0,q. Use the complementary
long arc once, delete the central edge of the short arc and use
its two remaining edges twice. Thus all vertices are covered and
the crossing edges plus the long/spanning paths connect everything.
The two endpoints of every residue path have one new crossing edge;
in the special residue the doubled short branches add only even
degrees. This is therefore a connected spanning Eulerian
multigraph on the original support.

Relative to F_0, the shift-0 count decreases by one; shift-q count
decreases by q-3; q color-zero edges are used once. Average over all
n simultaneous translations. Expected uses are exactly
  shift q+1: 1/p,
  shift 0:   1-1/(qp),
  shift q:   1-(q-3)/(qp).
In particular this same law works at both truncated vertices with
coordinate ratio at most (qp-1)/(q(p-1)) < 4/3, since each nonzero
factor color has HK weight at least 1-1/p there. At the two
other vertices use the Hamilton factors; convexity proves the bound
throughout this color-symmetric face. This gives a closed-form
repair with arbitrarily many factor cycles and shows exactly why
the factor-plus-doubled-tree restriction fails at those vectors.
The proof does not make a claim about arbitrary non-color-symmetric
vectors, arbitrary quotient cycles, or degree-two subdivision of
an edge that receives full weight here but is not used exactly
once in the repair. Prior-art agreement and novelty are unverified.

## Arbitrary seam permutations in an oriented cycle quotient

Replace the circulant shift relation by an arbitrary cyclic sequence
of q>=4 factor cycles, each of length 2p with p>=4 vertices of each
bipartition color. M_0 is an arbitrary bijection on each forward seam:
all left vertices of cycle i match to all right vertices of cycle
i+1. Internal factor colors 1 and 2 alternate along each factor
cycle. Thus the quotient of F_0 is again the p-fold q-cycle, but
the seam permutations may be completely unrelated. The other
complementary factors may be Hamiltonian or have two cycles with
at least six connectors, as in the at-most-two-cycle statement.

There is a uniform-seam supported tour law T_0 for this graph,
not requiring any circulant symmetry. Choose a special factor
cycle uniformly from the q possibilities, and choose its outgoing
seam edge uniformly from that bundle. Follow the directed quotient
cycle. In each ordinary cycle the selected incoming edge fixes its
right endpoint; choose one of the two adjacent left vertices by
selecting either factor color uniformly. The selected outgoing
seam is the one incident to that left vertex. Remove the intervening
factor edge and use the remainder of the ordinary cycle as a
spanning path. The last selected seam comes back to the special
cycle. Each ordinary passage maps the incoming label to the
outgoing label by a bijection, conditional on the chosen factor color,
so every seam edge has unconditional use exactly 1/p.

At the special cycle the two required ports are of opposite colors.
Use the longer arc once and use the shorter arc twice except for
one uniformly chosen omitted edge. At an antipodal tie choose
which arc to double fairly. This visits all vertices, keeps
the two endpoints odd within the cycle, and is connected with
the q used seams. Each ordinary cycle edge has expected use
1-1/(2p) conditional on that cycle being ordinary. For a fixed
special-cycle edge the excess over one is at most 1-2/p because
an odd shorter arc has length <=p and, if the edge is in it,
its expected use is 2(1-1/length). For p=4 the shorter odd
length is at most 3, and for p=5 length 5 is a fair tie, giving
excess at most (1/2)(1-2/5)=3/10 in that case and at most 1/3
otherwise. Thus the internal edge usage is bounded by
    theta <= 1 - 1/(2p) + (1/q)(1 - 3/(2p))
             <= 5/4 - 7/(8p),
with stronger bound (1-1/q)(1-1/(2p))+1/(3q) for p=4,5.
For p>=6 and q>=4 the latter loose bound is <=4(1-1/p)/3
because q(2p-5)>=6p-9; the two small p cases pass the stronger
bound directly. Also the loose upper bound is always
<=4/3-1/p (because p>=4).

The color-symmetric feasible region remains clipped by
lambda_0<=1-1/p and by lambda_i<=1-a_i for i=1,2, where a_i=0
for Hamiltonian F_i and a_i=2/L_i<=1/3 otherwise. The same
cut proof applies: each cut disjoint from a factor consists only
of its omitted color, and at most one factor can miss any given cut.
On the whole lambda_0 upper face, T_0 alone achieves coordinate 4/3.
Vertex truncations with lambda_0=0 were proved in the two-cycle
section; the Hamilton vertices use their factors. It remains to
address lambda_i=1-a, lambda_0=a, lambda_j=0 for i nonzero and
a=a_i>0. Mix the template T_i from above with T_0 of probability
delta. Let b=1/p. On color zero the bound is
1-delta(1-b), on color i it is a+delta(theta-a), and unused
color j is bounded by max(1,theta)<=4/3. To fit 4/3 times
x, require
    delta >= max(0,(4a-1)/(3(1-b))),
    delta*(theta-a) <= a/3.
If a<=1/4 choose zero. Otherwise the lower bound suffices by
(4a-1)(theta-a)<=a(1-b). Indeed on a in (1/4,1/3] the expression
a+a(1-b)/(4a-1) decreases (differentiate), and at 1/3 equals
4/3-b, an upper bound on theta. The lower bound is also <=1.
Thus every vertex and the whole clipped face have 4/3. This
does not assume the seam permutations admit a Hamilton quotient
tour that lifts by only adjacent transitions, or require
symmetry of the individual cycles' wires. Non-color-symmetric
fractional points and nonoriented/noncycle quotient graphs
are outside this statement.

## Non-color-symmetric optimal subtour points on oriented cycle quotients

Keep the oriented q-cycle quotient with all factor cycles of length
2p and arbitrary forward seam bijections, but let x be arbitrary
on this support. Assume degree two, 0<=x<=1, total one on each seam
bundle, and each factor edge x_e>=1-1/p with q>=3,p>=4. For a cycle
vertex v let a_v be the x value of its unique incident seam edge.
On its two factor edges set h_e=1-x_e. Then sum of h at v is a_v
by degree, and in particular total h on a factor cycle is one.
This is an exact coupling of incoming right-port and outgoing
left-port distributions on adjacent vertices: conditional on
incoming v with a_v>0, pick outgoing edge e with probability
h_e/a_v. Zero-mass arrivals need no prescription.

Choose a uniformly random special cycle, then choose its outgoing
seam according to that bundle's x weights. Propagate adjacent
transitions through the other q-1 cycles. By the coupling, each
of the q seam edge marginals is exactly x_e even though the last
incoming port need not be adjacent to the starting outgoing port.
On an ordinary factor cycle drop its transition edge and use all
others once; conditional on that cycle being ordinary its expected
edge multiplicity is 1-h_e=x_e. At the special cycle use the
longer arc once, and the shorter odd arc twice except one
uniformly omitted edge. Conditional on its endpoint choices, a
factor edge in the short arc has expected use 2-2/length<=
2-2/p<=2x_e, and a long-arc edge is used once <=2x_e. Therefore
after uniformly selecting the special cycle every factor edge
has expected use <=(1+1/q)x_e<=4x_e/3, and all seam marginals are
exactly x_e. No coloring or Hamilton assumption on the other
factors is required. More generally any probability weights
w_i on the special cycle are valid if
    (1-w_i)x_e+w_i*(2-2/p)<=4x_e/3
on each of its factor edges with positive w_i; replace the bound
on special edges by max(1,2-2/p) if using smaller p. This permits
nonuniform lower barriers from one cycle to another. The argument
is for a specified cyclic unit-bundle face, not cuts of arbitrary
quotient topology or bundles with arbitrary total.

These degree-two vectors are indeed subtour feasible under the
assumptions: if two factor cycles split, their factor crossings
alone contribute at least 4*(1-1/p)>=2. With no split, each
nontrivial quotient cycle cut contains two unit bundles. With one
split and both adjacent cycles wholly on the same cut side, use
the complement if necessary so they are both outside. Every
incident seam weight from the selected subset of the split
cycle then crosses; these total the sum of a_v over the subset,
at least h of its factor-boundary edges. Thus factor and seam
contribution of this cycle is at least its integer number of
factor-boundary edges, >=2. If its two adjacent cycles are on
opposite cut sides, along the remaining path of whole cycles at
least one unit bundle crosses. Factor contribution is at least
2*(1-1/p)>=1, completing the cut. Nontrivial cuts involving
only complete cycles are already covered.

Genuinely non-color-symmetric optimal metrics exist in this class.
Give each cycle vertices L_j,R_j with adjacent edges L_j R_j
(first factor color) and L_{j+1} R_j (second). Choose h on the
second color equal 1/(2p), and on the first color values
0,1/p,1/(2p),...,1/(2p). This gives identical incoming/outgoing
marginal multisets with three distinct weights. Use this template
or its reflection L_j->L_(-j), R_j->R_(-j-1), which exchanges the
two factor colors, and wire each adjacent pair with equal seam
marginals. Use at least one cycle of each type. All factor x
are >=1-1/p and one edge from each factor color is saturated
somewhere. To make this point optimal, use baseline distance one,
a positive small surcharge for crossing between different
cycles, another positive surcharge for being outside the support,
and a small discount on the designated saturated edges (one
from each factor color suffices). Keep all distances in [0.9,1.2]
by taking each increment 0.1. The objective is bounded below by
N+0.1q-0.1 times the number of discounted edges: total degree
mass is N, intercycle mass >=q from cluster cuts, and each
discounted edge has x<=1. The described x attains this bound.
No supported color-symmetric point can attain it, since it
would require both factor colors globally at one and hence zero
seam mass. Off-support points with positive off-support mass
cannot attain the bound either. Thus this analytical locus does
not reduce to a metric for which the earlier color-symmetric
theorem covers an alternative optimum. The exact explicit
4-cycle-of-cycles instance is checked in the [independent
verification](verify_tsp_nonuniform_ring.py), including every sampled walk's connectivity/parity.

## Nonunit seam mass and irregular degrees

For the same oriented ring, each factor cycle may have length 2p_i
with p_i>=4, and each vertex may have any number (including zero) of
incident seam edges on its permitted incoming or outgoing side.
There may even be parallel seam copies. Let x have degree two,
0<=x<=1, and x_e>=1-1/p_i on cycle i's factor edges. Bipartite
degree balance around each cycle forces equal total incoming and
outgoing mass b, hence the same b on every seam bundle. Assume x is
subtour feasible, so b>=1 by a cluster cut. Also b=sum_Fi(1-x_e)
<=2 by the internal floor. (The previous cut proof also implies
feasibility once b>=1.)

Normalize the local h=1-x coupling by b. At an outgoing vertex choose
an individual seam edge in proportion to its x weight; conditional on
arriving at a vertex pick a factor transition by h over that port's
total seam mass. Thus actual seam marginals are x_e/b and ordinary
factor usage is 1-(1-x_e)/b. Special short arc repair gives per-edge
upper U_i<=2-2/p_i, and if p_i=4,5 the better upper 4/3 proved above.
For q>=4 and p_i>=6, dividing by x_e>=1-1/p_i, the uniform special
choice gives
  use/x_e <= 1+1/q + (1-1/q)/(2(p_i-1)) <= 53/40 < 4/3.
For p_i=4 or 5, bounding the usual decision with b<=2 and the
special decision by 4/3 gives upper ratios 95/72 and 121/96,
respectively. Thus arbitrary modest nonunit bundle mass, degree-two
ports and higher-degree ports all fit a direct weighted 4/3 theorem.
A sufficient adaptation for general internal minima is to give
cycle i special-selection probability w_i satisfying
   (1-w_i)[1-(1-x_e)/b]+w_i U_i <= 4x_e/3
for all its factor edges, with w_i nonnegative and sum one. This
optimizes the conservative bound without assuming equal widths.

## Complete square-cycle case with x_internal>=1/2

Now let p_i=2 at every cycle and q>=3. Each square is a K2,2 with
two input and two output vertices, complete internally; a seam
may consist of an arbitrary subset of the corresponding 2x2
connections (possibly with copies). Take x as above with every
internal x>=1/2, so the total b lies in [1,2]. We prove 4/3 in
this entire range by splitting into two lane counts.

A 2x2 nonnegative matrix with total b and row and column sums <=1
contains a nonnegative submatrix whose rows and columns all sum
delta=b-1. To verify, use a common diagonal weight d and common
off-diagonal weight delta-d. Feasibility is exactly
min(m00,m11)+min(m01,m10)>=delta: the left side is the minimum
of the four row/column sums, each >=b-1 because the complementary
row/column is <=1. For parallel edges, aggregate by endpoints and
distribute any carved mass within the original capacities.
Apply this to each seam x and also to each local omission
matrix h=1-x, both of total b and port sums <=1. Subtract the
carved matrices and normalize by 1-delta to get b=1 seam and
h matrices agreeing in port marginals, since every carved port
mass was delta. Normalize the carved data by delta for b=2,
where seam and h matrices are doubly stochastic. Set both modes'
internal weight back to 1-h. At boundary b=1 or 2 omit the absent
mode. Their convex mixture reconstitutes all old x.

The b=1 local-mode law uses one seam per bundle and ordinary
adjacent transitions as previously. At a square the two selected
opposite-color endpoints are always adjacent, so the special
cycle simply drops their one joining edge and uses the other
three. Every special internal edge has usage <=1. Even if an
auxiliary b=1 weight is zero on such an edge, the original
factor contains it and its use is charged to the final mixed x.

For b=2 sample a perfect matching in each seam with its
doubly stochastic weights, independently; all seams preserve their
matrix marginals. At ordinary squares sample the internal perfect
matching with marginals 1-h (doubly stochastic in the auxiliary law).
The composition of the incoming-to-outgoing bijections around the
whole ring would have two cycles if it were the identity. Choose the
special square's matching to make that product the transposition;
both possible bijections are physically present, so the result is a
Hamilton cycle through all vertices. Each special square edge is
used at most once.

In each lane count choose the special square uniformly. The total
mixed expected internal use is at most (1-1/q)x_e+1/q; for x_e>=1/2
this is <=(1+1/q)x_e<=4x_e/3. Seam marginals equal x_e exactly, since
both mode marginals do. This includes nonuniform, non-color-symmetric,
nonunit bundle square rings; the auxiliary x^(1) and x^(2) need not
meet the original lower floor individually. No 4/3 guarantee is
asserted for rings with internal x<1/2 or arbitrary other topologies.

## Unit-bundle rings without any interior weight bound

For b=1 the previous internal lower bound can be deleted. Use the
ordinary normalized local h=1-x transitions as before. At the
special cycle the two ports are fixed by the rest of the draw.
Independently omit an edge according to its local h probabilities
(sum h=1). The resulting spanning path is used once between the
two ports and twice on the remaining branches. Every designated
edge is omitted with probability h_e and all other uses are at
most two conditionally, hence its expected use on the special
cycle is at most 2(1-h_e)=2x_e, irrespective of the endpoint
coupling. Thus q>=3 yields coordinate (1+1/q)x<=4x/3 on this entire
face, even with value-zero factor edges. Each zero edge is omitted
both ordinarily and in the special repair. Unequal cycle sizes,
higher-degree seams and arbitrary matching/transition matrices
are allowed as before.

The cut proof establishing subtour feasibility on the unit-bundle
face likewise needs no individual lower bound: in a split factor
cycle the crossing factor weight is at least its two crossing
edges minus the total h=1, hence at least one. This suffices when
two cycles split or when the whole-cycle route between neighbors
supplies a unit crossing bundle. For the one-cycle exception with
both neighbors on the same side, the same local h port-degree
argument still yields two. Therefore this exact support face is
affinely equivalent to the unit flow slice of a nonnegative
circulation cone: orient seam edges from L of each cycle to R of
the next, and orient internal omission edges from R to L in each
cycle. Equality of port margins is exactly conservation. Directed
cycles in this alternating-layer graph have positive whole
winding, visiting each layer k times. Standard simple cycle
decomposition of flows and normalization by the unit winding imply
that the face's extreme points are precisely normalized simple
directed cycles of winding k. Winding one gives a single Hamilton
tour by dropping its one transition edge per cycle and following
its selected seams; only winding k>1 needs the special repair.
No low-weight or planarity assumption is used for that description.

## Square two-lane exact parity and quantitative interpolation

If b=2 and port marginals are <=1, they are exactly one. Thus
both the seam matrices and the usual internal x matrices are
2x2 doubly stochastic. Represent each as the mixture of its two
permutation matchings, with bit expectation t_i for each of
the 2q alternating layers, relative to consistently ordered
labels on ports. A chosen combination yields one Hamilton tour
iff the XOR of all chosen bits is odd. For any even bit template
v, choose the cut following one of its two whole lanes. The cost
of this cut in x is exactly 2 sum_i |t_i-v_i|: at each block both
edges of the opposite matching cross and no edges of the selected
matching cross. Hence the subtour inequalities imply that t
lies in the cube with all the open L1 balls of radius one centered
at even corners removed.

For completeness this remaining polytope has only odd vertices.
If one coordinate of a point is fractional, choose the even corner
agreeing on the integer coordinates and its unique possible
last bit to obtain a violated inequality. For a point with at least
two fractional coordinates, any tight parity inequality agrees on
all integer coordinates (otherwise distance is already >=1 plus
the fractional terms). If two different even corners are tight,
their distance is an even integer >=2. The sum of the two tight
distances is two, which forces that they differ in exactly two
indices, and no fractional indices outside those two can exist.
The resulting two active normals on the fractional coordinates
are opposite, of rank one. Consequently no point with >=2 fractional
coordinates is a vertex either. Integral feasible points are
exactly the odd corners. Taking their convex combination yields
the original x as a combination of Hamilton tours. This proves
integrality of this b=2 square face, not arbitrary square-ring
subtour points. A half-grid of all 729 bit vectors for q=3
was checked directly against all subset cuts.

For intermediate 1<b<2 and port marginals <=1 one can carve
the two lane modes as above even without any minimum internal x:
all h and seam 2x2 matrices have total b and row/column totals
<=1. Let delta=b-1. The b=1 auxiliary law has special excess
at most x^(1)_e by the general unit-bundle theorem. For the carved
b=2 auxiliary point, if its bit margins lie outside the odd
polytope, there is exactly one offending even corner v, since
open radius-one L1 balls about even vertices are disjoint. Put
mu=1-||t-v||_1. The bits' marginals admit the explicit joint
law with probability mu on v and |t_i-v_i| on the odd corner
obtained by flipping i alone. Flip one internal square bit only
in that exceptional state, with any prescribed allocation over
the q squares. Thus the additional marginal in a newly used
internal edge of its flipped matching is delta*mu times that
square's allocation. The opposite matching's edges decrease.
Combined with the b=1 special excess bound, one obtains a small
linear feasibility test on two distributions of repair locations
to fit all actual original x budgets. It is sufficient, not
proved feasible for every intermediate subtour point. The purely
coordinate criterion may also depend on the choice of carved
margins.

If all original square port masses are <=1 and x_internal>=t,
the same carve and special-square mixture in the b1/b2 construction
gives 4/3 for t>=3/(q+3), via (1-1/q)x+1/q. This extends the
1/2 floor whenever q>3. A heterogeneous sufficient condition
without parity analysis is that one can assign special
probabilities w_i with sum one and
    w_i <= min_{e in square i} x_e/[3(1-x_e)]
(interpret the ratio as unrestricted when x_e=1). In the
one-lane auxiliary mode the old h^1 pairing may be nonuniform,
but the 2x2 Fréchet bound for its special endpoint coupling gives
special use <=min(1,2 x_e^(1)). In the two-lane auxiliary mode
special use is <=1. A sharper explicit two-repair test uses
the exact parity deficit from the previous paragraph, and
handles the increase on only two switched square edges rather
than all four; existence of suitable carve and repair allocations
for all low interior weights is not proved.

## Hamilton-only barrier at intermediate square mass, with exact Euler repair

At q=3 label the twelve vertices by layer pairs (2l,2l+1), l=0,...,5.
Take edges in lexicographic order within each consecutive layer block
(2l+a,2(l+1 mod 6)+b), a,b in {0,1}, with odd blocks the seams.
The half-integral vector
    (1,0,1/2,1; 0,1/2,1,0; 1,0,1/2,1; 1/2,0,0,1;
     1/2,1,1/2,1/2; 1,0,0,1/2)
has b=3/2 and port masses <=1. Exhaust all 2047 cuts to verify
subtour feasibility. Its positive support has exactly two Hamilton
cycles; both use the edge (9,11), whose x value is one half.
Thus no law supported solely on Hamilton cycles *on that support*
can have usage <=4x/3. In contrast a six-state equiprobable law
of connected spanning Eulerian multigraphs (listed and rechecked in
the exact verifier) does satisfy every edge's 4x/3 cap. This is a
concrete intermediate-mass barrier to Hamilton-only rounding;
the Eulerian enlargement is genuinely necessary for this approach.
It does not obstruct metric shortcutting or prove an integrality gap
above 4/3.

## Complete unit bundles even with two factor cycles

Decompose the layer circulation into normalized simple directed
circuits. A circuit of winding k uses k distinct marked internal
edges on each factor (a matching) and k distinct seams in each
direction. Its x has marked edges 1-1/k, unmarked edges 1, and
chosen seams 1/k. Winding one opens both factor cycles into paths
and joins them into one Hamilton cycle.

For k=2,3,4 compress each path of unmarked edges between two
successive marks to a single compulsory edge. This preserves
the edge budgets on expansion: each original path constituent
receives exactly the multiplicity of the compulsory edge, so no
internal vertex is lost and parity is preserved. Index marks
along the directed circuit; the seam edges in the compressed
core are A_Li--B_Ri and B_Li--A_R_(i+1). The factor cycles then
vary only by their cyclic order of the marks and the two possible
orientations at each mark. For winding 2 and 3 the first factor's
order can be fixed by rotation and reflection; for winding 4 the
checker verifies both factors' full order sets.

### A 5/4 two-cycle bound and non-unit normalization

The compact coverage extends to a 5/4 upper bound: for winding
k=2,3 use the above order/direction sets; for k=4 enumerate the two
cyclic marked orders and direction vectors, up to symmetries of
the canonical alternating 16-edge marked/seam circuit preserving
the edge types. There are 190 orbits, all exactly replayed in the [certificate checker](verify_two_cycle_winding_5_4.py). The
checker generates all rooted cyclic orders on both factors (not
just the reflection-normalized generator inputs), and independently
identifies the orbits by numbering the circuit starting at every
vertex and crossing its marked edge first. It also checks the
mandatory unmarked paths and all connected Eulerian state budgets
at 5/4. For k>=5 the restore-both-cycles, double-one-uniform-seam
construction has seam ratio 1 and internal ratio k/(k-1)<=5/4.
Mixing the normalized circuit laws proves coordinate 5/4 for any unit-bundle two-factor point. No optimality of the 5/4 bound is claimed.

For two factor cycles suppose the two oriented bundles each have
mass b>=1 and replace seam weights x by x/b and internal weights x
by x'=1-(1-x)/b. Conservation preserves degree two and the sum of
internal deficits becomes one on each factor. The normalized point
satisfies all subtour cuts: if both cycles are split, each internal
boundary has at least two edges and total deficit at most one; if
just one is split, take the cut side omitting the whole unsplit
cycle and use that the induced internal graph is a union of paths
and x'<=1; if neither is split, there are two unit bundles across
the cut. The unit 5/4 law for x' meets the original (4/3)x
coordinate budget on the seams, and also on each internal edge
satisfying (16b-15)x>=15(b-1), by direct multiplication. This is a
sufficient condition only, not an obstruction at lower weights.
