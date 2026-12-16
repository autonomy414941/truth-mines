# Full seven-slot three-port rounding theorem (finite exact verification)

Take three ports 0,1,2, four internal slots 3,4,5,6, and two prescribed
unit edges 34,56. Let the remaining nonnegative vector y have degree
one on each of the seven slots (and have no entries on the prescribed
edges). Let x=y+chi_{34,56}. Suppose every nontrivial cut has capacity
at least 1 if it separates ports and at least 2 otherwise. For each
designation of the even port, there is a conditional distribution of
connected spanning integer multigraphs on the seven slots with the
other two ports odd and no other odd vertex. The average of the
three conditional edge loads is at most (4/3)x. The distributions
can be lifted through arbitrary subdivisions of 34 and 56 as unit paths.

Proof: the complete cut rule is equivalent, under the degree
constraints, to these eleven inequalities:

* y(E(S)) <= 1 for each S consisting of a prescribed pair plus a
  third slot (two pairs times five choices).
* y(E({0,1,2})) <= 1/2.

To check equivalence, orient a port-separating cut to contain one port.
If it crosses any prescribed edge the lower bound 1 is automatic.
Otherwise the cut side contains zero, one, or two complete prescribed
pairs. With zero pairs the degree constraint suffices; with one pair
the displayed triple constraint gives y(delta(S)) >= 1; with two
pairs the complementary side comprises two ports, for which the
port-triangle bound gives y(delta(S)) >= 1. For a cut not separating
ports orient the side to contain no port. A singleton satisfies the
total degree 2, a prescribed pair has its required capacity 2 from
y, a non-prescribed pair crosses two prescribed edges, a triple
consists of a prescribed pair and one additional slot and crosses
one prescribed edge, and all four internal slots give the
complementary port triangle. This establishes both directions.

The exact verifier verify_three_port_seven_full.py first generates all
362 labeled extreme points of the uncut degree-one polytope by odd
half-cycles plus unit pairs. It intersects with each of the eleven
halfspaces sequentially. In halfspace intersection new vertices are
exactly the intersections with cut-crossing edges: the minimal old
face containing a new vertex in its relative interior must have
dimension one because a single added equality lowers that dimension
by at most one. Two old distinct extreme points are adjacent exactly
when their common tight rows (including the degrees and the common
support zeros) have rank one below ambient dimension. The verifier
eliminates the zero columns and calculates rank modulo 1,000,000,007:
Hadamard bounds every integer minor by at most 6^(19/2), below the
modulus, since degree-row norms are at most sqrt(6) and cut rows are
triangle incidence. All intersection coordinates are Fractions. The
signed distances used in edge intersection must both be strictly
positive on their respective sides; pre-existing on-boundary points
are retained. A separate check explicitly revisits all 126 nontrivial
labeled subset cuts of every final vertex.

The result is 384 labeled vertices (312 half-integral, 72 with denominator four) in 13 symmetry orbits. One
representative of each orbit is verified to have three integer
multigraphs (one per even port) with aggregate at most (4)x.
Connectivity and vertex parity are checked exactly in the finite
search. On either prescribed unit edge, counting an odd state as
one and an even state as two still gives aggregate at most four,
so if an originally unused edge is subdivided it can be replaced
by a doubled path minus a single segment. Interior vertices then
have positive even degree and each nonempty fragment attaches to
a previously connected endpoint. Mixture of extreme certificates
works for all real feasible y: the even port remains a uniformly
chosen label after conditioning on the sampled extreme.

Gluing these gadgets into a bridgeless cubic quotient works by
1/3-marginal perfect matching, exactly as in three-port-five-slot-gadget.md.
The family allows any combinations of feasible seven-slot y, as well
as three- and five-slot gadgets. For arbitrary given metric the
comparison is with this structured point's cost; to compare with the
true LP assume the point is optimal, or use the sufficient
endpoint-toll conditions from the five-slot note. For internal
subdivision segments the toll-only cost assignment continues to work.
The result does not classify repeated/coincident ports, other unit
supports, more internal slots, or general metric TSP.
