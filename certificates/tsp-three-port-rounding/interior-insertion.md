# Insertion at an internal slot also preserves a robust real law

In the setting of [port insertion](port-insertion.md), the middle slot
p may instead be internal. Assume p has two residual half edges and a
prescribed incident unit edge, with the usual robust certificate:
the normalized unit charge is one on odd states and two on even
states, so the old incident unit edge is odd in at least two units
of state mass when total mass is three.

Use the same local fragment and replacement as for a port. An existing
positive half-edge multiplicity can be normalized to one (odd) or
two (even), without losing connectivity or increasing load. Let
h_(u,v) be the normalized state mass for the old two half loads u,v
in {0,1,2}, summing over all designations of the even *port*. Since
the original internal vertex p is even, u+v is odd exactly when its
incident unit edge is odd. Thus the nine masses obey:

    h >= 0, sum h = 3,
    sum u*h <= 2, sum v*h <= 2, sum ((u+v) mod 2)*h >= 2.

Choose toggled masses f_(u,v), using a conditional coin within each
row (do not change the even-port designation). Require:

    0 <= f <= h, f_(0,0)=h_(0,0), f_(1,1)=0, sum f >= 2,
    sum [u*(h-f) + (1-(u mod 2))*f] <= 2,
    sum [v*(h-f) + (1-(v mod 2))*f] <= 2.

The first fixed choice ensures new slots attach even when both old
half edges are absent; the second avoids isolating p from its old
outside edges. All other rows use the same toggle/untoggle fragment
as the port proof. It preserves parity at p, the exterior attachment
of each nonzero old edge, and connectivity of the inserted vertices.
The new unit edge has total normalized load 6-sum f <= 4. The
incident old unit edge and all other old unit paths are unchanged.

The verifier enumerates all vertices of the nine-coordinate mass
polytope exactly. In a positive support of size k, the normalization
and active moment constraints must have rank k at a vertex; there are
only four such rows, so enumerate supports of size at most four
and choose k-1 of the three inequalities along with normalization.
Rational elimination and the original inequalities give exactly 13
distinct vertices. For each, a pinned small rational toggle certificate
satisfies all displayed bounds. Since the (h,f) constraints are linear,
convex combinations give a toggle vector for every feasible real h.
The same checker verifies fragment parity and connectivity for all
allowed individual rows.

Feasibility under the union-of-pairs cut characterization is unchanged.
For a cut of a union of prescribed pairs, if p and the new pair
u,v are on the same side, the fragment contributes the old cut
weight. If they are on opposite sides, q old crossing half edges
are replaced by 4-q, never decreasing the cut. If the old side
has no vertices, the new pair contributes four outgoing half
edges. Thus the closure applies to any eligible internal
slot as well as a port, with no bound on the number of insertions.
