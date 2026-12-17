# A local signed unit-contact stress required by any proper six-colouring

Suppose the Euclidean plane admits a proper six-colouring, with
arbitrary colour classes. Fix a closed disk \(D\) of radius \(R>3\).
A signed contact \((x,y,\sigma)\) in \(D\) is a limit of same-colour
pairs \((x_n,y_n)\in D^2\), all of a single label, whose distances
tend to one from below if \(\sigma=-1\), or from above if
\(\sigma=+1\). One may retain the label in the contact data.
The finite-sign, finite-label set \(K\) of such contacts is compact.
All contacts have \(|y-x|=1\). The two signs may occur at the same
limiting geometric pair.

**Necessary condition.** There is a probability measure \(\nu\) on
\(K\) such that
\[
  \int_K \sigma (y-x)\cdot(v(y)-v(x))\,d\nu=0
\]
for every smooth planar vector field \(v\) on a neighbourhood of
\(D\). Thus the vector measure
\(\int_K \sigma(y-x)(\delta_y-\delta_x)\,d\nu\) vanishes; the unit
contacts balance locally, not just directionally. Equivalently the
matrix-valued measure obtained by averaging
\(\sigma(y-x)\otimes(y-x)\,\mathcal H^1\!\restriction[x,y]\)
has zero distributional divergence, by integrating \(Dv\)
along each segment. For a finite collection of contacts this
is an ordinary equilibrium stress on their endpoints.

**Proof.** If there are no contacts, compactness gives a positive
common forbidden interval about one among the same-colour
distances in \(D\). The six closed colour covers of the concentric
radius-three disk would then avoid distance one. This contradicts
[Voronov, arXiv:2304.10163v3, Theorem 1.3](https://arxiv.org/abs/2304.10163).

Suppose a smooth \(v\) made the displayed integrand strictly
positive throughout \(K\). Compactness gives a uniform positive
lower bound. Thus every same-colour pair sufficiently close to
unit length also has that same uniform first-order sign, up to
a fixed loss in the lower bound, using its near or far sign:
otherwise a violating sequence would converge to a contact.
For \(T_t(z)=z+tv(z)\), the squared distance change on a pair is
\[
       2t(y-x)\cdot(v(y)-v(x))+t^2|v(y)-v(x)|^2.
\]
Choose \(t>0\) small enough that the uniform first-order term
dominates the bounded quadratic term. All near-unit pairs
therefore move away from length one on their own side with a
uniform margin. Pairs already a fixed distance away from one
remain so by the bounded displacement. The image \(T_t(D)\)
contains the concentric radius-three disk for sufficiently small
\(t\): for \(z\) in that disk, the map \(x\mapsto z-tv(x)\)
is a contraction of \(D\) into itself. The transformed colour
classes, even after closure, give a forbidden closed cover of
the radius-three disk. Hence no such vector field exists.

For any finite family \(v_1,\ldots,v_m\), take the continuous map
from \(K\) to \(\mathbb R^m\) whose coordinates are the corresponding
signed first-order changes. Its image has zero in its convex hull;
otherwise a strict separating linear combination would give a
vector field of the prohibited type. Thus there is a probability
on \(K\) satisfying the finitely many identities. Compactness of
the probability measures on \(K\) and the finite intersection
property give one measure satisfying every identity. Smooth
test fields determine the stated vector measure. This condition
uses neither BV regularity nor measurable colour classes.

## An affine finite-direction consequence

Take \(v(z)=Mz\) for symmetric \(M\). Then
\(\int_K \sigma uu^{\mathsf T}\,d\nu=0\), where \(u=y-x\).
The trace identity shows the two signs have probability \(1/2\).
Thus the convex hull of the matrices \(uu^{\mathsf T}\) for
near contacts intersects the corresponding hull for far contacts.
In the three-dimensional space of symmetric matrices, Carathéodory's
theorem gives a directional certificate on at most four signed
contacts. The rank-one matrices themselves occupy a circle in
the trace-one plane, parametrized by the doubled direction angle.
For example, if all near contacts have the same unoriented
direction, some far contact must have that direction too.

The full local stress condition is stronger than this affine
one. In a locally finite connected open tile colouring, each pair
of same-colour tile closures lies entirely on one distance side,
so the signs can be read from the tile pairs and limits may
come from several pairs meeting at boundary points.

No contradiction follows from equilibrium alone. In particular
one geometric pair can occur with both signs, and cancellation
at such a pair is a valid but uninformative equilibrium measure.
Even an equilibrium with no directly cancelling pair still
requires further colour-specific control. The argument supplies
a necessary local certificate, not an exclusion of six colours.
