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

## Reduction to exceptional points for a locally C1 interface

Consider instead proper open colour regions with dense union on an open
neighbourhood of \(D\). In the
stress construction use only points in those regions, whose closures
still cover the disk. A regular point is an interior point or a
point at which one embedded C1 interface separates two locally
connected open sides of distinct colours. Denote the remaining set in \(D\) by \(E\). We make no curvature bound.

* The stress, after cancelling opposite masses on each geometric
  pair, is carried by straight chains of unit steps with endpoints in \(E\).
  In particular it has finite support when \(E\) is finite.
* Direct cancellation cannot use two regular points. If it uses
  one regular point and one exceptional point, the interface at
  the regular point must coincide locally with a unit circle
  centred at the exceptional point.

In particular, if no such circular germ occurs and no two
exceptional points are separated by a positive integer distance,
this local model cannot support a proper six-colouring near \(D\),
even when \(E\) is infinite.

To see this, note that if \(q\) is a limit of points of a label,
then \(C(q)\) cannot intersect the open region of that label:
an interior intersection would persist for centres near \(q\).
There is thus no contact at an interior point. At a regular interface
point \(p\), any contact \(pq\) is normal to the interface, since
otherwise \(C(q)\) crosses both open sides near \(p\).

Identify unordered geometric contact pairs, and subtract the negative
measure from the positive one to obtain a signed measure \(m\).
Orient each length-one pair by the canonical unit vector \(u\) in
its unoriented direction (positive first coordinate, or positive
second coordinate when the first is zero). The vector endpoint
balance for \(m\) on regular interface points can be projected onto
their Borel canonical unit normal, which equals \(u\) for every
incident pair. The projection says exactly that the signed marginal
of pairs entering these points equals the signed marginal of pairs
leaving them. Each marginal has only one possible partner at each
such point, so the restriction of \(m\) on incoming pairs is
transported to outgoing pairs by \((p-u,p)\mapsto(p,p+u)\).
This Borel bijection also transports the total variation; there is
no cancellation in taking either marginal at a regular point.
The direction does not change. Iteration in either direction must
terminate within \(\lfloor 2R\rfloor+1\) steps, because endpoints
remain in \(D\). Thus almost every pair for \(|m|\) lies in one of
the claimed chains between exceptional points. Two distinct
endpoints determine the direction and the unique unit-step chain,
so there are finitely many possible chains if \(E\) is finite.

For cancellation, each label at a regular interface point can
supply only one sign at a fixed pair \(pq\). Indeed choose a fixed
point \(z\) in that open side close to \(p\) with \(|z-q|\ne1\).
For all sufficiently close \(q'\) of the label, the distance side
of \(z\) persists, and is shared by all points on the locally
connected side, by continuity and properness. If both signs at
\(pq\) occur and \(p\) is regular, both its labels must therefore
have \(q\) in their closures. Neither label can meet \(C(q)\)
in its open region, so \(C(q)\) agrees with the interface near
\(p\).

If \(q\) is also regular, its two labels are exactly the same as
at \(p\). This is impossible: every interface point \(r\) near
\(p\) has both labels in its closure, so \(C(r)\) near \(q\) falls
inside the interface there. The arc of \(C(p)\) at \(q\) already
contains a relative neighbourhood of \(q\) in this embedded
interface. For \(r\ne p\) close enough, the arc of \(C(r)\) near
\(q\) has a nonempty open subarc in that neighbourhood (first take
\(q+(r-p)\), and then nearby points on \(C(r)\)). Distinct circles
cannot share a subarc.

This compression of stress is distinct from the global polygonal
colour exclusion of [Sokolov–Voronov, Theorem 2](https://arxiv.org/abs/2502.01958):
it gives a local necessary contact configuration, but is not a
new exclusion of unrestricted colourings. To apply it to the
6-versus-7 problem, one still needs either regularization of an
arbitrary proper colouring or a stress argument controlling its
potentially unbounded exceptional set.

In fact the necessary exceptional pair may be taken at **unit
distance**, not just positive integer distance. To see this, a
near contact with a regular interface point must lie in the normal
direction into its own open side. In the opposite direction, a
fixed point just inside that side has distance larger than one from
the partner, so local connectedness, as in the preceding argument,
rules out a near contact. If negative mass in \(m\) continued
through a regular point, both inward normal directions would have
near contacts. In coordinates with \(p=0\) and its interface the
graph of \(f\) with horizontal tangent, the circle centred at
\((0,1)\) must avoid the upper open side, and the circle centred at
\((0,-1)\) must avoid the lower open side. This entails
\[
  1-\sqrt{1-s^2}\ \le f(s)\ \le -1+\sqrt{1-s^2}
\]
for all small \(s\), which is impossible for \(s\ne 0\). Thus a
negative uncancelled pair has both endpoints exceptional. The
trace constraint gives \(m(K_{\rm geom})=0\), where
\(K_{\rm geom}\) is the space of unordered geometric pairs. If
\(m\ne0\) it has a negative part; if \(m=0\) there is direct
cancellation somewhere because the original stress is a
probability. Combining the alternatives, **each such disk
contains either a unit-distance exceptional pair or a regular
interface germ which is a unit circular arc centred at an
exceptional point**.
