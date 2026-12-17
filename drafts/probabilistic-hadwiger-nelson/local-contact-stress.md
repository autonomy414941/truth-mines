# A local signed unit-contact stress required by any proper six-colouring

**Regularization update.** [The companion proof](weak-measurable-to-baire.md)
now gives the same-palette weak-measurable-to-Baire reduction. The
failed approaches below remain counterexamples to those methods, not
to the regularization theorem. The exceptional-contact conclusions
therefore constrain a Baire representative of any hypothetical six-colouring.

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

## The exceptional circular-arc alternative is locally realizable

Let \(q=0\) and \(p=(1,0)\) and use the two open balls of radius
\(1/10\) around these points. In the ball around \(p\), label the
interior side of \(C(q)\) by \(A\) and the exterior side by \(B\).
In the ball around \(q\), give \(d=(s,t)\) label \(A\) if
\(s>|t|\), label \(B\) if \(s<-|t|\), and label \(C\) in the two
remaining open sectors. Leave the interfaces unspecified.
These are proper open colour regions with dense union in the two
balls. Indeed, for \(x\) in the ball at \(p\),
\(x_1>9/10\) and \(|x_2|<1/10\). For an \(A\)-coloured
\(d\), \(x\cdot d>(4/5)s\) and
\(|d|^2<|d|/10<\sqrt2\,s/10\), so
\(|x-d|^2<|x|^2<1\) if \(x\) also has label \(A\).
For \(B\)-coloured \(d\), \(x\cdot d<-(4/5)|s|\), so
\(|x-d|^2>|x|^2>1\) for \(x\) also of label \(B\).
Within each ball all distances are less than one.

The pair \(pq\) has both signs: for \(h\downarrow0\) take the
\(A\) points \((h,0),(1-h,0)\), or the \(B\) points
\((-h,0),(1+h,0)\). The point \(q\) is exceptional, but the
boundary-adjacency graph of its local labels is just the path
\(A,C,B\) (the cyclic order of sectors is \(A,C,B,C\)).
Thus neither properness on the two neighbourhoods nor acyclicity
of the adjacency graph at the centre excludes direct cancellation.
This construction does not give an extension to a connected
region or to the plane.

There is nevertheless a geometric cost to a longer contact arc.
Take a compact subarc \(\{u:u\in I\}\) of the unit circle centred
at \(q=0\), with constant inner label \(A\) and outer label \(B\)
on a two-sided neighbourhood of the subarc. Compactness supplies
a small fixed radial collar width valid for the whole subarc.
For all sufficiently small displacements \(d\),
\[
\begin{array}{ll}
 d\text{ has label }A &\Longrightarrow
    u\cdot d\ge |d|^2/2\quad (u\in I),\\
 d\text{ has label }B &\Longrightarrow
    u\cdot d\le |d|^2/2\quad (u\in I).
\end{array}
\]
If the first inequality fails at a direction \(u\), then
\(|u-d|>1\), and moving a fixed collar distance inward gives
distance less than one. The intermediate unit point lies inside
the open \(A\) side, a contradiction. For the second inequality,
move outward from a distance less than one. The strict bounds at
the far endpoints of both collar movements hold uniformly for
small \(d\).

For a subarc of angular length \(0<\alpha<\pi\), the rescaled
limiting feasible direction cones of \(A,B\) both have aperture
\(\pi-\alpha\). Each label thus has upper area density at \(q\)
at most \((\pi-\alpha)/(2\pi)\): rescale \(d=r z\) for
\(|z|<1\), and bound the limsup of the indicator of the
inequalities by the indicator of the relevant cone. If the
labels cover almost everywhere, the lower density of the union
of the other labels is at least \(\alpha/\pi\).
Even for a merely dense open union, a strict open wedge of
directions has opposite signs against two directions of the
subarc, so small displacements in that wedge belong to neither
label. Some third open label must therefore accumulate at the
centre. If the compact subarc includes antipodal directions the
inner label cannot occur near the centre at all, by adding its
two opposite inequalities. In particular a directly cancelling
germ cannot extend with a fixed inner label across a compact
semicircle.

These are constraints on the circular-arc alternative in the
preceding necessary condition, not an elimination of that
alternative. Excluding all such centres would require a
compatibility argument between different unit circles, not just
the two neighbourhoods in the example.

## Recolouring narrows circular cancellation to fully blocked centres

Keep the dense, proper, open colour model on a neighbourhood of
the concentric closed disks \(D\subset\operatorname{int}D^+\),
with \(D\) of radius greater than three. Let \(E\) denote the
exceptional set in \(D\). Retain one original support
\(F_i=\overline{D^+\cap A_i}\) for each of the six open labels
\(A_i\), with relative closure in \(D^+\). Say that
\(q\in E\) is fully blocked when
\[
        C(q)\cap F_i\ne\varnothing \qquad(1\le i\le 6).
\]
Here this does not mean that all six colours are locally present at
\(q\). A label is blocked by its original support anywhere on the
unit circle within \(D^+\).

**Necessary condition.** If \(E\) contains no unit-distance pair,
there is a fully blocked \(q\in E\) such that an original regular
interface contains a unit-circle germ centred at \(q\), at a point
in \(D\). We do not assume finitely many exceptional points. The
two labels of that germ accumulate at \(q\) after the recolouring
in the proof; the six blocking statements concern the original
colouring.

**Proof.** Let \(S\subset E\) be the fully blocked set. Both \(E\)
and \(S\) are compact. Because \(E\) is compact and unit-distance
free, choose a small open neighbourhood \(W\supset E\)
with closure in \(\operatorname{int}D^+\) such that distances on \(\overline W^2\) have a positive
gap from one. In particular every point of \(D\) at unit distance
from \(S\) lies outside \(\overline W\).

For each point in \(E\setminus S\) choose a small neighbourhood
in \(W\setminus S\) and a label \(i\) so that distances from
its closure to \(F_i\) have a positive gap from one. Existence
follows from compactness of \(F_i\); if \(F_i\) is empty the
condition is vacuous. These neighbourhoods together with
\(D^+\setminus E\) cover \(D^+\setminus S\).
Take a locally finite relative open refinement in the metric
space \(D^+\setminus S\). Keep the refinement sets subordinate to a
chosen safe neighbourhood, with its safe label. The union \(V\)
of the retained sets covers \(E\setminus S\). Assign each point
of \(V\) any of the chosen labels of refinement sets containing
it, replacing any original assignment there. Away from \(V\)
keep the original points and labels. The new partial colouring
has dense domain in \(D^+\). New-to-new distances avoid an interval
about one by the gap on \(W\); no new-to-old unit pair is possible
by the safe-label property. Original-to-original unit pairs were
already excluded.

Restrict this proper partial colouring to (D) and apply the
signed contact stress. Its domain is still dense in (D). The proof of the stress theorem uses only that the
closures of its labels cover \(D\), so it applies without
openness of the newly assigned sets. At any \(z\notin S\), a
relative neighbourhood meets finitely many refinement sets;
hence an approaching sequence of newly assigned points has
a uniform distance gap from same-labelled original points,
and from all newly assigned points. Thus any contact at \(z\)
comes from original points outside \(V\). In particular
\(z\notin E\setminus S\) because \(V\) is relatively open and
covers \(E\setminus S\). Every stress endpoint is either original
regular or in \(S\), and no pair can have two endpoints in \(S\).

For a contact between original regular points apply the geometric
sign and direction rules to the original colouring. If a contact
has an endpoint in \(S\), its regular endpoint lies outside
\(\overline W\); locally there the original open colour sides
are unchanged, and the rules apply with the new label sequences
at the other end. Thus signed transport still holds at every
regular endpoint. As before the two near directions cannot
coexist at a regular interface: if one partner is in \(S\),
both tests can be made on the unchanged local sides, and if
neither is in \(S\) both can be made in the original colouring.
Any nonzero signed geometric stress would therefore require
a negative pair with both endpoints in \(S\), which is
impossible. The probability stress must cancel directly at a
pair. It cannot cancel between original regular endpoints,
by the original regular-pair argument. The exceptional endpoint
is consequently in \(S\), and the unchanged regular endpoint
has the claimed genuine unit-circle germ. This proves the
necessary condition.

There is also an isolation constraint on any cancelling circle
germ in the original open model. If its sides are \(A,B\) and
its centre is in both original closures, extend the two
inequalities from the preceding section to the closures. A
nearby displacement lying in both closures must satisfy
\(u\cdot d=|d|^2/2\) for every direction of the subarc. Three
distinct directions already imply \(d=0\), so this centre
is isolated in the intersection of those two supports.
This does not prove that the set of such centres is locally
finite, and it concerns original support-pair centres, not the
additional labels that may approach \(S\) after recolouring.

Neither the unit-freeness of \(E\) nor the exclusion of fully
blocked circular centres is known for arbitrary six-colourings.
This argument replaces the circular-germ obstruction by one
with a simultaneous six-colour blocking constraint; it does not
establish the global value of the chromatic number.

## Completing the circle forces a genuine exceptional unit contact

**Necessary condition.** In the dense open model, every closed disk
of radius \(R>4\) contains two exceptional points at distance
exactly one which belong to the closure of a common original
colour. No finiteness, curvature, or regularity condition on the
exceptional set is needed.

Use the stress in the concentric disk of radius \(r\) with
\(3<r<R-1\), without any of the recolouring above. If the
geometric signed measure is nonzero, its trace is zero, so it
has a negative part. The no-two-near-directions argument forces
a negative pair with both endpoints exceptional; a negatively
signed contact comes from a single original label. Likewise
any direct cancellation on an exceptional–exceptional pair
already provides the required common label.

The remaining possibility is a cancelling pair with regular
endpoint \(p\) and exceptional centre \(q\), for which \(C(q)\)
agrees locally at \(p\) with a two-sided interface of labels
\(A,B\), both with \(q\) in their original closures. Let \(G\)
be the subset of \(C(q)\) at which this same local binary
agreement holds. It is nonempty and relatively open.
At a point of \(\overline G\setminus G\), both labels accumulate
by the original open sides at points of \(G\). If such a point
were regular, it would be on the regular binary interface with
exactly these two labels. But \(C(q)\) cannot enter either open
side there, because \(q\) is in the closure of both labels.
It would coincide locally with the interface and belong to \(G\),
a contradiction. Hence if \(G\ne C(q)\), any boundary point of
\(G\) on the connected circle is exceptional and shares *both*
original labels with \(q\). The whole circle is inside the
radius-\(R\) disk, so this is a witness there.

If \(G=C(q)\), the inside label is either \(A\) or \(B\) and
is locally constant around the circle, hence fixed. A compact
semicircle now excludes that inner label from accumulating at
\(q\), by the antipodal inequality above. This contradicts the
two labels at the original cancelling centre and disposes of
the remaining possibility. In the interface-propagation case
the resulting second exceptional point cannot even admit a
local binary interface which is a topological arc separating
two open sides: the same reasoning would force that arc to
coincide with the smooth circle germ.

The dense open hypothesis is equivalent to existence of a
proper colouring in which every colour class has the Baire
property. In one direction, write its classes as open sets
modulo meagre sets. Distinct open representatives cannot
overlap, and an open representative cannot overlap its own
unit translate: a nonempty open intersection would contain a
point outside both meagre errors, contradicting disjointness or
properness respectively. Their union is dense by the Baire
theorem. Conversely, to extend any proper dense open partial
colouring, take any finite family of vertices and constraints,
including assigned labels at already coloured vertices. A
common arbitrarily small translation sends all vertices into
the dense open domain (finite intersection of dense open
translates) and preserves those assigned labels by openness.
Compactness of the space of all colour assignments gives a
global proper extension preserving the open domain's labels,
and each resulting class has the Baire property since the
uncoloured remainder was nowhere dense.

Compare also the equal-palette bichromatic obstruction in
[Sokolov–Voronov, Lemma 1](https://arxiv.org/html/2502.01958v1#S4);
that local obstruction alone does not give the exceptional pair
or its bounded-disk localization.

This upgrades the earlier local alternatives inside the open
model: even fully blocked centres which support circular germs
cannot replace all exceptional unit contacts. It does not show
that an arbitrary six-colouring can be chosen to have the
Baire property, nor does it exclude the exceptional contacts
inside that model.

## The two-colour interface need not be differentiable

Call a boundary point binary-regular if it has a local Jordan
chart: one embedded topological arc separates the chart into two
connected open sides with distinct constant labels, and both
sides accumulate on the arc. No smoothness, rectifiability or
tangent is required. Interior points are regular as before.
The exceptional set in the preceding radius-\(R>4\) conclusion
can be taken to exclude all these points. In particular the
unit-distance exceptional pair with a common original support
cannot be explained just by corners or other nonsmooth points
of locally binary Jordan interfaces.

Here is the stress proof without differentiation of the
interfaces. Orient each stress pair both ways with equal mass
and write a contact as \((p,q,\sigma,i)\), with \(i\) its label.
Let \(\rho\) be its first-endpoint marginal. Disintegrate the
positive probability measure by \(p\), obtaining conditional
probability kernels \(\nu_p\) on the remaining contact data.
The vector-balance identity gives
\[
             \int \sigma(q-p)\,d\nu_p=0
             \quad\text{for }\rho\text{-almost every }p.
\]
Use a symmetric orientation throughout; reversing the
endpoint convention would only negate this identity.

At a binary-regular point \(p\), fix a small Jordan chart in
which the two sides \(A,B\) are connected and the diameter is
less than one. If \(q\) is in the closure of the label of a
contact, then \(C(q)\) avoids that open side. The sign for a
fixed label is unique: choose any fixed point of that side in
the chart. Its distance to \(q\) is strictly above or below
one; this also holds for sufficiently close same-labelled
centres \(q_n\), and connectedness makes all points in the
chart side have that same distance sign for \(q_n\). Thus the
sign equals the side of \(C(q)\) containing the open label
in the chart.

First suppose both local labels occur with positive
conditional mass at \(p\). A contact circle avoiding \(A\)
and a contact circle avoiding \(B\) cannot cross transversely
there. Indeed the component of the first circle through \(p\)
in the small chart is a crosscut: it has distinct endpoints
on the Jordan boundary, because the small chart cannot
contain the unit circle. Its two sides separate the chart.
The other circle lies in the closure of \(A\) in the chart;
if transverse, its two local branches lie in the different
crosscut components. Open \(A\) points then occur in both,
while connectedness of \(A\) and its avoidance of the
crosscut prohibit this. Consequently any pair of incident
contacts drawn from different labels is collinear with
\(p\). Fixing one contact of each label gives a common line
for the entire conditional measure.

If just one label occurs, choose a limit unit direction \(w\)
of points of that side approaching \(p\), which exists by
compactness of the unit circle. For a near contact of this
label, the whole local side lies in the open unit disk about
\(q\), so \(w\cdot(q-p)\ge0\); for a far contact, the opposite
inequality holds. Thus every signed force
\(\sigma(q-p)\) has nonpositive scalar product with \(w\).
Conditional balance concentrates the forces on \(w^\perp\),
again a single line. No measurable choice of \(w\) is needed
for this pointwise argument after disintegration.

Now form the net signed measure on ordered geometric pairs
by forgetting the remaining data and integrating the sign.
Its conditional signed measure relative to \(\rho\) is
\(m_p(A)=\int 1_{\{q\in A\}}\sigma\,d\nu_p\). At an interior
point there are no contacts. At a binary-regular point, the
preceding argument gives at most the two possible partners
\(p+u,p-u\) on one line. Balance implies their net
coefficients are equal. These coefficients cannot be
negative: both partners would then have near contacts, and
their open unit disks are disjoint. If the same label
provided both near contacts, its nonempty open side could
not lie in both disks. For distinct labels, both connected
sides lie in the respective tangent open disks; those two
disks miss an open region in every neighbourhood of their
point of tangency \(p\). This contradicts the local dense
two-side model.

The negative part of the net measure therefore has no
regular endpoint, using symmetry for the second endpoint.
Indeed the ordered net measure has a Radon–Nikodym density with
respect to the unsigned geometric marginal of the stress, and
its conditional density at each endpoint is the corresponding
Radon–Nikodym density of the signed kernel. Taking the negative
part therefore commutes with integrating the kernels.
If nonzero, it gives an exceptional pair sharing its near
label. If the net measure is nonzero it must have a
negative part by its zero total signed mass, using the
dilation test. If the net measure is zero, the two opposite
sign marginals have a common geometric pair by compactness.
The earlier direct cancellation argument works for these
topological interfaces: when one endpoint is binary, its
two labels are uniquely assigned opposite signs, and the
other endpoint is in both supports. Its circle therefore
coincides with the binary interface locally, making the
germ smooth. Cancellation at two binary endpoints is
impossible by the equal-palette argument. A regular
cancelling partner thus supplies the same circular germ,
and its continuation now ends at a topologically exceptional
point or leads to the same full-circle contradiction.

This uses a local topological interface hypothesis only
to *remove* points from the possible exceptional set. It
makes no assertion that a proper Baire colouring is locally
binary away from any prescribed small set. In particular it
does not reduce arbitrary proper colourings to Jordan maps.

## Replacing the Jordan chart by local connectedness of the two sides

Let the six proper open labels \(A_i\) have dense union. They
may first be normalized to \(U_i=\operatorname{int}\overline{A_i}\).
The closures stay unchanged. The \(U_i\) remain disjoint:
any open overlap would meet both original dense open subsets
at the same point. Likewise if a unit translate of \(U_i\)
overlaps \(U_i\), the corresponding two translated dense open
subsets in that overlap have a common point, giving an original
unit pair. Thus the normalization is proper.

Call a boundary point **coherent** if precisely two original
supports contain it and it satisfies the following for each of
their labels \(i\): for every open ball \(W\) containing the
point, there exists a smaller open neighbourhood \(V\) of the
point such that \(U_i\cap V\) is contained in one connected
component of \(U_i\cap W\). Use also as regular all points
with just one support. This is a Borel condition: it suffices
to range over a countable rational ball basis for \(W,V\),
and the component test for each fixed pair of balls is
independent of the point. The complement consists of
points with at least three supports and points with two
supports at which at least one open side has persistent
local branching in the stated sense.

**Conclusion.** Every disk of radius \(R>4\) has a unit-distance
pair sharing an original support label, with both endpoints
in this smaller exceptional set. In this statement neither
endpoint can be regular even in the weaker coherent sense.

To prove this, note that a one-support point is in its open
normalized label. Around each coherent two-support point the
other four supports are absent in a small ball \(W\).
Within that ball the normalized sides \(U_A,U_B\) have the
common-frontier property
\[
  W\setminus U_A=W\cap\overline{U_B},\qquad
  W\setminus U_B=W\cap\overline{U_A}.
\]
Indeed their closures cover \(W\); a point outside one
closure has a neighbourhood lying in the other closure,
hence belongs to the corresponding normalized open side.

Repeat the conditional stress at the endpoints using \(U_i\).
For a contact of label \(i\) at a coherent point, all points
of \(U_i\) sufficiently close to that point are on one
strict side of the contact circle. To see this, the circle
avoids \(U_i\); join the nearby points inside \(U_i\cap W\)
using its one component from the definition. The side is
also the sign of any associated same-labelled contact
sequence: compare its nearby endpoints to a fixed point
of the component, using connectedness and properness against
each approximating centre. Thus the sign uniqueness and
the one-label conditional balance proof are unchanged.

If both local labels occur in the conditional measure, the
two corresponding contact circles cannot be transverse.
The circle avoiding \(U_B\) lies in the closure of \(U_A\)
locally by the common-frontier identity. If it crossed a
circle avoiding \(U_A\) transversely at the endpoint, it would
have arbitrarily close points strictly on both sides of the
latter. Each can be approximated by \(U_A\) points,
contradicting the one-side conclusion just proved. Thus the
forces again lie on one line. Two opposite near contacts
require the one label to lie in both disjoint tangent disks,
or both labels to occupy only their union, and are impossible
by the same argument as in the Jordan-chart proof. The net
negative measure has no coherent endpoint.

In a direct cancellation at a coherent endpoint \(p\), the
other end \(q\) lies in both local supports. Near \(p\) its
circle avoids both open labels; each side label lies entirely
on one of its geometric sides. The two labels must choose
opposite geometric sides by density. On a smaller ball, every
point strictly on either geometric side lies in the closure
of the appropriate label and therefore, by normalization,
in that open label. Thus the interface really is a smooth
circle germ. If the other endpoint is also coherent, the
same argument holds there, and the equal-palette obstruction
excludes the pair. Otherwise continue the germ around \(C(q)\).
At any putative coherent limit point of the germ both labels
are in the supports, and the same one-side and normalization
argument gives continuation. A genuine endpoint is exceptional
and shares the two supports of \(q\); the full-circle case
is still impossible from the compact semicircle bound.

This strengthens the localization within the Baire model,
rather than furnishing a Baire representative of an arbitrary
proper colouring. In particular Lebesgue measurable colour
classes alone do not give the dense open model used here.


It would suffice to convert a measurable proper six-colouring
of the graph with only rational unit displacement vectors into
a proper six-colouring of that same graph with the Baire
property. Indeed the rational directions are dense in the
unit circle, by the usual rational parametrization. The open
representatives of the Baire labels would avoid each rational
unit shift, and hence avoid every unit shift: an open overlap
with a unit translate persists for nearby displacements.
This countable-displacement graph is abstractly bipartite.
Each rational unit vector has, in a primitive Pythagorean
triple, odd denominator and numerators of opposite parity.
On each orbit of their generated subgroup, reduction of the
sum of coordinates modulo two (using a fixed orbit origin)
gives a proper abstract two-colouring. That orbit selection
does not supply Baire labels; this explains why abstract
bipartiteness is not a shortcut. This countable-direction formulation is a useful warning
about graph-wise compactness; the companion proof achieves
regularization by a different method, starting with the full
weak displacement measure.

## Why finite directional compactness does not establish Baire regularity

For a finite family of rational unit displacements, let \(M\) be
a common positive odd denominator. Such a denominator exists:
a rational unit vector in primitive integer form has an odd
hypotenuse and numerators of opposite parity. Then
\[
        (x,y)\longmapsto
        \big(\lfloor Mx\rfloor+\lfloor My\rfloor\big)\bmod 2
\]
is a proper Borel two-colouring of that finite direction graph:
a displacement \((a/M,b/M)\) changes the two floors by integers
whose sum is odd. On the other hand the graph with *all*
rational unit displacements has no Baire two-colouring, as
the open-representative argument would then give a proper
two-colouring for every unit displacement, contrary even to
the equilateral triangle. Consequently preserving the Baire
property under compactness over increasing direction families
fails for this very graph. This does not separate measurable
and Baire six-colourability.

The loss of a stable open region at two colours is quantitative
already for three displacement directions. For odd positive
\(n\ge3\), write \((2+\sqrt3)^n=X+Y\sqrt3\). Then
\(X^2-3Y^2=1\) and \(X\equiv2\bmod3\), since the \(X\)
coordinate is multiplied by \(2\) modulo \(3\) on each step.
Put \(a=(X-2)/3\), \(b=2a+1\), \(c=Y\); then
\(a^2+c^2=b^2\). The three displacements
\[
        (1,0),\qquad (-a/b,c/b),\qquad (-a/b,-c/b)
\]
are unit and sum to \((1/b,0)\). Any proper two-colouring
must change colour under each of the three shifts, hence under
their sum. Its monochromatic open disks have radius at most
\(1/(2b)\). The floor example attains this radius. Since
\(b\to\infty\), even finite direction systems have no uniform
two-colour scale of open stability.

## A terminal-arity obstruction for the six-colour regularization route

Suppose there is a weak measurable proper six-colouring, with
colour classes \(A_i\). Fix finitely many density-one points
\(x_j\) of prescribed classes \(A_{i_j}\). At scale \(r\)
write \(\eta_j=1-|A_{i_j}\cap B_r(x_j)|/(\pi r^2)\).
For any finite embedded exact unit graph, prescribe label
\(i_j\) at each of its \(m_j\) designated terminals in
\(B_{r/2}(x_j)\). If
\[
                           \sum_j m_j\eta_j<1/4 ,
\]
the finite prescribed graph is six-colourable. The
prescription may include the centres themselves if those
vertices are present. For a common displacement \(t\) in
\(B_{r/2}(0)\), each terminal of type \(j\) has forbidden
translations of area at most \(\pi r^2\eta_j\). The union
bound leaves positive area for satisfying all prescribed
labels at once. For each exact unit edge the bad translations
have measure zero: weak measurable properness gives this for
almost every direction, and local translation continuity in
\(L^1\) extends the vanishing fixed-direction pair defect to
all directions, as in
[The Euclidean plane is not five-colorable, Theorem 1.3](https://github.com/openai/math/tree/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026).
Removing those finitely many null sets leaves a proper finite
colouring of the translated pattern.

Consequently an obstruction to putting a single monochromatic
open ball at a fixed density-one point, at arbitrarily small
radii, must require unboundedly many preassigned terminals.
Indeed, if such an open-ball prescription cannot be extended
to a proper six-colouring, compactness of the full colour
assignment space provides a finite exact graph whose
terminals in that ball are forced to have the prescribed
colour and for which the constraints fail. The inequality
above gives a lower bound on the number of terminals in
every such certificate. Conversely, a uniform bound on the
terminal arity of minimal obstructions, independent of the
small radius (with the centre and label fixed), would already
force a proper six-colouring with a nonempty monochromatic
open ball. The same applies to simultaneously anchored
balls at any fixed finite density-one set. It does not, by
itself, produce a dense family of compatible balls with
fixed positive radii. No terminal-arity bound of this sort
has been established here.

If \(A_i\) has locally finite perimeter, the terminal barrier
improves at almost every point of \(A_i\). Its perimeter measure
\(P_i=|D1_{A_i}|\) is singular with respect to area, so at
area-almost every \(x\in A_i\) that is a density-one point we
also have \(P_i(B_r(x))=o(r^2)\), by measure differentiation.
For the concentric square \(Q_r\) of half-side \(r\), the
relative isoperimetric inequality in dimension two gives
\[
 |B_r(x)\setminus A_i|\le |Q_r\setminus A_i|
     \le C P_i(Q_r)^2\le C P_i(B_{2r}(x))^2=o(r^4).
\]
Here the missing phase is the smaller phase for small \(r\) by
density one; the square inequality is the standard rescaled
form, for example equation (2.2) of
[Ambrosio–Bourgain–Brezis–Figalli](https://sites.math.rutgers.edu/~brezis/PUBlications/209.pdf).
Thus \(\eta_i(r)=o(r^2)\). Any finite obstruction to a
monochromatic open ball of radius \(r/2\) at such a point
requires \(\omega(r^{-2})\) terminals as \(r\downarrow0\),
along radii admitting an obstruction. In the BV setting an
\(O(r^{-2})\) terminal-compression theorem would already
give a nonempty monochromatic open ball; neither that
compression nor a simultaneous dense family of such balls
is known here.

## Two obstructions to regularizing by safe lists or graph transport

A conull proper partial colouring can be exhausted, up to another
null set, by sigma-compact colour classes \(K_i\) using inner
regularity. Its exact safe lists
\[
   L(x)=\{i:x\notin K_i+S^1\}
\]
have membership sets of Baire class \(G_\delta\), and the union
of those membership sets contains the conull domain and is
therefore comeager. These lists alone cannot control conflict
between newly coloured points. Indeed before the exhaustion
one may remove the countable union of unit circles centred
at a fixed countable dense set \(Q\). This removes a null
set. Then for every compact piece \(K_{ij}\) of every colour,
\(K_{ij}+S^1\) is compact and disjoint from \(Q\), so is
nowhere dense. Thus *all* six labels can be simultaneously
safe on a comeager set. The calculation leaves the original
weak colouring unchanged almost everywhere.

This differs from an **open** safe region for a measured label
\(A_i\). If \(F_i\) is its essential closed support and
\(g_i=\sigma_{S^1}*1_{A_i}\), then
\[
  \{x: g_i=0\text{ almost everywhere on some neighbourhood of }x\}
   =\mathbb R^2\setminus(F_i+S^1).
\]
For the nontrivial implication, if an open ball contains a
point \(x=y-u\) with \(y\in F_i\), \(u\in S^1\), small
neighbourhoods of \(y\) and \(u\) still have their differences
inside the ball. The first has positive \(A_i\) area and the
second positive angular measure, so Fubini gives positive
integral of \(g_i\) on the ball. The converse follows directly
by Fubini from the essential support. Existence of a
category-large safe list for compact pieces therefore makes
no assertion of an open safe region.

A different proposed bridge is to pull back a measurable
colouring by a Baire-measurable graph homomorphism into its
proper domain. This cannot improve category regularity, even
without requiring the map to be equivariant.

**Rigidity statement.** Suppose \(D_0\subset S^1\) is countable,
symmetric and dense, and \(H\) is the additive subgroup it
generates. Let \(X\subset\mathbb R^2\) be comeager, and suppose
\(F:X\to\mathbb R^2\) is Baire-measurable and preserves unit
distance for displacements in \(D_0\) between points of \(X\).
Then \(F\) agrees with an ordinary Euclidean isometry on a
comeager subset of \(X\).

First choose a comeager subset on which \(F\) is continuous
in the relative topology, using open representatives of the
preimages of a countable target basis. Intersect all its
translates by \(H\) to get an invariant comeager set \(C\).
For \(x,y\in C\) at unit distance, approximate \(y-x\) by
directions in \(D_0\); the translated points \(x+u_n\in C\)
converge to \(y\), giving \(|F(x)-F(y)|=1\). Now fix \(x,y\in C\)
at any positive rational distance. Use
[Tyszka's finite Beckman–Quarles witness](https://arxiv.org/abs/math/0008135)
for \(x,y\) in the real Euclidean plane. The finite witness
can be translated into \(C\) by arbitrarily small common
translations: the intersection of finitely many translates
of \(C\) is comeager. The restriction of \(F\) to each
translated witness preserves its unit distances, hence also
the endpoint distance. Relative continuity recovers that
distance at the original endpoints. Finally every pair in \(C\)
is a limit of pairs in \(C\) at rational distance: choose a
nearby vector \(v\) of rational length and a nearby point
in \(C\cap(C-v)\). Thus \(F|_C\) preserves every distance.
It extends uniquely by continuity to an isometric embedding
of the plane in the plane, which is an affine Euclidean
isometry and is surjective.

In particular there is no such map into a meager proper domain,
even if that domain is conull. A conull proper partial
colouring can always be restricted to such a domain, by
intersecting with a meager conull set. More generally if \(c\)
is a total colouring and \(c\circ F\) has the Baire property
on \(X\), then \(c\) itself does: on \(C\), this pullback is
just an isometric copy of \(c\), and a modification on a
meager set cannot change the Baire property. This rules out
regularization by Baire graph transport, not regularization
by changing the colours themselves.


There is an analogous almost-everywhere rigidity for a Lebesgue
measurable map which preserves each direction in \(D_0\) at
almost every starting point, but it does not give the category
conclusion. Replace relative continuity by approximate
continuity at a conull set of points. If \(x,y\) in this set
are at unit distance, choose unit displacements
\(u_n\in D_0\) with \(u_n\to y-x\) close enough that two small
balls around \(x\) and \(y-u_n\) overlap in a fixed positive
fraction of their area. In that overlap discard the small
bad subsets for the two approximate continuities and the
null set where the \(u_n\) edge is not preserved. The remaining
edges have images approaching \(F(x),F(y)\), giving the exact
unit distance at the limiting pair. In the finite witness
step, choose small translations avoiding the null sets for
all vertices and the two small bad sets for approximate
continuity at the endpoints. Rational distance is forced as
before. The two-overlapping-balls argument now with vectors
of rational length forces all distances. Thus the measurable
map is an isometry almost everywhere. Unlike in the Baire
statement, this need not prevent its image from being meager:
on an \(H\)-invariant conull meager set one can take the
identity, and translate each remaining \(H\)-orbit into
that set by a chosen shift. Such a modification on a null
set is Lebesgue measurable and preserves the rational
direction edges, but the Baire statement proves that it
cannot be Baire-measurable.

**Exact counterexample for the angular safety criterion.**
A proper measurable colour class can have essential support
equal to the entire plane. To construct one, fix a countable
dense set \(Q\), enumerate a basis of open balls of diameter
less than one, and at step \(n\) put a positive-area compact
set \(K_n\) in the \(n\)-th ball. Require \(K_n\) to avoid all
unit circles centred in \(Q\), and all earlier sets
\(K_j+S^1\). The earlier sets are finitely many compact
nowhere dense sets (each misses \(Q\)), so they leave an open
subball. Deleting the circles centred in \(Q\) is a null
deletion, and inner regularity gives \(K_n\) of positive area
in the remaining subball. The union of the \(K_n\) is proper:
a within-piece distance is less than one, and cross-piece
unit distances were prohibited at the later step. It has
positive area in every open ball. Thus its angle-average
\(g\) vanishes almost everywhere on the class, but by the
essential-support identity it cannot vanish almost everywhere
on *any* open ball. This example uses an actual unit-circle
convolution of a proper measurable label, not just an
arbitrary function of similar Sobolev regularity.

The same construction gives a proper, conull, countable
colouring in which *every* label has full essential support.
All compact pieces in the construction avoid the fixed null
union of circles, and hence are nowhere dense themselves.
Interleave two types of finite steps. For coverage, visit
each basis ball infinitely often, introduce a fresh label,
and assign a compact subset of at least half of the
unassigned area in that ball (still avoiding the fixed null
set). For density, schedule every pair of an already
introduced label and a basis ball. Add a positive-area
compact piece inside that ball, avoiding the finitely many
pieces previously assigned to any label and all the earlier
Minkowski sums of pieces of the *same* label. They are all
nowhere dense, so a subball remains. Each piece has diameter
less than one, and the same-label cross constraints are
preserved. Residual area in each basis ball tends to zero
on coverage visits; each label acquires positive area in
every basis ball on density visits. This example does not
give a finite-colour counterexample: the coverage steps use
unboundedly many fresh labels. Any positive argument using
angular safety for six colours must use interactions between
the finitely many labels, not just the good behaviour of an
individual proper class or countably many such classes.

## A finite safe-list trap and the two-label incidence bound

For every \(\delta>0\) there is a proper partial colouring by
six compact sets such that every label's safe set is dense
open, yet the total area in a fixed small ball \(B\) on which
*any* of the six labels is safe is less than \(\delta\).
Take \(B=B_\epsilon(0)\) with small fixed \(\epsilon>0\),
choose six equally spaced \(u_i\in S^1\), and put disjoint
balls \(\Omega_i=B_{3\epsilon}(u_i)\) around them. They have
diameter less than one. In each \(\Omega_i\) take a compact
\(K_i\) avoiding all unit circles centred at the fixed
countable dense \(Q\), with
\(|\Omega_i\setminus K_i|<\delta/6\). This is possible by
null deletion and inner regularity. Each of the six partial
labels is independent, and \(K_i+S^1\) is closed nowhere
dense as before. Nevertheless choose a nonempty small
angular interval \(I_i\) around \(u_i\) with
\(B+I_i\subset\Omega_i\). For every centre in \(B\) where
label \(i\) is safe, the entire shifted arc misses \(K_i\).
Integrating over centres and this arc gives
\[
   |\{x\in B:x\notin K_i+S^1\}|\,\sigma(I_i)
   \le\int_{I_i}|(B+u)\cap(\Omega_i\setminus K_i)|\,d\sigma(u)
   \le |\Omega_i\setminus K_i|\,\sigma(I_i).
\]
Sum over \(i\). In particular, with \(\delta<|B|\),
the six compact pieces cannot extend to a proper six-colour
assignment on a conull set. This shows why open density of
the safe lists at each finite stage does not prove measure
exhaustion by greedy addition; the additional invariant would
have to protect extendability with the same six labels.

There is a simultaneous positive-incidence statement for
**two** measured labels. If \(A_i,A_j\) both have full
essential support and \(g_i,g_j\) are their circle averages,
then
\[
                         \int_B g_i(x)g_j(x)\,dx>0
\]
for every open ball \(B\). At a point \(x_0\in B\), choose two
directions with nonparallel tangents to \(S^1\). The map
\((x,\theta,\phi)\mapsto(x+u_\theta,x+u_\phi)\) is a local
diffeomorphism at the three chosen parameters: the two
tangent directions are independent, so the only variation
with both output vectors fixed is zero. Restrict to a small
chart within \(B\) times the two angle intervals. Its image
contains a product of neighbourhoods of the two output
points. The two labels each have positive area in their
respective neighbourhood. Applying the change of variables
to this product gives the claim. This does not establish
positivity for a product of all six circle averages.
An exact weak six-colouring has that sixfold product zero
almost everywhere, because the actual label at each centre
of a unit circle has vanishing circular average there. Thus
the missing step is genuinely a multi-label incidence bound,
not merely positivity of one or two of the averages.

The Sobolev regularity of the averages cannot by itself
supply that step. At the level of abstract functions, even
three nonnegative functions can lie in every local \(H^s\),
\(0<s<1\), sum to one, have product zero almost everywhere,
and each have full essential support. For completeness,
construct a scalar \(h\) with values in \([0,1]\) by
enumerating the pairs of basis balls and three target
values in \([0,1]\). For each pair, overwrite the preceding
smooth function with the target value on a tiny concentric
ball using a smooth cutoff on a slightly larger ball
contained in the basis ball. Make the area of each new
support so small that the sum of later support areas is
less than half the area of every previously overwritten
inner ball. The \(L^2\) cost of each perturbation is
\(O(r)\); its \(H^1\) cost stays bounded as the support
radius \(r\) tends to zero, with the earlier smooth
function fixed. Interpolation allows the costs to be
summable in any prescribed finite collection of \(H^s\),
\(s<1\), and a diagonal choice makes the limit belong to
every such \(H^s\). The sum of areas is finite, so the
limit is pointwise stabilized almost everywhere. Every
target value survives on positive area in every basis ball.
Compose \(h\) with a Lipschitz path in the boundary of the
two-simplex taking the three target values to its three
vertices. The three coordinates have the claims, by the
fractional difference-quotient characterization. This
abstract model is not a circle convolution of a proper
three-colouring; it isolates which additional structure a
six-colour incidence argument must use.
