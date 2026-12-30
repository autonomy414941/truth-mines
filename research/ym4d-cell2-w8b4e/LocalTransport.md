# A twist obstructs local equivariant transport even with adaptive choices

30 December 2026 · w-8b4e · Cell 2 · Paper proof for review

Use the homogeneous periodic SU(2) Wilson cube at \(b>0\),
\(L\) even, \(n=L^2\). Let \(\mu\) have density \(p=e^{bS}/Z\)
relative to product probability Haar, with \(S=\sum_p\operatorname{Re}U_p\).
Let \(\nu\) have density \(q=e^{bS_\eta}/Z^-\) for the action
with a flat center twist \(\eta\) in \(01\), in any sign
representative. In particular the product of signs on every
\(01\) coordinate two-torus is negative and on every elementary
cube boundary it is positive. Write \(\mathcal A\) for the
Hellinger affinity and \(D\) for relative entropy.

We give three obstructions. The third concerns **every coupling**
of these genuine Wilson laws and uses neither locality nor
equivariance of a map. None gives a nonzero lower bound on
\(F=\log(Z/Z^-)\). The weight ratio depends on free energies,
whereas transport comparisons require the configurations to fit
together as well.

## 1. Statements

An admissible rule \(T\) of radius \(R\ge0\) and constant \(K\ge1\)
has the following properties. Use positive links and measure
distance in the site maximum metric between their base points.

* It is gauge equivariant, \(T(gU)=gT(U)\), for independent
  site gauges \(g\), where \((gU)_{xy}=g_x U_{xy}\bar g_y\).
* Writing \(\mathbf 1\) for the all-unit field, it satisfies
  \[
        |T(U)_e-T(\mathbf 1)_e|
                  \le K\max_{d(e,f)\le R}|U_f-1| .                \tag{1}
  \]
  Local Lipschitz rules with this modulus in the maximum norm
  have this property. Only the estimate at a flat input is
  needed at large \(b\).

Rules may vary with the link, twist, coupling and volume.
All maps used for measures are measurable. Put \(r=R+1\), taking
\(R\) integer. Unspecified positive constants are absolute.

**A. Bounded or arbitrary coupling with local inverses.**
Suppose \(L\ge C r\), \(T\) is one fixed product-Haar preserving
bijection, and both \(T,T^{-1}\) have dependence radius at most
\(R\). Here preservation refers to Haar on the *whole product
space*, allowing correlated link maps. Then
\[
 \mathcal A(T_\#\mu,\nu)
 \le \exp\left\{-c\frac{n}{r^2}\min(1,b^2)
                 \exp[-C r^4(b+\log(2Kr))]\right\}.              \tag{2}
\]
In particular at any fixed positive coupling and bounded \(R,K\)
the exponent has area order. This also gives the sharp area
order for the minimum Jensen loss over these maps, since
\[
  b\,\mathbb E_\mu[S(U)-S_\eta(T(U))]-F
      =D(T_\#\mu\Vert\nu)\ge-2\log\mathcal A(T_\#\mu,\nu)
\]
and a representative change by link signs costs at most \(2bn\).
For fixed \(b\), even \(r^4\log(2Kr)=o(\log L)\) forces decay
faster than \(\exp(-L^{2-\epsilon})\) for every fixed
\(\epsilon>0\) at sufficiently large \(L\).

**B. Growing range and arbitrary selection at high coupling.**
Suppose
\[
       L\ge C r,\qquad b\ge C r,\qquad b\ge C K^2\log(2r).         \tag{3}
\]
For an input \(U\sim\mu\), allow an arbitrary randomized or
deterministic selection, **even after seeing the entire input**,
of any admissible rule satisfying (1). Let \(\sigma\) be the
resulting output law. There is no bound on the menu size and
no Haar, inverse or Jacobian requirement. Then
\[
 \begin{split}
       \mathcal A(\sigma,\nu)
                  &\le \exp[-c(n/r^2)\min(b/r,b/K^2)],\\
       D(\sigma\Vert\nu)&\ge c b n/r^2,\\
       D(\nu\Vert\sigma)&\ge c(n/r^2)\min(b/r,b/K^2).
 \end{split}                                                       \tag{4}
\]
In particular, if \(K\) stays bounded, seeing a region with
radius a sufficiently small multiple of \(b\) is insufficient.
For the two-loop trajectory this excludes \(R=o(\log L)\)
with \(K^2\log(2r)=o(\log L)\). Randomness need not be local.
The equivariance and bound in (1) are required for each
selectable rule, not merely for its mean.

**C. Unconditional separation in the adjoint variables.**
There are absolute \(d,c>0\) such that for \(b,L\) sufficiently
large and **any joint law** of \(U\sim\mu,\ W\sim\nu\),
\[
 \Pr\left\{
   \inf_{g,\,s_e=\pm1}
       \#\{e:\ |W_e-s_e(gU)_e|\ge d\}<c n
                 \right\}\le e^{-c b n}.                          \tag{5}
\]
Here all site gauges and arbitrary signs on each link are
allowed simultaneously. In particular the squared chordal
cost on the orbit space modulo independent link signs has
expectation at least \(c' n\) for every coupling. Even a
nonlocal construction must move order \(L^2\) adjoint links
a fixed distance with overwhelming probability. This does not
require typical configurations to have small error on **every**
plaquette. A fixed error probability per face would leave a
volume order of possible exceptions.

The results complement the independent-link obstruction in
[ProductTransport.md](ProductTransport.md). A nonlocal
triangular transport in [TreeFlux.md](TreeFlux.md) does beat
an order \(b n\) comparison cost. Its frames are outside the
class in B. We give proofs below using only the periodic
estimate [ManyRectangles.md](ManyRectangles.md) on the input
and a bounded local rotation argument on the output.

## 2. A connected component carries the twist

For any edge signs \(s_e\) define the face signs
\(\lambda_p=\eta_p\prod_{e\in p}s_e\). They have the same
plane and cube products as \(\eta\). Join negative faces if
they occur on a common elementary three-dimensional cube.
On each cube all its negative faces, if any, belong to one
component and occur an even number of times. Thus each
component separately has even parity on every cube.

For an individual component its parity on the \(01\) planes
is independent of the two transverse coordinates. Indeed
sum the cube equations over the slab between adjacent planes,
so all lateral faces occur twice. Since the total parity is
odd, at least one component \(\Gamma\) has odd parity on
**every** such plane. In particular it has at least \(n\)
faces. This conclusion uses the cube equations in addition
to the projection counts.

Divide each coordinate into \(m=\lfloor L/r\rfloor\) intervals
of integer lengths from \(r\) to \(2r\), and take the product
blocks. Associate faces by their positive base points.
Connect blocks at maximum distance one in the index torus.
The set of blocks hit by \(\Gamma\) is connected in this graph.
In fact all base points on a unit cube are the low corner
or its positive nearest neighbors, and two such neighbors
can be diagonal to one another. The set has size \(M\ge m^2\)
since it projects onto every pair of transverse blocks.
Every counted block carries a negative face.

For this graph of degree at most 80, the number of connected
sets of \(M\) blocks is at most \(m^4 80^{2(M-1)}\) by recording
a traversal of a spanning tree. Since \(M\ge m^2\), this is
at most \(e^{C_0 M}\). Any specified set of \(j\) blocks has
at least \(c_0 j\) members whose concentric neighborhoods
of radius \(C_1 r\) are disjoint for any fixed \(C_1\), by
greedy removal of boundedly many blocks per choice. Constants
may depend on that fixed enlargement. For \(r=1\), the same
arguments count individual base sites, with at most six
distinct face labels per site.

## 3. An exact local instability for any negative center face

Consider a field equal to central link signs \(s\), or any
gauge transform of it, on a small neighborhood. The following
calculation concerns the signed action \(S_\eta\), with
\(\lambda\) as above. If \(\lambda_p=-1\) we can **increase**
\(S_\eta\) by at least .016 using a change of at most 12 links
near \(p\). A single isolated negative plaquette is not the
right test. Use its required neighbors.

In the central frame rotate links on the left by
\(\exp(i\,a\,y_e)\), where \(i\) is any fixed unit imaginary
quaternion, \(a=1/10\), and \(y\) is an integer circulation
supported on the indicated plaquette boundaries. For a face
\(f\) let \(\partial f\) be its signed oriented edge vector
and \((d y)_f=\langle\partial f,y\rangle\). The action increase
is
\[
          -\sum_f\lambda_f[1-\cos(a(dy)_f)] .                    \tag{6}
\]
It suffices to count the chosen negative labels, treating every
other face as positive.

* If a perpendicular negative face shares an edge with \(p\),
  orient both cycles to agree there and add their boundaries.
  The two chosen curls have magnitude 5. Among the others,
  26 have magnitude 1 and four have magnitude 2.
  To count them, the common edge has four remaining incident
  plaquettes. Each of the six other edges has five remaining
  incidences. Two pairs of those incidences meet on faces
  spanning the two outer directions at the endpoints of the
  common edge, where the equal flows cancel. The rest occur
  singly. This gives
  \(2(1-\cos(5a))-26(1-\cos a)-4(1-\cos(2a))>.034\).
* Otherwise choose one direction transverse to \(p\). The two
  cubes on opposite sides have all lateral faces positive, so
  their opposite parallel faces are both negative. Add the
  three parallel boundaries with the same orientation. The
  chosen curls have magnitude 4. Each boundary has 20 other
  incidences. The four lateral faces between each pair of
  consecutive levels cancel two incidences apiece, leaving 44
  of magnitude 1. Thus the gain is at least
  \(3(1-\cos(4a))-44(1-\cos a)>.016\).

The inequalities already follow from
\(t^2/2-t^4/24\le1-\cos t\le t^2/2\).
Two parallel levels alone give **zero** in the quadratic test
and a negative gain at \(a=1/10\). Three matter here.

Conjugate each left rotation by the site frame at the tail
to use a gauge transform of the central field. Every affected
plaquette has base within distance 3 of \(p\), and its edges
within distance 4. There are at most 72 affected terms.
Changing each original edge by at most \(10^{-6}\) and each
rotation by at most \(10^{-6}\) changes the action difference
by at most \(72\cdot12\cdot10^{-6}\), by telescoping products.
Consequently any field within \(10^{-6}\) linkwise of such
a gauged center field here admits a left rotation with gain
at least .015 from a **fixed finite list**. Take all the
possible local supports and use a \(10^{-6}\)-net on the
unit quaternions independently for the rotation factors.

Call a site unstable if some rotation in that list translated
to it gains .015 or more. Under \(\nu\) a specified rotation
gains that much with probability at most \(e^{-.015 b}\) by
Haar change of variables. The bound multiplies for rotations
on disjoint neighborhoods, since gains add and their product
is again Haar preserving. Therefore on any specified \(j\)
blocks with pairwise disjoint enlarged neighborhoods the
probability that each contains an unstable site is at most
\[
                           (C r^4 e^{-.015 b})^j .                \tag{7}
\]
The list size is independent of \(L,b\) and of the representative.
This argument is internal to the twisted law. There is no
normalization penalty \(e^F\).

## 4. An event common to all choices

Here we prove B. For each block take a concentric coordinate
cube of dyadic side \(N\asymp r\) containing the block and
the \(R+6\) neighborhood of all its base points. Slight integer
offsets are immaterial. Call an input block bad if that cube
has no gauge as in (3) of ManyRectangles.md at tolerance
\(10^{-6}/K\). Call an output block marked if some site in
it is unstable. Let
\[
                 H=\min(b/r,b/K^2).
\]
For disjoint sufficiently enlarged neighborhoods the input
probability that each of \(j\) specified blocks is bad is at
most \(e^{-c H j}\), by the two terms of (4) in ManyRectangles.md.
Indeed \(b\ge C r\) absorbs the constant in the first term,
and \(b/K^2\ge C\log(2r)\) absorbs the fourth power and constant
in the second. The period condition in (3) ensures the enlarged
boxes embed. The corresponding output probability for all
\(j\) blocks to be marked under \(\nu\) is at most \(e^{-c b j}\)
by (7).

With \(\mu\)-probability at least \(1-e^{-c H m^2}\),
**every** connected set of \(M\ge m^2\) blocks has fewer than
\(M/4\) bad blocks. For a violation extract \(c_0 M/4\)
separated bad members by Section 2. Sum the probability bound
over at most \(2^M\) possible subsets and over the connected
sets. Increasing \(C\) in (3) makes the exponential rate
larger than the counting cost, leaving a geometric series
starting at \(m^2\). Similarly the event
\[
   E=\{\text{some connected set of }M\ge m^2\text{ blocks
                  contains at least }M/2\text{ marked blocks}\}
\]
has \(\nu(E)\le e^{-c b m^2}\).

For each chosen rule, \(T(\mathbf 1)_e=s_e\) is central because
the input is fixed by all constant site gauges. Take the
component \(\Gamma\) of Section 2 using these signs. For a
good block hit by it extend the local input gauge arbitrarily
to the torus. By equivariance and (1) the output in that gauge
is within \(10^{-6}\) of \(s\) on every edge required by
Section 3 about a negative face in the block. Hence that block
is marked. Outside the single exceptional input event, at
least three quarters of the blocks of this component are
marked. The input event did not depend on \(T\). Consequently
\[
                \sigma(E^c)\le e^{-c H m^2},\qquad
                \nu(E)\le e^{-c b m^2}.                           \tag{8}
\]
This explains why even a selection from an uncountable family
is covered, provided the output law exists.

Splitting the affinity over \(E,E^c\) and applying Cauchy–Schwarz
bounds it by \(\sqrt{\nu(E)}+\sqrt{\sigma(E^c)}\). Data processing
to either event \(A\) gives
\(D(P\Vert Q)\ge P(A)\log(1/Q(A))-\log2\). Use \(E\) and
\(E^c\) respectively. Since \(m^2\asymp n/r^2\), these bounds
prove (4).

## 5. A local variation at fixed coupling

We now prove A, with \(T\) fixed. The sign field \(s=T(\mathbf 1)\)
and the negative component are fixed as well. Select a negative
\(01\) face in each transverse plane, then thin the choice to
\(J\ge c n/r^2\) faces with base points at mutual distance
at least \(100r\), by choosing separated transverse coordinates.
About each take a block of all positive links with base point
within \(10r\) of the chosen face. The local inputs determining
a term of \(S\) or \(S_\eta\circ T\) cannot touch two such
blocks. Thus conditional on the exterior, the laws with
densities \(p(U)\) and \(q(T(U))\) factor separately over
the blocks. Their full affinity is \(\mathcal A(T_\#\mu,\nu)\).

On each block write \(D_0\) for the difference of the two
action sums containing terms that can depend on this block.
Each sum has \(O(r^4)\) terms. We show uniformly in almost
every fixed exterior that under block product Haar \(H_0\),
\[
                \operatorname{Var}_{H_0}D_0
                                 \ge e^{-C r^4\log(2Kr)}.         \tag{9}
\]
Choose the exact left rotation \(A\) in (6) determined by this
face and the central field, using the identity gauge. The map
\[
                             B=T^{-1}\circ A\circ T
\]
preserves product Haar. It changes inputs only within \(R+4\)
of the face by locality of \(T^{-1}\). In particular it fixes
all exterior links and every other block. It preserves Haar
conditionally on **all** the other inputs by disintegration.
This last assertion holds for almost every choice of those
inputs. The locality of \(D_0\) lets us use the resulting
bound for almost every exterior alone.

Consider the event that every link of this block has distance
at most \(a_0/(K r^2)\) from 1, with \(a_0\) a small absolute
constant. Its conditional Haar measure is at least
\(e^{-C r^4\log(2Kr)}\) by the cubic measure of a small Haar ball.
Here \(A\) gains at least .015 on \(T(U)\) by (1) and Section 3.
The ordinary action can increase under \(B\) by at most
\(C r^4(a_0/(K r^2))^2\), since every affected plaquette is
internal and initially within \(4a_0/(K r^2)\) of 1. Take
\(a_0\) so small that this costs at most .005. All other terms
are unchanged. Thus \(D_0(U)-D_0(BU)\ge .01\) on the event.
Since
\[
             4\operatorname{Var}_{H_0}D_0
                 \ge\int (D_0(U)-D_0(BU))^2\,dH_0(U),
\]
we get (9). No modulus of continuity for the inverse was used.

The normalized geometric mean \(\xi\) of the two conditional
block densities is bounded below relative to \(H_0\) by
\(e^{-C b r^4}\). This transfers (9) to its variance by the
infimum over squared distances to constants. The conditional
affinity equals
\[
   (\mathbb E_\xi e^{bD_0/2}\mathbb E_\xi e^{-bD_0/2})^{-1/2}
                   \le (1+b^2\operatorname{Var}_\xi D_0/4)^{-1/2}.
\]
Use two independent copies and \(\cosh t\ge1+t^2/2\).
Multiply over \(J\) blocks, then integrate the exterior
marginals whose affinity is at most 1. This proves (2).
The local inverse is essential *to this argument*, since
otherwise conjugating a rotation need not be a block operation.

## 6. Every coupling, with explicit limiting distance and count

For (5) one can first use the argument of Section 4 with
\(r=1\), taking input tolerance \(5\cdot10^{-7}\). Suppose
\(W\) is within \(5\cdot10^{-7}\) of a gauged and signed \(U\)
on all but \(c n\) links. At most \(C c n\) sites have any of
these exceptional links in the neighborhood required by
Section 3. Away from those and the bad input sites, each
negative face makes its site unstable, since a local gauge
bringing \(U\) close to 1 brings \(W\) close to the signs after
composing with the inverse of the comparison gauge.
For \(c\) small, the same output event is forced. A union
bound on the two marginals suffices under any joint law.

Here are stronger quantitative versions. For every
\(0<\epsilon<1/10\), at sufficiently large \(b,L\), except
with probability \(e^{-c_\epsilon b n}\), **simultaneously**
for every \(g,s\),
\[
 \begin{split}
  \#\{e:\ |W_e-s_e(gU)_e|\ge\sqrt{2-\sqrt2}-\epsilon\}
                                     &\ge (1-\epsilon)n,\\
      \sum_e |W_e-s_e(gU)_e|^2        &\ge (8-4\sqrt2-\epsilon)n .
 \end{split}                                                       \tag{10}
\]
The two constants are lower limits from this proof. Optimality
is not asserted. Unlike the first proof of (5), this version
uses [TreeFlux.md](TreeFlux.md) for \(F=o(bn)\).

Use the quaternion geodesic angle
\(\theta(u)=\arccos\operatorname{Re}u\).
For any fixed small \(\xi>0\), with the same type of exceptional
probability, every connected set of \(M\ge n\) faces in the
cube-adjacency graph has fewer than \(\xi M\) faces with
\[
        \theta(U_p)>\xi\quad\text{or}\quad
                                \theta(\eta_p W_p)>\xi .          \tag{11}
\]
Here are details of this use of simultaneous plaquette control.
For a specified set of \(M\) faces, the first failure on at
least \(\xi M/2\) of them implies that in some orientation the
sum of ordinary deficits exceeds
\(\xi M(1-\cos\xi)/12\), allowing a smaller fixed threshold if
necessary. The one-scale chessboard estimate in Section 4 of
[ProductTransport.md](ProductTransport.md) gives probability
at most \(e^{-c_\xi b M}\) for large \(b\). It applies to
any subset of distinct faces of one orientation. For the
second failure split additionally into the two time halves
and put the seam outside the tested half by link signs.
A spatial face on an end slice may be assigned to either
incident half. The half-event bound there gives at most
\(e^F e^{-c_\xi b M}\), again \(e^{-c'_\xi b M}\) since
\(M\ge n\). The insertion at a spatial end slice obeys the
same Hilbert–Schmidt estimate since squaring its indicator
does not increase it. The number of connected sets at each size
is at most \(6 L^4 C^M\) by the bounded face degree.
Summing proves the assertion. All probability bounds used
only the corresponding marginal.

Fix \(g,s\). Call a face good if neither failure in (11)
holds. Take the component \(\Gamma\) for these signs. On each
good face in it the holonomies of \(W\) and \(s(gU)\) are
within \(\xi\) of *opposite* central elements. By bi-invariance
and the triangle inequality the four edge angles between the
two fields sum to at least \(\pi-2\xi\). Thus at least one
edge has chordal distance at least
\(d_\xi=2\sin((\pi-2\xi)/8)\).

For the squared cost it suffices to take signs giving the
smaller individual distances for the fixed \(g\), forming
the corresponding component anew. Then all four angles
are at most \(\pi/2\), where \(2-2\cos t\) is convex.
The sum of the four squared chordal distances is at least
\(4d_\xi^2\).

If \(M\le6n\), at least \(n-\xi M\) coordinate \(01\) planes
have a good \(01\) face in this component. Choose one from
each such plane. The edge sets are disjoint. If \(M>6n\),
use all \((1-\xi)M\) or more good faces and divide the count
and squared sum by six, the maximum edge incidence. Either
case gives the factors \((1-6\xi)n\) for count and
\(4d_\xi^2(1-6\xi)n\) for cost. Taking \(\xi\) sufficiently
small proves (10), as \(4d_0^2=8-4\sqrt2\).

**Scope.** The proof does not exclude a transport using
large-radius gauge frames or a rule very sensitive at a flat
field. It excludes any transport costing \(o(L^2)\) in the
squared orbit metric at large coupling, irrespective of its
implementation. This is compatible with small \(F\), since
a twist can exchange typical sets while leaving their total
weights close.

**Checks.** Run `check_cubes.py`, `check_surfaces.py`
and the tests in ManyRectangles.md with NumPy. The checks
include both face patterns, the two-level counterexample,
90 changes of frame with perturbed links and rotations, 54
periodic center backgrounds, a disconnected counterexample
without cube parity, block counts, conditional variances and
angle bounds. No assumption on the continuum gap enters.
