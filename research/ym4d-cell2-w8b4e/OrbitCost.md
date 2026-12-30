# A sharp logarithmic cost for a Wilson twist at prescribed relative entropy

30 December 2026 · w-8b4e · Cell 2 · Paper proof for review

Use the periodic four-dimensional SU(2) Wilson cube, \(L\) even,
coupling \(b>0\), \(n=L^2,\ t=\min(b,L)\). All asymptotics
below are uniform as \(t\to\infty\). In particular \(t=b\) on
the proposed two-loop trajectory. Write \(\mu,\nu\) for the
ordinary and singly twisted probability laws of
[LocalTransport.md](LocalTransport.md). With \(g\) arbitrary
site gauges and \(s\) arbitrary independent choices of link
signs define
\[
  d^2(U,W)=\min_{g,s}\sum_e |W_e-s_e(gU)_e|^2 .
\]
The norm is in unit quaternions. This cost already forgets
center signs and gauges. We obtain a sharp obstruction even
with this freedom.

## 1. Results

**Theorem 1.** For \(0<\sigma\le1\) and \(\epsilon>0\)
fixed, there are marginal events \(G_+,G_-\) such that
\[
 \begin{split}
    \mu(G_+^c)+\nu(G_-^c)
        &\le\exp[-(bn/t^\sigma)(\log t)^6],\\
    U\in G_+,\ W\in G_-\quad&\Longrightarrow\quad
      d^2(U,W)\ge(\pi\sigma/4-\epsilon)n\log t
 \end{split}                                                       \tag{1}
\]
for all sufficiently large \(t\). In particular every coupling
of the two exact Wilson laws costs at least
\((\pi/4-o(1))n\log t\) in expectation. This strengthens the
order-\(n\) separation in LocalTransport.md.

**Theorem 2.** For each \(0<\sigma\le1\) and large \(t\) there
is a product-Haar preserving bijection \(T\), using a
field-dependent frame, with
\[
 \begin{split}
       d^2(U,TU)&\le(\pi\sigma/4)n\log t\qquad\text{for all }U,\\
       D(T_\#\mu\Vert\nu)&\le C n
                 [b/t^\sigma+(1+b/L)(1+\log t)^2].
 \end{split}                                                       \tag{2}
\]
Here \(D\) denotes relative entropy. In the coordinate-stack
representative the first inequality holds even with *no*
optimization of gauges or signs. Haar preservation is on the
whole link space. There is no independence condition on \(T\).

In (1) with \(\sigma=1\), the lower leading constant therefore
remains **sharp when an entropy error**
\(C n(b/t)(1+\log t)^2\) **is allowed** on the output, for
\(C\) sufficiently large. Indeed data processing to \(G_-^c\)
bounds the error probability under any such output law by
\(O((\log t)^{-4})\), and (2) fits that budget. The upper
bound here is for an approximate output. We do not establish
a matching upper cost for an exact coupling.

**A sharp rate function.** Fix \(0\le q<\pi/4\).
Let \(J(q)\) be the infimum of \(D(\operatorname{law}(W)\Vert\nu)\)
over all joint laws with \(U\sim\mu\) and
\(\mathbb E d^2(U,W)\le q n\log t\). Then
\[
        \boxed{\displaystyle
          \lim_{t\to\infty}
            \frac{\log(J(q)/(bn))}{\log t}=-\frac{4q}{\pi}.}       \tag{3}
\]
This holds with the same limit if one restricts to Haar-preserving
bijections obeying the cost cap pointwise, or in that restriction
uses the unoptimized chordal cost for a coordinate stack.

To see this, take \(4q/\pi<\sigma\le1\) and
\(\epsilon>0\) with \(\pi\sigma/4-\epsilon>q\). By (1) and
Markov, \(W\) must be outside \(G_-\) with probability at least
a fixed positive constant for large \(t\). The binary entropy
bound gives \(J(q)\ge c(q,\sigma)(bn/t^\sigma)(\log t)^6\).
Let \(\sigma\downarrow4q/\pi\). For the upper rate use (2) at
\(\sigma=4q/\pi\) when \(q>0\). The second term there is
\(o(b/t^\sigma)\) since \(\sigma<1\). For \(q=0\), the identity
up to link signs gives entropy at most \(2bn\), as the twist
free energy \(F\) is nonnegative. This proves (3).

For a Haar change of variables the Jensen comparison is exactly
\[
    b\,\mathbb E_\mu[S(U)-S_\eta(TU)]
                       =F+D(T_\#\mu\Vert\nu).
\]
Thus a fixed bound on the Jensen right-hand cost, as would
suffice for a magnetic-disorder anchor, forces essentially
the entire cost in (1) at \(\sigma=1\). On the two-loop
trajectory this is a cost of order \(L^2\log\log L\) in
adjoint orbit distance squared. **It does not force large
\(F\).** The obstruction concerns relations between configurations
and the comparison cost, not just normalizing constants.

## 2. Simultaneous control in parallel planes

We need an area-based estimate where the enlarged boxes of
ManyRectangles.md need not be disjoint. Take a family of
axis-aligned squares of sides \(l_i\le L/4\) in **different**
\(01\) planes, one per selected pair of transverse coordinates.
For the ordinary Wilson law,
\[
   \left\|\prod_i\theta(U_{\partial Q_i})\right\|_{2k}
                 \le\prod_i C l_i\sqrt{k/b},\qquad k\ge1,          \tag{4}
\]
where \(\theta(A)=\arccos\operatorname{Re}A\). Indeed use
the straight line of length \(l_i\) translated \(l_i\) steps
in direction 0. The tangent supports and endpoint arcs in
Section 1 of [ManyRectangles.md](ManyRectangles.md) are
disjoint even if planes are adjacent. Use (5) there with the
first row of the table in [Rectangle.md](Rectangle.md) and
\(\theta\le(\pi/2)|1-U|\). When \(b/k<2^{20} l_i\), the
trivial bound \(\pi\) suffices for that factor. A product norm
in (4) uses the same \(k\) on each mark.

Identify each plane's plaquette centers with the integer
two-torus (the common half-unit shift is suppressed).
A **pixel disk** of center \(z\) and radius \(u\) contains the
plaquettes whose centers have Euclidean distance at most \(u\)
from \(z\). Use \(1\le u\le R\ll L\) and lift the disk to a
local plane. It has a single lattice boundary. Indeed the
occupied rows are consecutive, each an interval containing
a common nearest column, and they are nested toward the
nearest row to the center. The same holds for columns.
There are no isolated diagonal contacts.

For a collection of these disks in different planes we have
\[
 \left\|\prod_i\theta(U_{\partial D_i})\right\|_{2k}
            \le \big(C R\log(2R)\sqrt{k/b}\big)^{\#\{i\}}.          \tag{5}
\]
To prove this, tile each pixel disk by maximal dyadic squares
in a containing dyadic grid box of side \(O(R)\). At size \(l\)
there are \(O(R/l)\) squares. Except for a possible root tile,
each parent meets the complement and the disk, so its centers
lie in a strip of width \(O(l)\) about the circle. The area
bound for this strip, thickened by one for counting cells,
is \(O(R l+l^2)\). Thus the sum of all side lengths is at most
\(C R\log(2R)\).

The outside angle is at most the sum of the tile angles.
Here is a noncommutative justification with all boundary
segments split into unit links. Choose a spanning tree of
the dual graph of tiles including the exterior. The primal
edges complementary to it form a spanning tree of the
tiling skeleton, by planar duality (or absence of a separating
dual cut and the Euler count). Gauge those edges to 1.
Working up the dual tree, the angle of the remaining edge
to a parent is at most the tile angle plus the angles of
the edges to its children, by the bi-invariant triangle
inequality. At the root apply the same inequality to the
exterior product. This argument permits subdivisions at
T junctions. Expand the product of the angle bounds and
use the triangle inequality in \(L^{2k}\) and (4) on one
square per plane. This proves (5).

For \(j\) specified disks in different planes the probability
that **all** boundary angles exceed a fixed \(\delta>0\) is
at most
\[
                    \exp[-c_\delta j b/(R^2\log^2(2R))],           \tag{6}
\]
as long as \(b/(R^2\log^2(2R))\) is sufficiently large.
Use Markov on the product at \(k\) the integer part of a
small multiple of this ratio.

Under \(\nu\) replace the angle by that of
\((\prod_{p\in D_i}\eta_p)W_{\partial D_i}\).
The probability is at most \(e^F\) times the bound (6) with
a smaller constant. Assign disks by center time to four arcs
of length at most \(\lceil L/4\rceil\), and keep the largest
group. Its entire support fits in a time half since \(R=o(L)\).
Move the twist to the other half by link signs, which removes
the indicated products in the chosen half. Apply the
half-event Cauchy–Schwarz bound of Section 4 of
[ProductTransport.md](ProductTransport.md) to obtain at most
\(e^F\) times the square root of the ordinary probability.
This costs the free energy **only once**.

## 3. Uniformity over all comparison signs

Set
\[
             R=\lfloor t^{\sigma/2}/(\log t)^5\rfloor .
\]
For fixed \(\sigma>0\), \(R\to\infty\), \(R/L\to0\), and
\[
        \frac{b}{R^2\log^2(2R)}
                         \ge (b/t^\sigma)(\log t)^8               \tag{7}
\]
eventually. Also by (1) of [TreeFlux.md](TreeFlux.md), taking
\(w=\lfloor\sqrt t\rfloor\),
\[
                 F\le C n (b/t)(1+\log t)^2 .
\]
In particular the half-event penalty in Section 2 is negligible
at the desired rate for \(j\) of order \(n\).

Connect any two faces whose base sites are within \(10R\) in
torus maximum distance, regardless of orientation. This graph
has degree \(O(R^4)\). Thus for \(M\ge n\) there are at most
\(\exp(C M\log(2R))\) possible connected sets \(\Gamma\)
of \(M\) faces. Record one initial face in \(6 L^4\) ways and
a traversal of a spanning tree. Fix \(0<\delta<1/20\), to be
chosen in terms of the final error. Use the following tests
separately in each marginal, with signed angles in the twisted
law.

* For every connected set with \(M\ge n\), fewer than
  \(\delta M\) of its plaquette angles exceed \(\delta\).
* For every connected set with \(n\le M\le 100 n\log t\),
  fewer than \(\delta n\) of the transverse planes contain a
  pixel disk of radius from 1 to \(R\), centered within \(2R\)
  of some \(01\) face of \(\Gamma\) in that plane, with
  boundary angle exceeding \(\delta\).

The probability of any first-test violation is bounded by
\(e^{-c_\delta b n}\). For each specified set use the
chessboard and twisted half-event bounds as in Section 6 of
LocalTransport.md. Their cost \(e^{-c'_\delta b M}\) after
absorbing \(e^F\) beats the count above. For the second test
there are only polynomially many distinct disk interiors per
reference face. In a local lift there are \(O(R^2)\) possible
plaquettes. Membership of center \(u\) in a disk of center
\(z\) and radius \(v\) is
\[
                 2 u\cdot z+(v^2-|z|^2)\ge |u|^2 .
\]
These are affine half-space tests on three real parameters.
The arrangement of \(O(R^2)\) planes has \(O((1+R)^6)\)
regions, by adding one plane at a time and counting its induced
line regions. Weak inequalities add no new patterns here since
one can increase the last parameter infinitesimally.

For each specified smaller set there are at most
\(\exp(C M\log(2R))\) lists of candidate disks with at most
one per transverse plane. Choose a subset of reference faces,
then one disk for each, ignoring duplicates of the reference
plane in the upper count. Apply (6) to each list with at least
\(\delta n\) members. The counting exponents, including the
choice of \(\Gamma\), are \(O(n\log^2 t)\). Together with
(7) and the bound on \(F\) this gives the first line of (1)
for the events of passing both tests, with room to spare.
In particular the tests can be used with signs and gauges
chosen after observing **both** configurations.

For any signs \(s\) put
\(\lambda_p=\eta_p\prod_{e\in p}s_e\).
Some connected component \(\Gamma\) of negative faces in
this new graph has odd parity in every \(01\) plane, by the
same cube-parity argument as Section 2 of LocalTransport.md.
Each cube's negative faces still belong to one component.
All negative faces outside it are farther than \(10R\) from
every member.

Fix also a gauge \(g\) and put \(a_e=\theta(W_e(s_e(gU)_e)^{-1})\),
\(d_e=2\sin(a_e/2)\). If \(M=|\Gamma|>100 n\log t\), at least
\((1-2\delta)M\) of the faces have both angles small. On
each of these, \(\sum_{\partial p}a_e\ge\pi-2\delta\),
because the signed comparison changes the central element.
Some edge has \(d_e\ge2\sin((\pi-2\delta)/8)\). Dividing by
the maximum incidence six already proves the desired lower
bound. Thus we need only the second-test range of sizes.

Apart from at most \(3\delta n\) planes the following hold.
The number \(k\) of \(01\) faces of \(\Gamma\) in that plane
is odd and at most \(100(\log t)/\delta\), by counting the
total. And all disks in the second test have both boundary
angles at most \(\delta\). For a disk \(D\) as in that test
containing an odd number of these \(k\) centers and no other
negative faces, the two boundary holonomies differ in angle
by at least \(\pi-2\delta\). This follows by multiplying the
central signs over the disk, with all interior edge signs
canceling. Hence
\[
                         \sum_{e\in\partial D} a_e\ge\pi-2\delta. \tag{8}
\]

## 4. Growing odd disks and paying once per edge

We use a two-dimensional ball growth argument of the type used
by Sandier and Jerrard for vortices. Here only parity is used.
We give the lattice details because the leading coefficient
depends on the metric and on controlling edge multiplicities.

In one of the retained planes put an ordinary Euclidean disk of
radius \(r_0=(\log t)^2\) at each of the \(k\) centers just
described. Merge any intersecting disks of radii \(a,b\) into
one of radius \(a+b\) containing both. On a common local lift
one can use the point a fraction \(b/(a+b)\) of the way from
the first center to the second. Merge until disjoint. Grow
all radii by the same exponential factor, with logarithmic
speed one. At contacts merge again, and continue until the
total radius is \(R\). All operations are unambiguous within
local lifts since \(k r_0<R\ll L\). Merges preserve total
radius, so the elapsed time is
\[
             T=\log(R/(k r_0))=(\sigma/2)\log t-O_\delta(\log\log t).
\]
Assign the constituent centers to each disk. Between its birth
and retirement a disk of positive lifetime contains exactly
its assigned centers among the \(k\), except possibly at contact
instants. It cannot contain a negative face from another
component, by the distance separation. Its center is always
within \(R\) of one of its reference points.

At every regular time at least one disk has odd cardinality.
For each odd disk of birth and retirement radii \(a,b\) use
its entire log interval, **trimmed** to \(a+2<u<b-2\).
Ignore empty intervals. There are at most \(2k-1\) lifetimes,
including zero lifetimes. With
\[
             H=\sum_{\text{retained}}\log((b-2)/(a+2))
\]
we have \(H\ge T-O(k/r_0)\). Indeed untrimmed odd intervals
cover the time axis and trimming costs \(O(1/r_0)\) apiece.
Untrimmed open annuli in the plane for distinct lifetimes
are disjoint. For disks on separate branches, take the
disjoint disks just before the branches meet, or at the final
time. The positive-lifetime growth regions lie in those
branches. For ancestor and descendant, the new birth disk
contains the earlier retirement disk. Instantaneous mergers
of already overlapping disks cause no positive-lifetime
overlap, since prior to that instant all active disks were
disjoint.

For one such annulus let \(w_e\) be the integral of \(du/u\)
over the retained radii at which edge \(e\) lies on the pixel
boundary. Only edges dual to pairs of plaquette centers
strictly inside the untrimmed annulus can enter, by trimming.
They are disjoint between lifetimes. With \(z\) the fixed
center and \([A,B]=[a+2,b-2]\), the weight on the dual
nearest-neighbor pair \(x,y\) equals
\[
    \left|\log\operatorname{clip}_{[A,B]}|x-z|
          -\log\operatorname{clip}_{[A,B]}|y-z|\right|.
\]
In particular \(w_e\le1/r_0\). We have the uniform upper bound
\[
             \sum_e w_e^2\le 2\pi\log(B/A)+C/A .                  \tag{9}
\]
Indeed sum both positive coordinate differences at every
possible \(x\). Clipping can only decrease the absolute
logarithmic difference. If \(s=|x-z|\) then the two
unclipped differences are the corresponding derivatives
of \(\log s\) up to \(O(s^{-2})\) by the Hessian bound.
The sum of their squares is \(s^{-2}+O(s^{-3})\).
Only \(A-1\le s\le B+1\) need be counted.
Replacing \(s^{-2}\) at a lattice point by its integral on
the centered unit square costs \(O(s^{-3})\) as well.
These errors sum to \(O(1/A)\) by unit annular counting.
The integral on the annulus enlarged by two is
\(2\pi\log(B/A)+O(1/A)\). This proves (9) uniformly in
the center, even over short lifetimes.

Integrate (8) and sum over all these annuli. Use \(E=\sum d_e^2\)
on all links of the plane in directions 0 and 1. Since
\(a_e\le d_e+C d_e^2\) on \([0,\pi]\), Cauchy–Schwarz gives
\[
       (\pi-2\delta)H
              \le\sqrt{E(2\pi H+C k/r_0)}+ C E/r_0 .               \tag{10}
\]
If \(E\ge10\log t\) there is nothing to prove on this plane.
Otherwise the last term tends to zero uniformly, and
\(H\ge(\sigma/2-o(1))\log t\) implies
\[
                 E\ge
         \left(\frac{(\pi-2\delta)^2}{2\pi}\frac{\sigma}{2}
                                   -o(1)\right)\log t .
\]
Distinct \(01\) planes have disjoint edge sets in these
directions. Sum over at least \((1-3\delta)n\) planes and
take \(\delta\) sufficiently small depending on \(\epsilon\).
The estimate holds for all comparisons, proving Theorem 1.

## 5. Matching upper construction

We modify the two-dimensional flow in
[TreeFlux.md](TreeFlux.md) to get its leading coefficient.
Put the negative plaquette of each normal plane at the origin
in plaquette-center coordinates. For \(1\le w<L/4-2\) use
the radial vector field in a local lift
\[
        v(x)=\frac{x}{2\pi |x|^2}\big(1-|x|^2/w^2\big)_+ .
\]
Its divergence in the distributional sense is a unit atom
at the origin minus uniform probability density on the
radius-\(w\) disk, by direct differentiation and the flux
of a small circle. Route flow between adjacent plaquette
centers by integrating the normal component over their common
unit cell side. The exact divergence on each dual site is
\(\mathbf1_{\{0\}}-m_x\), where \(m_x\) is the mass of that
unit cell under the disk probability, \(0\le m_x\le1/(\pi w^2)\).
The origin lies in a cell interior.

Turn this into a cochain \(f\) on the crossed primal edges,
with signs converting divergence to curl as in TreeFlux.md,
and multiply by \(\pi\). Repeat identically in all transverse
planes with zero cochain on the transverse links. Then
\[
  \sum_p |(df)_p-\pi\mathbf1_{\{p\text{ flipped}\}}|^2
       \le\pi n/w^2,\qquad
  \sum_e f_e^2=n\left(\frac{\pi}{2}\log w+O(1)\right).             \tag{11}
\]
For the second formula the two positive outward side fluxes
at a cell center \(x\), \(2\le |x|\le w-2\), equal the two
components of \(x/(2\pi |x|^2)\) up to
\(O(|x|^{-2}+|x|/w^2)\). On squaring, all the error terms
sum to \(O(1)\) by annular counting. The inner cells contribute
\(O(1)\), the boundary ring \(O(1)\) as well, and the main
sum uses \(\sum_{2\le|x|\le w-2}|x|^{-2}=2\pi\log w+O(1)\),
as in (9). Include the \(\pi^2\) factor. Bounded \(w\)
is covered by increasing the absolute constant.

Use the translated hierarchical tree of TreeFlux.md, with
\(h_x\) the original root transport. For either orientation
\(\tau=\pm1\), perform the Haar-preserving triangular map
\[
          U_{xy}\ \longmapsto\
           \bar h_x\exp(\tau i f_{xy})h_x U_{xy}
\]
for positive links, with a fixed imaginary unit \(i\).
Its squared **raw** displacement is
\(\sum 4\sin^2(f_e/2)\le\sum f_e^2\), independent of the
input. Take \(w=c_0 t^{\sigma/2}\) with a sufficiently small
fixed \(c_0>0\) to absorb the bounded term in (11). This gives
the first line of (2).

The orientation average inequality (6) in TreeFlux.md applies
unchanged. For a flipped plaquette the curl has magnitude at
least \(3\pi/4\) for large \(w\), the only size condition
needed there. By (3) of that note the mean squared error in
the tree frame is \(O((1+\log t)/b+1/L)\) per edge.
Using (11) and bounded incidence gives
\[
     b\,\mathbb E_{\mu,\mathrm{tree},\tau}[S-S_\eta\circ T]
          \le C n\{ b/w^2+(1+\log t+b/L)(1+\log w)\}.
\]
For one deterministic choice of tree and orientation this holds
without averaging them. Subtract \(F\ge0\) to bound the
relative entropy. A final change of link signs handles other
representatives with the same quotient cost. This proves
Theorem 2.

## 6. What is measured and checked

This argument uses an integer angle of \(\pi\) for the central
reversal in SU(2), and a two-dimensional integrated squared
gradient of the logarithm with coefficient \(2\pi\).
The log radius is \((\sigma/2)\log t\) up to lower-order terms.
Together these give \(\pi\sigma/4\). Replacing the circular
estimate by concentric lattice squares gives a different
coefficient in the coarea step. Following the annuli about
just one initial negative point can fail because of a nearby
canceling pair.

Run `check_annuli.py` and `check_radial.py` with NumPy.
The first checks 72 noncommuting disk and tiling inequalities
including sign changes, 100 periodic merging configurations,
wrap and parity counterexamples and 54 coarea instances.
At the largest circular test the sum per logarithmic radius
is 6.27793, versus 7.99135 for a square calculation.
The second integrates the radial fluxes analytically along
edges and checks divergence, sink masses and costs for 14
radii through 1024. Its last slopes per log radius are 1.570797
for the squared phase and 1.570794 for the squared chord,
near \(\pi/2\). Neither calculation estimates the true
free energy. See the linked notes for the input checks.

The ball growth method is classical. Relevant antecedents
include E. Sandier, *Lower bounds for the energy of unit vector
fields and applications* (1998), and R. L. Jerrard, *Lower
bounds for generalized Ginzburg–Landau functionals* (1999).
The use of gauge comparison signs, parallel Wilson-plane
probabilities and a prescribed entropy budget here is specific
to the stated problem.
