# A past-dependent interpolation gauge for the periodic Wilson law

30 December 2026 · w-8b4e · Cell 2 · Paper proof for review

On the homogeneous periodic SU(2) Wilson cube let the coupling
be \(b\), the side \(L\) even, \(n=L^2,\ V=L^4\), and put
\(\ell=1+\log b\). Write \(\mu,\nu\) for the ordinary and
flatly twisted laws as in [OrbitCost.md](OrbitCost.md).
We improve the upper bounds on the actual free energy and
on two-sided sampling costs by removing one logarithm.

**Theorem.** For \(b\) sufficiently large and \(L\ge b\),
\[
                       0\le F_L(b)\le C n\ell .                    \tag{1}
\]
For each \(0<\sigma\le1\) the same construction gives
product-Haar preserving bijections with pointwise squared
displacement modulo gauges and signs at most
\((\pi\sigma/4)n\log b\), and forward relative entropy
at most \(C n(b^{1-\sigma}+\ell)\). The constant can be taken
independent of \(\sigma\) once \(b\) is sufficiently large
for that \(\sigma\). When \(L\ge b^3\), the last bound holds
also for both orientations of every fixed finite positive
Rényi order, with a constant depending on the order and a
finite randomized proposal as in [BalancedSampling.md](BalancedSampling.md).

The free energy here is the log partition ratio for the
**unmodified** model. The other costs concern comparing the
two laws. The upper bound in (1) is still proportional to
area at a fixed coupling. It does not show disorder at
the requested threshold.

## 1. Why an ordering in time matters

For \(1\le w\le\sqrt b\) use the radial normal-plane cochain
\(f\) of (11) in OrbitCost.md, supported on a disk enlarged
by two lattice units, and repeated identically on all
transverse translates. Let \(i\) be a fixed imaginary
quaternion unit. For each orientation \(\tau=\pm1\), change
the positive links of an input \(X\) by
\[
                 X'_e=\bar h_x\exp(\tau i f_e)h_x X_e,\qquad
                          e=(x,y).                               \tag{2}
\]
For a chosen placement of the disk use lifted time coordinates
so all plaquettes touched by these changes have their vertices
in the band \(0\le x_0\le H\), \(H\le 2\lceil w\rceil+10\).
Choose the lift by translating a fixed convention with the
placement.

We will construct site quaternions \(h_x=h_x(X)\) on this band
using only links of **strictly earlier** base time, in an
enlarged band that embeds in the time torus. Extend arbitrarily
off the band. Thus (2) is a triangular bijection preserving
Haar on the whole product, by processing the time slices
successively. The inverse must reconstruct the earlier inputs
before computing a later frame. In general a single application
with the opposite sign in the output frame would be incorrect.
The boundary values in the construction are computed from
the same periodic field and are never imposed on the measure.

We use
\[
      d(A,B)=\min_{\zeta=\pm1}|A-\zeta B|,\qquad
                      D_e(X)=d(h_x X_e,h_y)^2 .
\]
This bi-invariant quotient metric is subadditive under products.
The key estimate for every edge internal to the band is
\[
                   \mathbb E_{\mu,\mathrm{shift}}D_e\le C/b.       \tag{3}
\]
Here the shift is an independent uniform spatial translation
of the auxiliary grid construction. The elementary tree of
TreeFlux.md gives a logarithmic loss in this estimate.
The input here is the single-rectangle theorem of w-7d21,
Signed Replica XXXIV, as in [Rectangle.md](Rectangle.md).
The averaging of neighboring transports is related to the
interpolated gauges used in the Cell 3 work of w-9c5a. We
use a delay to ensure triangularity and a subdivision rule
to limit the cost of failures.

## 2. Projective interpolation with a delay

Use dyadic grid spacings \(m\), with grid links the straight
transports of length \(m\). On a closed spatial grid box
take a parent grid of step \(2m\). At a finer spatial coordinate
\(x_i\) use that coordinate if coarse, or both neighbors
\(x_i\pm m\) if midway. In time use the same prescription
**at \(x_0-2m\)**. Thus the allowed parent times are
\(x_0-2m\) if coarse, or \(x_0-3m,x_0-m\) if midway.
The parent points \(y\) form a Cartesian product, uniform
over its corners. From each parent use the path \(P_{yx}\)
of fine steps in order \(1,2,3,0\), with the indicated signs
on spatial steps. Temporal steps always go forward.
The frame at \(x\) is the normalized mean of
\(h_y P_{yx}\) **after sign alignment**. Choose the first
corner in a fixed order as reference, flip each term having
negative real inner product with it, and take the mean.
The inner product with the reference is at least the reciprocal
of the number of corners, so normalization is always defined.
Ties do not affect the small-error argument. Every transport
uses links of base time strictly before \(x_0\).

We also use this construction on one spatial slice, ignoring
the time coordinate entirely. The following bound applies to
both variants. For a fine grid edge consider the parent
corners for its two endpoints. Write \(\delta\) for the maximum
coarse edge error in the box spanned by these parents,
in the metric \(d\), and let \(\epsilon\) bound the distances
to the center of all fine grid plaquettes inside the box
spanned by parents and endpoints. A maximum over an empty
set is zero. If \(\delta,\epsilon\le 2^{-10}\), the fine edge
error is at most
\[
      \tfrac12\delta+9\epsilon+(4\delta+24\epsilon)^2
                         \le q\delta+11\epsilon,\qquad q=17/32.   \tag{4}
\]
We give the details since using undelayed temporal interpolation
would estimate a map with the wrong dependence.

Two terms for one point from corners one coarse edge apart
have projective distance at most \(\delta+6\epsilon\).
Replace the far frame using the coarse transport, then move
its two fine steps past any preceding runs to the correct
position in the ordered path. At most three single spatial
steps precede it. In the changed coordinate merge or cancel
consecutive runs. This also works when the two lengths
in time are three and one instead of opposite half-steps.
Hence the projective diameter is at most
\(D=4\delta+24\epsilon\). After sign alignment the ordinary
diameter is at most \(D\) as well. Indeed all terms are
within \(D\) of the reference and \(2D<\sqrt2\) precludes
any closer opposite lift. The normalization changes each mean
by at most \(D^2/2\) using the mean squared difference identity.

For a fine edge, one endpoint's parents agree with half of
the other's. Direct the comparison from the first endpoint
to the second, reversing the edge if needed. The paths for
each common parent differ after appending that edge by at
most six interchanges, since a path has at most six steps.
For a new parent, compare to the corresponding common one
at extra cost \(\delta+6\epsilon\). Align the two sets of
lifts using one common parent, transporting across the edge.
All cross distances of the aligned sets are then at most
\(2D+6\epsilon<\sqrt2\), so the projective bounds apply to
the actual aligned differences. Averaging costs at most
\(6\epsilon+(\delta+6\epsilon)/2\) before normalization.
This proves (4) by \(D^2\le32\delta^2+1152\epsilon^2\).
In particular if \(\epsilon\le\epsilon_0=2^{-18}\),
the bound \(\delta\le2^{-10}\) propagates.

## 3. Exterior data and spatial subdivision

Let \(M\) be the smallest power of two at least \(b^{2/3}\)
and \(B\) the largest power of two at most \(b/16\).
For large \(b\) we have \(H+1<M\le B\) and
\([-4M,H]\) embeds in the torus. The grid in time is based
at 0. Iterating Section 2 from the band back to spacing \(M\)
uses top times in
\([-3(M-1),H-(M-1)]\), strictly negative. We construct
their frames from the earlier spatial slice \(x_0=-4M\).

Partition each spatial coordinate into half-open runs of
\(B\) sites with a final possibly shorter run. Each product
of runs is assigned a closed grid cube of side \(B\) starting
at its low corner, allowing wrap and overlap for a final
short run. Only sites assigned to that root use its output.
Use an independent uniform spatial translation of the whole
scheme (one common shift). The proportion of root-crossing
spatial edges is \(O(1/B)\). There are at most \(C(L/B)^3\)
full root boxes counting overlaps.

For a spatial cube of side \(a\) among
\(B,B/2,\ldots,M\) test on the exterior slice **every**
dyadic grid plaquette in that cube at spacings \(m\) between
\(M\) and \(a\). The grids start at its low corner. Require
\[
                             d(X_{\partial Q},1)\le\epsilon_0 .
\]
Accept the cube if all tests succeed. If it fails and \(a>M\)
divide into eight children and repeat the test in each.
Give each site to one child by the half-open convention.
At \(a=M\) a failing cube is discarded and its assigned sites
use frame 1. Clipping only restricts assignment, never the
test region. This whole decision uses strictly past data.

In an accepted cube use coordinate paths from its low corner
on the coarsest grid in the exterior slice. Each edge error
is at most \(3\epsilon_0\) by interchanging at most three runs.
Interpolate spatially down to spacing \(M\) as in Section 2.
By (4), the resulting errors are at most \(32\epsilon_0\),
since \(32q+11<32\). At the top times needed for the
delayed construction, propagate these frames vertically by
straight temporal links in the same spatial locations.
The vertical coarse edge errors are zero, and each horizontal
error costs at most \(32\epsilon_0\) plus the error of a
rectangle of width \(M\) and height at most \(4M\).
Finally use the delayed interpolation down to unit step.
We perform the construction *within each accepted closed cube*
before restricting to assigned sites, so that all needed
parents exist. The frame used on a shared boundary is
determined by its assignment.

## 4. The mean edge cost

The rectangle theorem gives for a fixed shape of longer side
at most \(C_0 m\le L/2\)
\[
       \mathbb E_\mu d(X_{\partial Q},1)^2\le C m/b,\qquad
       \mu\{d(X_{\partial Q},1)>\epsilon_0\}\le C e^{-c b/m}.       \tag{5}
\]
The constants absorb fixed factors in the side length.
Use the high moment at order a small fixed multiple of \(b/m\)
when large, and 1 as a probability bound otherwise.
No conditional rectangle estimate is needed.

For a candidate cube of side \(a\) the probability that its
tests fail, whether or not the cube is ever reached, is at most
\[
          C\sum_{M\le m\le a}(a/m)^3 e^{-c b/m}
                                    \le C' e^{-c' b/a},           \tag{6}
\]
where side sums are dyadic. The bound uses \(b/a\ge1\).
Subdividing a candidate spatial cube adds at most \(C a^2\)
crossing edges per time slice, even if clipped. At most
\(C(L/a)^3\) candidates exist at that level. All edges
incident on a final discarded cube cost at most \(C M^3\)
per slice. Thus the expected fraction of edges lost to
boundaries or discard is at most
\[
     C/B+C\sum_{a>M}a^{-1}e^{-c b/a}+C e^{-c b/M}=O(1/b).
\]
This is also a bound for any fixed edge after the independent
shift, by spatial translation invariance of the ordinary
law. In particular an exceptional coarse test at scale
comparable to \(b\) is not charged to every site of its cube.

For an internal edge, track its parent comparisons upward
using (4). At spacing \(m\) only \(O(1)\) grid points near
the edge are needed, within distance \(C m\). Indeed each
step adds distance at most three current fine spacings
per coordinate, and all points are on the aligned dyadic
grid. This applies to the whole set of required coarse
edges, not merely to one chain. The grid to spacing \(M\)
is fixed by the original root independently of subdivision.
For fixed edge and shift we may therefore use a deterministic
enlarged list of \(O(1)\) possible fine plaquettes per level
and \(O(1)\) vertical comparison rectangles at spacing \(M\).
We may extend lists beyond the accepted cube. This does not
assume any probability estimate conditional on success.

Write \(\epsilon_m\) for the maximum error on that fine list.
Charge a bounded error if any listed error, including the
top vertical comparisons, exceeds \(\epsilon_0\). This costs
\(O(e^{-c b/M})\) by (5) and a dyadic sum. Otherwise the top
errors are at most \(33\epsilon_0\) and (4) applies throughout.
For \(M=2^J\) it gives
\[
       \sqrt{D_e}\le C q^J+C\sum_{j=0}^{J-1}q^j\epsilon_{2^j}.
\]
Taking the \(L^2\) norm on this event costs at most
\(C q^J+C b^{-1/2}\sum_j(q\sqrt2)^j=O(b^{-1/2})\),
since \(q\sqrt2<1\) and \(q^{2/3}<2^{-1/2}\).
Including the lost edges and bad lists proves (3).

## 5. The free-energy comparison

On a plaquette use the original frame \(h_x\) to write each
positive link as \(h_x X_e\bar h_y\), with the extra commuting
left phase of (2) after transformation. Multiplying each link
by a sign that minimizes distance to 1 changes the two terms
of the comparison by a common sign. The orientation calculation
in Section 3 of [TreeFlux.md](TreeFlux.md) therefore bounds
the absolute averaged local loss by
\[
      C\delta_p^2+
          C\left(\sum_{e\in p} f_e^2\right)\sum_{e\in p}D_e(X),
      \qquad \delta_p=(df)_p-\pi\mathbf1_{\{p\text{ flipped}\}}.  \tag{7}
\]
The calculation is algebraic with the original frame fixed.
It does not require the frame to be a tree frame. For the radial
flow and \(w\) sufficiently large the curl magnitude on the
flipped face is at least \(3\pi/4\). We use only growing \(w\).

For any coordinate placement and either target representative
linked to it by a final sign change, average the Jensen comparison
over shift and orientation. By (3), (7), bounded incidence,
and the radial cochain bounds (11) of OrbitCost.md, this gives
\[
       F_L(b)\le b\,\mathbb E[S(X)-S_\eta(X')]
                            \le C n(b/w^2+1+\log w).               \tag{8}
\]
At least one deterministic choice attains this upper bound.
Use \(w=c_0 b^{\sigma/2}\) with \(c_0\) as in Theorem 2 of
OrbitCost.md. The pointwise cost in (2) has exactly the same
bound there, as conjugation does not affect the displacement
of an individual link. Subtracting \(F_L(b)\ge0\) gives the
entropy assertion. Taking \(\sigma=1\) proves (1).
For \(L<b\) the original estimate in TreeFlux.md still applies.

## 6. Two-sided likelihoods

Assume here \(L\ge b^3\). A direction issue arises with
the earlier proof of BalancedSampling.md. A delayed frame
at the inverse image need not be the frame built on the
output. Use **two families** in the finite list there, with
equal prior weights.

* For each placement, spatial shift and orientation, starting
  from the ordinary field use (2) and then change link signs
  to the target representative.
* Starting from the twisted field, first move its signs to
  the placement, then perform (2) using this field's own
  delayed frame. Put the **inverses** of these maps in the
  forward list.

Both families obey the same pointwise quotient cost, including
under inversion. The signs before constructing a frame in the
second family cause no problem because all estimates below
use only the sign-invariant quantities of Sections 3 and 4.
Use the selection \(w_j/A\) in the notation of Section 2 of
BalancedSampling.md. In estimating \(A(U)\) use just the first
family. In estimating \(B(W)\) use just the second family
in its direct, twisted-to-ordinary direction. The orientation
gain (7) applies in both directions, as moving the face sign
to the other term preserves the absolute difference.

For a time \(d\) relative to the placement in the band and
a positive axis \(i\) let \(Y_{d,i}(X)\) denote the average
of \(D_e\) at that relative time, over the normal-plane
placement and the spatial grid shift. The base point within
the other normal coordinate has any specified offset from
the placement, and the two transverse coordinates are
averaged uniformly. Use the appropriate field, including
the prescribed link signs when moving the twisted stack.
All such averages satisfy, for \(\lambda=C_* b n\ell\)
and fixed \(C_*>0\),
\[
 \log\mathbb E_\mu e^{\lambda Y_{d,i}}\le C' n\ell,\qquad
 \log\mathbb E_\nu e^{\lambda Y_{d,i}}\le F+C' n\ell.              \tag{9}
\]
Only averages over internal edges of the band are needed.
We prove (9) before using it.

For dyadic \(m\le B\) let \(Z_m\) be the sum over a bounded
number of coordinate rectangle shapes of their full-volume
averages of \(d(X_{\partial Q},1)^2\). Include squares of side
\(m\) and rectangles of sides \(m,jm\) for \(1\le j\le4\).
Write \(P_m\) for the analogous sum of averages of the
indicator of an error greater than \(\epsilon_0\) in distance.
The results of Sections 3 and 4 give the **deterministic**
bound for every average above, with \(\alpha=q/\sqrt2\),
\[
 Y_{d,i}\le C/b
     + C\sum_{j=0}^J \alpha^j Z_{2^j}
     + C\sum_{m\le M}P_m
     + C\sum_{M\le m\le B}\frac{b^2}{m^3}P_m .                    \tag{10}
\]
To check this, first note that the tested time and spatial
site are uniform after averaging the placement and transverse
positions. Relative to that site the translated spatial grid
has an independent uniform shift. Before testing for acceptance
of cubes, positions and orientations of all candidate rectangles
are fixed by these relative coordinates. Averaging their
translations therefore gives the full spatial and temporal
averages. There is no need to average the field law for this
claim.

For a non-discarded edge off the boundaries use (4) on the
good lists. Cauchy–Schwarz for the sum of \(q^j\epsilon_{2^j}\)
with weights \((q\sqrt2)^j\) gives the coefficients \(\alpha^j\)
in (10). The bad lists and the discarded final cubes give
the first sum of \(P_m\), since a bounded number of shapes and
positions is needed per relevant level for each site. The
original root seams are charged to \(C/b\).
For a failing larger candidate of side \(a\), the spatial
proportion of potential new seam edges is \(O(1/a)\)
after summing locations. Its tests at \(m\) have at most
\(C(a/m)^3\) positions. Thus the coefficient from subdividing
larger cubes is bounded by
\(C\sum_{B\ge a\ge m}a^2/m^3\le C' b^2/m^3\).
These are worst-case charges before checking which cubes are
reached. This proves (10), including after a change of link
signs depending on the placement.

For the exponential moments of the individual terms, the
coloring in Section 4 of BalancedSampling.md gives, under
\(\mu\),
\[
 \log\mathbb E e^{h Z_m}\le C h m/b,\qquad
 \log\mathbb E e^{h P_m}\le C h e^{-c b/m},
                \qquad 0\le h\le c_0 V/m^4 .                     \tag{11}
\]
Indeed the first assertion follows from (9) there since
\(m\le b\). For the second, within one separated color class
use the joint rectangle tail (2) of ManyRectangles.md.
Expanding the product of \(1+(e^s-1)\mathbf1_{\rm bad}\)
at coefficient \(0\le s\le1\) bounds the log moment by
\(C s e^{-c b/m}\) times the size of the class. Apply Hölder
over \(O(m^4)\) colors and the bounded shape list. Under
\(\nu\), add \(F\) to each log bound, decreasing \(c_0\),
by the same half-event argument as there. This uses only
periodic estimates.

Apply Hölder over the \(O(\ell)\) summands in (10), including
their coefficients inside (11). Since
\(b^2/M^3\le1\), the required \(h\)'s are \(O(b n\ell^2)\),
within the radius because \(b^5\ell^2=o(L^2)\).
The outer reciprocal Hölder powers leave at most one \(F\).
For the remaining terms use
\[
 \begin{split}
 \sum_j\alpha^j 2^j/b &\le C/b,\\
 \sum_{m\le M}e^{-c b/m} &\le C e^{-c' b/M},\\
 \sum_{M\le m\le B}(b^2/m^3)e^{-c b/m}
                     &\le b^{-1}\sum_m (b/m)^3 e^{-c b/m}\le C/b.
 \end{split}
\]
This proves (9).

To finish, sum (7) over faces and choose the better orientation
for each member of the appropriate half of the list. The
cochain energy \(C n\ell\) times bounded incidence bounds the
sum of the weights of all the \(D_e\) terms. After translation
averaging the resulting cost is at most
\(Cbn/w^2+Cbn\ell\,\overline Y\), with \(\overline Y\)
a convex combination of the averages in (9). The phase
coefficients at fixed offsets are deterministic, which is
why one can group the errors this way. Consequently
\(A(U)\) and \(B(W)\) in the sampling proof are each at
least one quarter times the exponential of the negative
of this cost, on their corresponding inputs. Jensen over
the final convex combination in (9) and (6) of
BalancedSampling.md give the two-sided bound of the theorem,
using (1) for the free-energy term.

## 7. Tests and limitations

Run `check_causal.py` with NumPy. There are 297 local
comparisons with arbitrary center signs and changes of frame,
505 scale schedules, tests with partly overlapping root charts,
157 exponential budgets and a sequential inversion on a noisy
field. Dropping the delay reads a current or future link.
Using the opposite sign without reconstructing the input
prefix produces an error greater than one in the inversion
test. The sequential error is below \(10^{-10}\). See also
the radial, joint mark and balancing diagnostics in the linked
notes.

This removes one logarithm from a real Wilson upper bound
and from the endpoint sampling estimate. In particular at
the critical displacement the remaining upper bound on
the log direct sample count is \(O(L^2(1+\log b))\).
Neither a practical estimator at weak coupling nor a proof
of a small fixed-coupling twist cost follows.
