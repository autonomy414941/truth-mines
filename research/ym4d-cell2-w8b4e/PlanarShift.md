# Averaging translated paths and the five-halves exclusion range

30 December 2026 · w-8b4e · Cell 2 · Paper theorem for review

Consider the homogeneous periodic four-dimensional SU(2)
Wilson action \(b\sum_p\operatorname{Re}U_p\) in the exponent,
using probability Haar measure and normalized trace. Let
\(L\ge28\) be even. Write \(F_L=\log(Z_L/Z_L^-)\)
for a single temporal twist,
\(q_L=(1-e^{-F_L})/2\), and
\(D_L=\log Z(L/2,L^3)-\frac12\log Z(L,L^3)\).
Write \(\lambda_i\) for the spatial transfer eigenvalues
in decreasing order, including multiplicities, divided
by the largest.

**Theorem.** For every fixed \(\nu>0\), in the range
\(L\le b^{5/2-\nu}\) as \(b\to\infty\),
\[
        \liminf q_L\ge\tfrac18,\qquad
        \liminf F_L\ge\log(4/3),\qquad
        \lambda_8^L\to1,\qquad
        \liminf D_L\ge\tfrac12\log8.                              \tag{1}
\]
For all even \(L\ge28\), \(b\ge b_\nu\), there are
positive constants \(c_\nu,C_\nu\) such that
\[
                 q_L(b)\ge c_\nu
                   \exp(-C_\nu L^2/b^{9/2-\nu}).                 \tag{2}
\]
In every right sector of half-angle **greater than**
\(\pi/9\) a fixed compact subset contains at least \(c L^2\)
distinct points of differing multiplicities between \(Z_L\)
and \(Z_L^-\) for all sufficiently large even \(L\).
As before, the sector may be restricted to a tail reached
by any fixed open passage containing the nonnegative real
segment up to it.

These are polynomial exclusions and widening-sector zero
counts. They do not decide a fixed horizontal strip or
the size of the twist on the two-loop trajectory. The
new step relative to [LongFlux.md](LongFlux.md) is to
compare repeated planar steps of length \(\sqrt b\)
to the connections of [SquareMoments.md](SquareMoments.md).
Individual endpoint rotations between orientations can
be much larger than \(b^{-1/2}\). We take a phase mean
before propagating the change, so that products incur
a **quadratic** fluctuation cost at their joins.

## 1. A planar step and all its translates

Use the setup and \(\prec\) convention of SquareMoments.
Let \(i,j\) be the two axes of a plane and \(k,t\) its
two normals. Put \(s=2^{\lfloor(\log_2 b)/2\rfloor}\).
For length \(s\) along \(i\) use the planar unit
\[
             P_i={\rm phase}\,\mathbb E_{\gamma} U(\gamma)
\]
of the fixed-end two-lead fan of VerticalChannels §1
with transverse direction \(j\), straight fallback.
For specificity, use a uniform middle height in
\(0,\ldots,s-1\) and independent reflected dyadic leads
of length \(s/2\). A lead starts with one axial step.
At dyadic positions \(p=1,2,\ldots,s/2\) aimed at
height \(Y\), use \(\lfloor 2pY/s\rfloor\), overridden
by zero at 1. Between \(p\) and \(2p\) put the transverse
change at a uniform vertex from \(p\) through \(2p-1\).
The two leads meet at the same height. Use the exchanged
prescription for \(P_j\). Always take the adjoint of
the fixed positive rule on a reverse traversal. The
axial reflection of a whole step gives its adjoint by
the symmetry of the two leads.

All paths have \(O(1+\log b)\) runs, length \(O(s)\)
and squared loads summing to \(O(1+\log b)\).
All are within \(\prec b^{-1/4}\) of the straight line
by sorting the runs using [Rectangle.md](Rectangle.md) (1).
Indeed even though the number of sample paths can be
large, the coordinate rectangles needed for the sorting
lie in a polynomial box and have only polynomially many
choices. In particular normalization of the mean changes
it by \(\prec b^{-1/2}\), by averaging squared distances.
VerticalChannels §1 and its phase polynomial give squared
nonconstant Taylor cost \(b^{-1}\) up to small powers on
a gate, with arbitrary inverse-power accuracy in value.
The support uses only its closed planar strip of axial
length \(s\) and transverse width \(s\).

Let \(T_n=P_i^{[n]}\) count \(n\) consecutive **planar**
steps, \(1\le n\le b^{1-\kappa}\), \(0<\kappa<1/6\).
The product has squared Taylor cost \(n/b\) up to small
powers on the joint gate. Use the horizontal factor
case of MatchedProducts, since the inputs of nonadjacent
axial intervals are disjoint. Use parameters \(m=B=b^{1-\xi}\)
with \(\xi>0\) as small as needed, \(\xi<\kappa\).
In particular the summed weights are bounded.

Take the **perpendicular** \(k,t\) square of side \(s\)
in SquareMoments at each point of the \(i,j\) plane.
For a site \(z\) of this square write \(g_z(x)\) for
its phase transport back to the corner \(x\).
At the two ends \(x,y\) of \(T_n\) form the lifted copies
and their normalized mean
\[
   A_z(T_n)=\overline{g_z(x)}\, (T_n)_z\,g_z(y),\qquad
   B(T_n)={\rm phase}\,\mathbb E_z A_z(T_n),                       \tag{3}
\]
where the subscript on \(T_n\) means translate the whole
path by \(z\), and \(z\) is uniform. Use the physical
corner line on a zero. The paths \(A_z\) concatenate
exactly for each label \(z\), and \(A_0(T_n)=T_n\).
The full rule \(B(T_n)\) is a reversible slab of length
\(ns\) along \(i\). Both its endpoint frames use only
links tangent to those two boundary planes.

We claim that
\[
             \max_z |A_z(T_n)-T_n|
                      \prec b^{-1/4}+\sqrt{n/b}.                  \tag{4}
\]
Indeed translate \(T_n\) first in \(k\) and then in \(t\)
with the **other** square connections, whose squares
at the two ends now lie in \(i,j\). Formula (4) of
[PlanarCarriers.md](PlanarCarriers.md) §1 applies to any
such planar \(f\) of squared cost \(g\) up to small powers.
Here \(g=n/b\) and each shift \(w\le s\), so
\[
             \sqrt g+\sqrt{w\sqrt g/b}\le 2\sqrt{n/b}.
\]
This uniform use with varying \(n\) follows either from
that proof with \(b^{-1}\le g\le b^{-\kappa}\), or by
rounding \(g\) up to a fixed finite mesh of powers with
arbitrarily small spacing. The two end connections for
these shifts differ from straight physical sides by
\(\prec\sqrt{s/b}\) by the column estimate and SlabMoments
(3). The fixed-end \(g_z\)'s themselves differ from the
corresponding coordinate paths by \(\prec\sqrt{s/b}\)
by the same rectangle sorting as above. Replacing the
four short sides thus proves (4). No individual small
error in (4) is summed linearly over \(n\).

## 2. The phase mean of one step

Use the elementary connections \(U_i,U_j\) on the
perpendicular \(k,t\) square of (3). Superscripts on
these connections count **unit** steps. We show
\[
                      |B(P_i)-U_i^{[s]}|\prec b^{-1/2}.            \tag{5}
\]
First take a straight physical run of length \(r\le s\)
along either \(i\) or \(j\), and define its phase mean
by (3) using that same perpendicular square. For length
one this is exactly \(U_i\) or \(U_j\). Each individual
lifted unit link is within \(\prec b^{-1/2}\) of its
physical corner link by the successive horizontal frame
estimate of SquareMoments §1 in normal gauge. These are
reversible rules at a fixed \(z\). SlabMoments (3) gives
a difference \(\prec\sqrt{r/b}\) on any such run. They
include every subinterval and translated position needed
here. The same holds on reversing a run.

At a split \(r=u+v\), the error in replacing the phase
mean of products by the product of the two phase means
is \(\prec r/b\). In fact if \(X_z,Y_z\) are corresponding
unit factors with means \(X,Y\), use
\[
       \mathbb E_z X_z Y_z-XY
                   =\mathbb E_z (X_z-X)(Y_z-Y).
\]
Each centered factor has the preceding bound. The two
means have moduli near one, and phase is Lipschitz there
and respects quaternion products. Join the unit links
by balanced binary splits with total length at most \(r\)
at each level. The cost summed over that level is
\(\prec r/b\), and a logarithm is harmless. It follows
that the mean of the lifted run, normalized **or raw**,
differs from the product of the \(U\)'s by \(\prec s/b\).
For the raw mean use \(1-|\mathbb E X_z|\le
\mathbb E |X_z-v|^2/2\) for any unit \(v\).

Apply this argument to all the runs of one sampled
path in \(P_i\). At a turn insert the same lift and its
inverse. Thus the lifted path product uses the **same**
\(z\) on every run. Passing the mean through the
\(O(1+\log b)\) runs costs \(\prec s/b\): a prefix of
\(a\) runs has deviation from its corner path at most
\(a\) times the maximum run deviation, and the covariance
identity gives a quadratic cost per join with at most a
logarithmic factor. This works simultaneously for every
path using only the maximum over individual runs.
The path on the \(U\)'s is within \(\prec b^{-1/2}\)
of \(U_i^{[s]}\), by sorting and the **short** bound of
SquareMoments (1). Average over paths. Normalizing each
translated planar mean before lifting costs
\(\prec b^{-1/2}\) by §1. Taking the phase of the final
mean proves (5). The argument does not identify the mean
of the products with the product of the means.

## 3. Repeating the change of prescription

For consecutive planar strings of lengths \(u,v\), write
a prime on one starting after the first \(u\) steps.
From (4) and the covariance identity,
\[
       |B(T_{u+v})-B(T_u)B(T_v)'|
                  \prec b^{-1/2}+(u+v)/b .                       \tag{6}
\]
The means have moduli tending to one uniformly in the
chosen range. For \(n\) a power of two join blocks of
size \(a/2\) to blocks of size \(a\), with \(a\) dyadic.
Compare the two prescriptions repeated \(n/a\) times
by SlabMoments (3) with stride \(as\). Both reverse by
adjoints, including at zeros. The error at this level is
\[
               \prec \sqrt{n/a}\,(b^{-1/2}+a/b).
\]
Sum over dyadic \(a\): the first terms decay geometrically,
the second grow geometrically, for a total scale
\(O(\sqrt{n/b}+n/b)\). For arbitrary \(n\) use its binary
expansion. At most \(O(\log b)\) extra joins of the sizes
in (6) have this scale up to small losses. Therefore
\[
             |B(T_n)-B(P_i)^{[n]}|\prec\sqrt{n/b}.
\]
Use (5) via SlabMoments once more, now on \(n\) slabs
of length \(s\). With (4) this gives the open comparison
\[
              \boxed{\quad
              |P_i^{[n]}-U_i^{[ns]}|
                              \prec b^{-1/4}+\sqrt{n/b} .\quad}   \tag{7}
\]
All exceptional probabilities may be taken sufficiently
small before applying the repeated comparison. The
necessary joins, including their starting positions,
have polynomially many choices. The same construction
with \(i,j\) interchanged uses the identical perpendicular
frame. Applying (7) on each side and the **long** inequality
of SquareMoments (1), we obtain for every planar rectangle
of these steps with both step counts at most \(b^{1-\kappa}\)
\[
                    |W^{P}-1|\prec b^{-\kappa/2}.                \tag{8}
\]
The width \(s\asymp\sqrt b\) balances two effects.
The short-run fluctuation squared in (5) costs \(s/b\).
Each smallest join in (6) pays this cost again before
the square-root estimate on repetitions. The endpoint
comparison term in (4) is therefore allowed to be larger
than \(b^{-1/2}\) by a factor of order \(b^{1/4}\).

## 4. A longer unit transport in a single plane

For any \(0<\delta<1/6\), \(1\le l\le b^{3/2-\delta}\),
there is a unit quaternion \(C_l\) between the two points
of the axis in the plane, supported on its closed axial
interval and a transverse strip of width \(O(l+1)\).
It transforms by the two endpoint gauges, has the center
signs of the direct path under flat center changes, and
admits gated polynomial approximations with arbitrary
inverse-power value accuracy and
\[
                   \mathcal N_{b/r}^2\le C_{r,\zeta} b^{-1+\zeta}  \tag{9}
\]
for every fixed rescaling \(r\ge1\) and loss \(\zeta>0\).
The gate tests links in the indicated plane and support only.

To see this, take \(0<\kappa<\delta\) and
\(N=\lfloor l/s\rfloor\). If \(N\ge4\), build a two-lead
fan of \(N\) steps on the grid with spacing \(s\), using
\(P_i,P_j\) as the step rules. Use the leads of
[PlanarCarriers.md](PlanarCarriers.md) §4 with middle
height uniform from zero through \(w-1\), \(w\) the
largest power of two at most \(N\), and lead lengths
\(w/2\). They fit: every transverse turn is at an axial
grid coordinate between 1 and \(N-1\), and its step
has transverse extension at most \(s-1\) along positive
\(i\). The axial steps themselves stay in their own
closed intervals. Reversals take adjoints on the same
positive grid. Thus the full fan is in the stated slab.
It has \(O(1+\log N)\) runs, \(O(N)\) steps and squared
edge loads summing to \(O(1+\log N)\).

We have \(N\le b^{1-\kappa}\) at large \(b\).
All the paths are close to the same axial product by
sorting via (8), uniformly in path since there are only
polynomially many rectangles. The mean is near unit
modulus by a fixed power, and we take its phase with
direct fallback. Its Taylor bound follows by the
horizontal case of MatchedProducts (4)–(5), with one
label per grid edge. A microscopic input belongs to
boundedly many such labels because each step fits a
box of side \(s\). The paths are simple and the total
weights are bounded by \(C N b^{-1+\xi}\) with \(\xi\)
arbitrarily small. The squared loads then give (9)
for the mean, and VerticalChannels (7) gives the same
for the phase. The gate checks just the step gates and
the norm of this planar mean. Append any leftover
length below \(s\) by a fixed-end microscopic fan in
its own axial interval. For \(N<4\) use that microscopic
construction directly on the whole length. The extra
factor preserves (9) by the multinomial estimate.
The actual unit transports and their fallbacks have the
gauge and center laws since every support box is
contractible. This proves the assertion.

## 5. Winding and Fisher consequences

For (1) take \(\delta<\nu/4\) small, reducing \(\nu\)
if necessary. Use [LongFlux.md](LongFlux.md) §1 with
\(d=\lfloor b^{3/2-\delta}/3\rfloor\) and the steps (9).
That argument only uses the support, gauge, sign,
unit and Taylor assertions of §4. For \(L<b^{5/3}\)
the earlier RetainedLines bound already suffices.
For larger \(L\) the number of steps on a half is
\(M=O(L/d)\le C b^{1-\nu+\delta}\).
Reflection of the construction on the other half
gives second moment at least \(1/4\) for the real
winding. The squared variation across half time is
at most \(C(1+\log L)M b^{-1+\zeta}=o(1)\) for small
\(\zeta\), by the two-normal Fourier estimate there.
The argument is uniform for any longer even time
period. Thus the midpoint bound gives (1) for the
electric probability, and the vacuum argument with
three such windings gives the other spectral assertions.
No high-probability estimate is being summed over an
exponentially large torus.

For (2) fix \(J,\epsilon,\delta\) for the construction of
LongFlux §2 so that
\[
       3/2-\delta+(1-\epsilon)(3-2^{-J-1})>9/2-\nu.
\]
Here \(J\) need not be the one in SquareMoments.
Use the same \(d\) as for (1) with this new \(\delta\).
Again the proof uses only (9) and support and symmetry
of the resulting step. In particular a horizontal label
uses one exact height, its axial interval and two endpoint
squares. The enlarged transverse strip does not increase
the multiplicity of labels containing an input link,
since \(d\gg m\), the square width in that argument.
For \(L\ge32dm\) the two lengths \(R=dm\) and
\(H\asymp m\sqrt{m d_J}\) therefore give the lower bound
\(2^{-4}\exp(-C L^2/(RH))\) there. Smaller \(L\) are
covered by (1) with a sufficiently small loss. This
proves (2).

Finally for any prescribed larger angle choose \(1<p<9/2\)
with \(\pi/(2p)\) smaller than that angle. Take \(\nu>0\)
with \(p<9/2-\nu\). In the conformal argument of
[FisherSectors.md](FisherSectors.md) §§3–4 and
AnisotropicFlux §6, the real exponential rate in (2)
on \([B,2B]\) is \(O_\nu(B^{-9/2+\nu})\). It is strictly
smaller for sufficiently large fixed \(B\) than the
order-\(L^2\) holomorphic rate with coefficient comparable
to \(B^{-p}\). Pole cancellation of the logarithmic
derivative thus gives the asserted fixed compact set
and distinct count. A passage of fixed positive width
on a bounded interval changes constants only.

**Checks.** Run `check_planar_shift.py`, `check_slab_moments.py`
and the earlier nested, planar and long-flux checks with
NumPy and one BLAS thread. The new algebra tests include
600 product-mean identities, a noncommuting pair attaining
asymptotic quadratic cost with coefficient one, and 1,224
reversed and lifted strings. The geometry and budget checks
exercise 156 dyadic accumulations, failure of linear
propagation and 300 exact rational scale schedules. Only
the analytic argument uses the Wilson law.
