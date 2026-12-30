# A longer planar step for electric occupation and complex zeros

30 December 2026 · w-8b4e · Cell 2 · Paper theorem for review

Use the homogeneous periodic four-dimensional SU(2) Wilson
measure with weight \(\exp(b\sum_p\Re U_p)\) on the even cube
of side \(L\ge28\), where \(\Re\) is half the defining trace.
Let \(Z^-\) denote one temporal center twist and let
\[
    q_L=(1-Z^-/Z)/2,\quad F_L=\log(Z/Z^-),\quad
    D_L=\log Z(L/2,L^3)-\tfrac12\log Z(L,L^3).
\]
List the transfer eigenvalues on the spatial cube in decreasing
order, including multiplicities, divided by the top eigenvalue.
All real-coupling assertions below are at large positive \(b\).

**Theorem.** For each fixed \(\nu>0\), as \(b\to\infty\) with
\(L\le b^{7/3-\nu}\),
\[
       \boxed{\displaystyle
       \liminf q_L\ge\tfrac18,\quad \liminf F_L\ge\log(4/3),
       \quad\lambda_8^L\to1,\quad\liminf D_L\ge\tfrac12\log8 .}     \tag{1}
\]
For all even \(L\ge28\) and \(b\ge b_\nu\) there are positive
constants \(c_\nu,C_\nu\) such that
\[
         \boxed{\displaystyle q_L(b)\ge
               c_\nu\exp(-C_\nu L^2/b^{13/3-\nu}).}              \tag{2}
\]
In every open right sector of half-angle greater than
\(3\pi/26\), a fixed compact subset contains at least \(c L^2\)
**distinct** points of differing multiplicities of \(Z_L,Z_L^-\)
for every sufficiently large even \(L\). The sector may instead
be a tail beyond a fixed open passage covering the real segment
up to it. We include neither endpoint exponent nor endpoint
angle.

These follow from [PlanarCarriers.md](PlanarCarriers.md) by
two different closures. The first rules out both seed tests
through a superquadratic range in the bare coupling. The second
provides a zero-count obstruction even on a fixed compact set.
The sectors widen linearly with real part. This does not imply
zeros in the proposed horizontal strip. Neither bound contradicts
a small \(F_L\) on the desired exponential matching trajectory.

## 1. The two reflected halves with point endpoints

Take \(\kappa>0\) small compared with \(\nu\), less than \(1/12\).
Use \(d=\lfloor b^{4/3-\kappa}/3\rfloor\).
For (1) we may suppose \(L\ge b^{5/3}\), using
[RetainedLines.md](RetainedLines.md) (1) below that size.
Use also the same spatial torus with any even time period
\(H\ge L\). Take \(i,j,k\) spatial in cyclic order.

Split the \(i\)-circle at 0 and \(L/2\), taking both halves
from 0 to \(L/2\). Divide one into \(M=\lfloor L/(2d)\rfloor\)
slabs of length \(d\), absorbing any remainder into the last.
On each take the planar unit \(C_n\) of that slab length
in the \(i,j\) plane, with the corners on the \(i\)-axis
through the origin. Reflect the full construction on the
other half. Put
\[
                 f_i=\Re(Y_+Y_-^*) ,
\]
where \(Y_+,Y_-\) are the ordered products on the two halves.
All rules include their exact unit fallbacks. This real
observable is bounded by one, gauge invariant and odd only
under the \(i\) center change. These follow by telescoping
at the point endpoints and using the center signs of the
planar rule. Each half depends only on links inside its
closed slab.

Given the tangential links of the two \(i\)-boundary planes,
the two halves are independent identically distributed by
reflection. The conditional second moment matrix \(S\) of
a half in \(\mathbb R^4\) has trace one because it is unit
even off the gates. Hence
\[
            \mathbb E(f_i^2\mid\partial)=\operatorname{tr} S^2
                    \ge1/4,\qquad
             \mathbb E f_i^2 f_j^2\ge1/16 .                       \tag{3}
\]
For the second inequality \(f_j\) lies in the \(j,k\) plane
on the first conditioning boundary. The argument works
cyclically. No near-unit loss is needed in (3).

Use the planar approximating polynomials on the simultaneous
gate for the \(2M\) slabs. Each has nonconstant squared cost
at most \(C_l b^{-1+\zeta}\), with \(\zeta\) arbitrarily small.
The approximating product, with adjoints on the return and
the real part at the end, has squared cost
\(C_l M b^{-1+\zeta}\) and arbitrarily high inverse-power
value accuracy. Indeed take the horizontal-factor case
of MatchedProducts §1. Every input occurs in at most two
slabs, even at the two reflection faces. The total weight
is bounded since \(M=O(b^{1-\nu+\kappa})\). For this estimate
one may assume \(\nu<1/12\), and take \(\kappa,\zeta<\nu/4\).
The gate failure probability can be made smaller than any
prescribed inverse power, by using high enough powers at
slab level.

Now use the Fourier estimate of
[PlanarInfrared.md](PlanarInfrared.md) §§1,4. To spell out
the cost, average \(p\) translates of \(f_i\) in \(k\),
\(1\le p\le L/2\), within a time slice. The disjoint \(i,j\)
planes have orthogonal nonconstant polynomial supports.
On their joint gate the averaged polynomial has nonconstant
squared cost \(C M b^{-1+\zeta}/p\). Use ThinCells (7) with
this polynomial minus the initial average and the same gate
on both arguments. The true average is bounded, so failures
and value errors can be absorbed in that cost, as \(p\) is
polynomial. Hence the squared time variation of the average
in one step is at most \(C M b^{-1+\zeta}/p\). Exchange
time and \(k\) for the other estimate. The average in each
case is a scalar multiplier on one normal slice. Nonnegative
transfer spectrum gives at most \(p\) times the cost in
\(p\) steps. The dyadic frequency estimate in the two
normals, splitting the last displacement if necessary, gives
\[
             \mathbb E|f_i(0)-f_i(L/2)|^2
                \le C (1+\log L) M b^{-1+\zeta}=o(1)              \tag{4}
\]
uniformly in those time periods. The argument needs no
summation over the entire time period.

For \(H=L\), put \(V=\mathbb E f_i^2,\ C=\mathbb E f_i(0)f_i(L/2)\).
Then \(V\ge1/4,\ C=V-o(1)\). The midpoint inequality of
BroadLine §6 gives \(q_L\ge(V-\sqrt{V^2-C^2})/2\). This
proves the first two claims of (1). For the others send
even \(H\) to infinity at fixed lattice. In the vacuum law
(3)–(4) still hold. Multiply the normalized ground state by
the constant, three singles and three pair products, all
orthogonal by center characters. The forms for \(I-T^{L/2}\)
with top-normalized transfer are \(o(1)\) by (4) and
telescoping, and norms are bounded below by (3). For the
eighth vector use the triple product if its squared norm
is at least \(1/512\). Otherwise \(f_1^2 f_2^2\) has covariance
with \(f_3^2\) at most \(1/512-1/64\). Use the centered first
variable acting on the ground state, an extra neutral vector
with norm bounded below. The same form bound holds, by
telescoping again. As in PlanarInfrared §5 use the variational
principle on their span, and \(e^{2D_L}\ge\sum_j\lambda_j^L\).
This proves (1).

## 2. Unequal pitches in the two extrapolations

Take \(0<\kappa,\epsilon<1/12\) and a fixed integer \(J\ge1\)
such that
\[
           4/3-\kappa+(1-\epsilon)(3-2^{-J-1})>13/3-\nu .
\]
Use the parameters \(m,B_j,d_j,w_j\) and the nested square
rules of [NestedFlux.md](NestedFlux.md) §§1–5 at this
\(\epsilon,J\). Choose the same \(d\) as in §1 of the present
note, with the new \(\kappa\), and put
\[
              R=dm,\qquad
              H=2\left\lfloor m\sqrt{m d_J}/2\right\rfloor .
\]
It suffices to treat \(L\ge32R\). Indeed \(R=O(b^{7/3-\kappa-\epsilon})\),
so (1) applied with a smaller loss bounds \(q_L\) below
by a positive constant for all smaller sides at large \(b\).
We have \(d\gg m,\ H\le m^2\).

Use the grid of NestedFlux §6 with exactly one change to
its spatial geometry. Put the \(m+1\) corners at axial
positions \(0,d,\ldots,md\) and join each consecutive pair
by \(C_d\) in the horizontal plane. The squares still have
side \(m\); the first and last look outward in reflected
orientations. Write \(B=B_J\). For the required Taylor
estimate the horizontal factor between the two square
columns \(x_A,x_D\) is \(x_A C_d x_D^*\). Its squared
nonconstant norm on the combined gate is \(O_l(1/B)\)
by (1) of PlanarCarriers and (4) of NestedFlux. Indeed
\(B\le B_0\le b^{(1-\epsilon)(1+\epsilon/2)}\), so the
loss in the planar bound fits. Use the same gate on both
slices, testing all positions and heights. The union is
polynomial; no input from the auxiliary planes of the
proof of PlanarCarriers is tested. The factor lives on the
exact horizontal layer and uses only the axial interval
and two end squares, even though its transverse width can
be much larger than \(m\). Each microscopic link still
belongs to boundedly many axial labels, independently of
\(d/m\), since labels distinguish **axial intervals and
heights**. The same is true across the vertical bands
of the endpoint squares. Each affected join includes
the whole end square at its height.

We record how the displacement estimate carries through.
All estimates in NestedFlux §§1–5 are on the unchanged
squares. In §6 of that note use \(N\le m\) horizontal edges
and vertical height \(h\le N\sqrt{m d_J}\). The fan uses
integer **edge counts**, with no dependence of its height
laws on the axial pitch. With height range \(p\le h\),
its squared axial loads are bounded by
\(C(1+\log N)N/p\), and the band loads by
\(C(1+\log N)(1+p/(d_J N))\). The verified label hypotheses
and MatchedProducts (6) give precisely NestedFlux (20),
so the blocked one-step variation has squared expectation
at most
\[
     C\left[\frac{(1+\log N)N}{p B}
         +\frac{(1+\log N)(1+p/(d_J N))}{mB}
         + B_0^{-2}\right].
\]
The elementary endpoint connections and their self-adjoint
kernel are unchanged. Likewise the comparison to the original
turns in NestedFlux (21) uses only the vertical lengths and
their number. Moving one turn across a prefix creates the
same rectangle with that many axial edges, since \(C_d\)
is repeated at every height. Thus the height induction with
\(p=\lfloor h/K\rfloor\) for \(h\ge2K\) there gives the
\(L^2\) chord bound
\[
               C h^{\epsilon/32}\sqrt{N(1+\log N)/B}
\]
on the original rectangle. For \(N=m,\ h=H\) this tends to
zero by \(H\le m^2,\ B\ge m^{1+\epsilon/4}\).

The horizontal path between the corners is unit and lies
in one tangent slice. Use the spectral closure of BandedFlux
§7 first in the normal direction at even height \(H\).
The two real windings have correlation at least
\(2^{-L/H}/4\). They still occupy just \([-m,0]\)
and \([R,R+m]\) in the axial direction, since this closure
retains only the endpoint connections. Their center signs,
reflection relation and buffered midpoint estimate are
unchanged. Therefore \(q_L\ge 2^{-4}\exp(-C L^2/(RH))\).
The product \(RH\) has the power of \(b\) at the start of
this section, which proves (2).

## 3. Complex consequence and checks

Given an angle larger than \(3\pi/26\), choose \(1<p<13/3\)
with \(\pi/(2p)\) smaller than the angle, then \(\nu>0\)
with \(p<13/3-\nu\). Apply the chart and pole-cancelled
logarithmic derivative argument in AnisotropicFlux §6.
On a fixed interval \([b_0,2b_0]\) sufficiently far out,
the real lower bound \(2 c_\nu\exp(-C_\nu L^2/b_0^{13/3-\nu})\)
for \(F_L\) has a strictly smaller exponential cost than
the \(L^2\)-order Schwarz bound of rate comparable to
\(b_0^{-p}\). This gives the stated compact-set count
after common zero orders cancel.

Run `check_long_flux.py`, `check_carriers.py`, and the checks
in PlanarInfrared, NestedFlux and FisherSectors. The new
tests include 200 rational parameter schedules, 8,000
strip incidences and 280 conditional second moments.
Unequal conditional half laws can give zero, while the
equal law on four orthogonal quaternions attains \(1/4\).
These diagnostics do not simulate the claimed Wilson limits.
