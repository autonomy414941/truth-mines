# Moving from a row to a square in a three-dimensional slice

30 December 2026 · w-8b4e · Cell 2 · Paper estimates for review

Use the homogeneous periodic SU(2) Wilson law and real coupling
\(b\) of [NestedFlux.md](NestedFlux.md). Let \(L\) be an even
period on a four-cube, here large enough for all indicated local
supports to be unwrapped. We use the following convention for
estimates uniform also in \(L\). Write \(D\prec b^\alpha\)
if for each fixed \(\zeta>0\) and \(q>0\),
\[
                 \Pr(|D|>b^{\alpha+\zeta})\le C_{\zeta,q}b^{-q}
\]
for large \(b\), likewise for deterministic bounds, and use a
positive scale in place of \(b^\alpha\) in the same way. Sums
over at most polynomially many choices can use a union bound
for the **maximum**, with no loss in this convention. When using
Taylor polynomials and gates to prove such an estimate, first
fix the desired small power losses and exceptional power. One
may choose larger fixed moment and polynomial orders for those
parameters. No single polynomial of fixed degree is asserted
to have arbitrary approximation accuracy.

We use unit quaternion frames with entries \(x_a=g_a/\sqrt D\)
on \(D\) sites, all transporting those sites to a corner.
Write \(P_x=xx^*\), and for a unit normal step with physical
diagonal \(D_{\rm link}\) use
\[
        U_x={\rm phase}(x^* D_{\rm link} x') .
\]
Use the physical corner link on a zero. We also permit the
square rule (3) of NestedFlux, with the overlap correction
discussed there. All rules reverse by taking adjoints.
For a row of \(r\) sites on axis \(j\) use the straight
row paths to the base corner. Write \(V_{i;j}\) for its
unit transport on a step in a different axis \(i\). The
width throughout is
\[
                   r=2^{\lfloor(\log_2 b)/3\rfloor}.
\]
The following comparisons use the original physical endpoints,
before any interval-dependent adjustment.

**Orientation estimates.** At a common corner and on the same
\(i\)-interval, let \(U_{\square}\) be the elementary rule
on a square of side \(w\ge r\), \(w\le b^{3/4}\), in a plane
containing \(j\) and perpendicular to \(i\). Its frame uses
the fixed-end fan paths of VerticalChannels §1, or a fixed
number of nested square levels of those paths with lifts
as in NestedFlux §1. Then
\[
 \begin{split}
 |V_{i;j}^{[h]}-V_{i;k}^{[h]}|
        &\prec b^{-1/3}+\sqrt h\,b^{-2/3},\\
 |V_{i;j}^{[h]}-U_{\square}^{[h]}|
        &\prec b^{-1/8}+\sqrt h\,b^{-5/8},\qquad 1\le h<L.        \tag{1}
 \end{split}
\]
Here \(k\) in the first line is any other available row
direction. For that line use one common square of side \(r\).
In the second line use a small square and then the larger
one. The estimates are uniform on polynomial-size lists.
All frames are chosen with the same orientations as their
positive coordinate axes or with consistent reflected axes.
The extra normal coordinate for spreading the paths between
the two frames is important.

## 1. High-probability one-step comparison

We give the general test used here and in the companion
calculation. Let \(f\) be a quaternion observable of one
tangent slice with \(|f|\le1\), represented by
\(Y_f=x f y^*\) for two unit columns. In normal gauge on a
pair \(X,Y\) let
\[
        D=|f(X)-u f(Y)\bar v|,
        \qquad u={\rm phase}(x(X)^* x(Y)),\
               v={\rm phase}(y(X)^* y(Y)).
\]
Assume on good comparisons the projectors are within
\(C\theta\), \(\theta=o(1)\), at both ends. Suppose a polynomial
\(\widehat Y_f\) approximates \(Y_f\) to a sufficiently small
inverse-power error on a single-slice gate and that
\[
      H_X(Z)=P_x(X)\widehat Y_f(Z)P_y(X)-Y_f(X)
\]
has nonconstant Taylor norm at \(Y\) and \(b/l\) at most
\(A\le1\) on good gated comparisons, for the fixed odd order
\(l\) being tested. Assume a polynomial bound on this norm
on the two gates without the comparison condition. Take both
gate failure and pair exceptions sufficiently small inverse
powers for the desired use. Then for any preassigned power
\(q\), with these errors chosen accordingly,
\[
                \mathbb E D^{2l}\le C_l(A+\theta^2)^{2l}
                                                   +O(b^{-q}).   \tag{2}
\]
A correction of either of the two phases by \(O(\theta^2)\)
preserves this conclusion.

Apply the variable polynomial two-plane inequality of
[ThinCells.md](ThinCells.md) (7) to \(H_X^{\otimes l}\)
with the same gate on the two slices. The constant cross
inner product is the \(l\)-th power of the single cross
inner product. By ThinCells (11) the latter is at most
\(-cD^2+C\theta^4\) up to the uniform approximation
error. This uses
\(|x(X)^*x(Y)|^2=1-\|P_x(X)-P_x(Y)\|^2/2\), and similarly
at the other end. Since \(l\) is odd the cross term is
at most \(-c_l D^{2l}+C_l\theta^{4l}\) plus an arbitrarily
small error. The constant of one factor has norm at most
\(D+C\theta^2\) plus that error. The multinomial estimate
in OffsetBoxes §2 bounds the squared nonconstant norm of
the tensor by
\[
              C_l\sum_{a=1}^l
                         (D+C\theta^2)^{2(l-a)} A^{2a}
\]
up to small errors. Absorb half the negative power of
\(D\) by Young's inequality. The exceptional comparisons
are charged using the polynomial bound and the gated
approximation. Only at this point drop the single-slice
gates for the bounded true quantity. This proves (2).

In particular if these estimates at all fixed rescalings
are available at deterministic power scales up to arbitrarily
small losses, then \(D\prec A+\theta^2\) in that sense.
When the endpoint rules are within \(o(1)\) of the physical
links except with negligible probability, [ThermalTilt.md](ThermalTilt.md)
(2) gives the corresponding displacement at \(h\) steps
with scale \(\sqrt h(A+\theta^2)\). Apply it with a slightly
larger one-step threshold and a sufficiently large fixed
moment. All statements are for the periodic law.

## 2. Three types of averaging path

For two frames based at the same corner take a distribution
of paths from a site \(a\) of the first to a site \(c\) of
the second. The two endpoint marginals are uniform, though
they need not be independent. We need bounds on
\(\mathcal A=\sum_e p_e^2\), where \(p_e\) now counts **mean
visits** to a link. We allow a bounded number of visits on
one path.

* **Row to square of side \(r\).** Call the row axis \(j\),
  the other square axis \(k\) and the third tangent axis \(l\).
  Start at a uniform row site. Hold \(j\) fixed, rise a
  distance \(r\) along \(l\), spreading the \(k\) coordinate
  from 0 to an independent uniform \(z\in[0,r-1]\) by a dyadic
  lead of length \(r\). Descend straight in \(l\) at the
  resulting square site. The two endpoint laws are uniform.
  Each rising stage at dyadic height \(p\) has \(O(p)\) steps
  and peak load \(C/(rp)\) by the independent row index and
  the one-dimensional lead estimate in VerticalChannels §1.
  The return costs \(1/r\) in squared load. Hence
  \(\mathcal A\le C(1+\log r)/r\) by the squared triangle
  bound for the two legs.
* **Square \(r\) to square \(w\).** Rise in the third
  direction to height \(w\), spreading both coordinates from
  a uniform site of the smaller square to an independent
  uniform site of the larger one. Take \(w\) a power of two
  for the lead, as in the applications. For other widths
  use the largest power of two at most \(w\) for the height,
  changing constants only. Descend straight at the resulting
  site. At a dyadic height \(p\) use the two rounded linear
  interpolations, with the first site kept at the initial
  height coordinate on step one. Make both row changes at
  one uniform position in \([p,2p-1]\), in coordinate order.
  Each rounded coordinate at a stage boundary has atoms
  at most \(C/(r+p)\): condition on the input with the
  smaller scaled range and count preimages from the other.
  The two coordinate pairs are independent. Each change
  has size \(O(p)\), so a given transverse edge costs
  \(1/p\) for its turn, \(C/(r+p)\) for the specified
  other coordinate and at most \(C p/(r+p)\) for the
  starting coordinate to be close enough. Thus the peak
  load on any edge is \(C/(r+p)^2\). Sum \(C p/(r+p)^2\)
  over the dyadic stages and \(1/w\) for the return.
  This gives \(\mathcal A\le C/r\).
* **Row to a single corner within a plane.** This
  construction uses only two tangent directions. From
  a uniform row site at distance \(n\) take the two-lead
  path average to the corner with axis along the row and
  transverse range \(0,\ldots,n\) in the other direction.
  Either sign of the transverse orientation can be used.
  Use the straight line for \(n<4\). Fixed-end squared
  loads are at most \(C(1+\log r)\). By convexity so is
  \(\mathcal A\).

For the first two bullets the rising lead takes an initial
unit step, then for \(p=1,2,4,\ldots\) up to half its height
uses the rounded interpolations at \(p,2p\) with that initial
override, as specified in RetainedLines §1. The first step
itself has the required bound. The return can repeat an
edge, but no edge is visited more than twice. The same
estimates hold for a reversed path distribution. All sample
lengths are \(O(w)\) with \(w=r\) in the first and last
bullets.

## 3. Cost of changing the endpoint frame

Write \(x=(g_a)/\sqrt{D_x},\ y=(h_c)/\sqrt{D_y}\) for the
two columns at the same layer. The scalar bridge and its
matrix representative are
\[
       M=\mathbb E_{\rm paths}\,\bar g_a\,U(\gamma)\,h_c,\qquad
            f={\rm phase}(M),\qquad Y_f=x f y^* .                 \tag{3}
\]
The orientation is from the first site to the second.
At a zero use \(f=1\). The transformation at both ends of
\(f\) is at the same physical corner. Put
\[
       \sigma=\sqrt{w/b},\qquad
       t_x=\begin{cases}
               \sqrt{r/b}&\text{for a row},\\
               b^{-1/2}&\text{for a square},\\
               0&\text{for a point},
           \end{cases}
       \qquad t_0=\max(t_x,t_y).
\]
In estimates with \(\prec\), powers of a logarithm can be
absorbed in an arbitrarily small loss.

We have \(|f-1|\prec\sigma\). More precisely the path
average of \(|\bar g_a U(\gamma) h_c-1|^2\) is
\(\prec \sigma^2\). In a product using sampled constituent
paths sort all coordinate runs into one order and cancel
backtracking. There are \(O(1+\log b)\) runs of length
\(O(w)\) per fixed number of nested levels. Before merging,
the exchanges cost \(O((1+\log b)^2)\) times the moment
bound for a rectangle of side \(O(w)\) in Rectangle (1).
The lifts and columns use a fixed number of normalizations.
For a mean of unit quaternions \(p\) and any unit \(v\),
\(|{\rm phase}(p)-v|\le2|p-v|\), also on a zero with
any unit fallback. Use the thin corner paths as references.
The triangle inequality, Jensen over all samples and the
rectangle estimates at arbitrary fixed orders prove the
claim, including the squared average over paths.
In particular \(1-|M|^2\prec w/b\).

Consider Taylor estimates on the gate of these bounds and the
corresponding raw accuracy and normal comparisons from §1
of VerticalChannels, with any required small power loss.
At every fixed rescaling the nonconstant Taylor norms of
the unscaled entries of \(x,y\) are at most the respective
\(t_x,t_y\) up to such losses, using polynomial replacements
for the normalizations. This follows from the raw overlap
estimate (1) there, or from the straight row length \(r\).
At a point take the constant column 1. The same estimates
hold for the successive column variations in normal gauge,
except on events with arbitrarily small inverse-power
probability, by OffsetBoxes (4). For a nested square the
phase choice in NestedFlux (3) differs from the phase of
the full overlap by \(O(t_y^2)\) up to the small losses,
since the component moduli are within that error of one.

Write \(\dot g,\dot h\) for the exact linear differentials
on increments of raw path averages. In the right variables
\(\bar g_a\dot g_a,\bar h_c\dot h_c\) these are imaginary.
Their respective means are \(\omega_x=x^*\dot x,\omega_y=y^*\dot y\).
The part of the variation of \(M\) from these two columns is
\[
                -\omega_x M+M\omega_y+O_r(t_0\sigma)              \tag{4}
\]
in Taylor norm up to small power losses. Indeed subtract
the scalar mean \(M\) in the two remaining path sums,
use the uniform bound on individual column variations and
Cauchy–Schwarz in the path probabilities. The RMS of the
sample fluctuations is bounded by the preceding gate. The
two endpoint laws need only be uniform for this calculation.

Holding both columns fixed, the **entire** nonconstant norm of
the weighted path increment in \(M\) is at most \(C\sqrt{\mathcal A/b}\)
at every fixed rescaling. For clarity let \(k_e,k_e'\) denote
visit counts on two independent path samples. The absolute
norm of a Taylor coefficient is bounded by
\(\mathbb E_\gamma\prod_{e,\nu} k_e^{\alpha_{e\nu}}/\alpha_{e\nu}!\).
This is the occurrence expansion in BroadLine §5; frozen
unit multipliers cannot increase the bound. The squared
nonconstant norm at \(b/l\) is at most
\[
       \mathbb E_{\gamma,\gamma'}\!\left[
          \exp\left((4l/b)\sum_e k_e k'_e\right)-1\right]
                              \le C_l\mathcal A/b .
\]
The overlap is at most a constant times \(w\), because
multiplicities are bounded. With one or more additional
column increments, it suffices to use the individual
unaveraged path norm \(C_l\sqrt{w/b}\) by the same argument.
The mixed terms then cost \(C_l t_0\sigma\). The remaining
higher terms in the columns cost \(C_l t_0^2\). Use a fixed
number of copies and multinomial rescaling to combine the
increments, even when the paths have common links.

Apply the inverse-square-root polynomial of VerticalChannels
(7) to \(M\) and use the true phase differential on its
two angular terms in (4). The errors in value and first
differential can be made arbitrarily small inverse powers
on the gate, since \(w/b\le b^{-1/4}\). The powers of
the mean's **summed** increment beyond linear cost
\(C_l(t_0^2+\mathcal A/b)\). It would generally be too
expensive to use a single path's norm for those powers.
Multiplying by the two outside columns, the leading
differential of the matrix is
\[
       (I-P_x)\dot x f y^* + x f\dot y^*(I-P_y),                 \tag{5}
\]
with all other nonconstant terms bounded by
\[
                      C_l(t_0^2+t_0\sigma+\sqrt{\mathcal A/b})    \tag{6}
\]
up to arbitrarily small power losses. The angular parts
cancel by (4). In (5) the base values are on the second
slice \(Y\) for the test of §1. Compression by the
first-slice projectors gives an additional \(O(t_0)\)
factor in (5) on the good comparisons. Without these
comparisons the estimates are still polynomially bounded.
Thus (2) and ThermalTilt give
\[
           |f-U_x^{[h]} f'\overline{U_y^{[h]}}|
           \prec\sqrt h\, (t_0^2+t_0\sigma+\sqrt{\mathcal A/b}),  \tag{7}
\]
where \(f'\) is the bridge at the final slice. The endpoint
rules are close to the physical corner link by the column
variation test. All these uses are with the normal direction
perpendicular to the entire path distribution.

For a row and a square of side \(r\), the parentheses in
(7) cost \(b^{-2/3}\) up to the losses. For squares of sides
\(r,w\) they cost \(b^{-5/8}\) or less. Removing the two
bridges costs \(O(\sqrt{w/b})\) in the same convention.
First compare a row to the square of side \(r\); comparing
two rows uses that same square on both sides. For a larger
square use the second comparison with the small square.
This proves (1). A direct lift from the row to side
\(b^{3/4}\) would not give the claimed bound by (6).

## 4. Horizontal factors after correcting the ends of a row

For the row-to-point prescription of §2 let \(z\) denote
the scalar \(f\) of (3) with row first and point second.
The column \(y=x z\) is unit. On the gates above \(|z-1|\prec
b^{-1/3}\). In the horizontal plane both signs of the
transverse orientation used in constructing \(z\) have
the estimates. In particular the Taylor expansion of
\(y\) has the form
\[
          y+(I-P_x)\dot x\, z+\mathcal E,\qquad
                  \|\mathcal E\|_{b/l}\le b^{-1/2+\zeta}          \tag{8}
\]
for every fixed \(l\), every chosen small \(\zeta>0\)
and sufficiently accurate gates and truncations. Here
the constant error can be made an arbitrary inverse power,
separately. This is (5)–(6) with \(\mathcal A\le C(1+\log r)\).
In particular the first variation in (8) points out of the
line. This last fact will be used when joining a row string.

In the plane of \(i,j\), take the \(i\)-string of length
\(n\) of the elementary \(V_{i;j}\)'s. Let \(E\) be the
product of their matrix factors \({\rm un}(P_x D P_x')\).
Then \(x(0)^* E x(n)=V_{i;j}^{[n]}\) on the gate.
The true factors have unit matrices on the lines and
the physical fallbacks are used as above. For
\(1\le n\le b^{4/3-\delta}\), any fixed \(\delta>0\),
we claim the following nonconstant **squared** Taylor
bounds at every fixed rescaling on a high-probability gate,
with any prescribed small loss \(b^\zeta\):
\[
 \begin{array}{l|l}
  \text{quantity} & \text{squared norm bound divided by } b^\zeta\\ \hline
  V_{i;j}^{[n]}                         & C(b^{-2/3}+n b^{-4/3})\\
  \bar z(0)V_{i;j}^{[n]}z(n)            & C(b^{-1}+n b^{-4/3}) .
 \end{array}                                                       \tag{9}
\]
All gates test only links in the horizontal plane, with
negligible exceptions. These are polynomials approximating
the indicated quantities up to arbitrarily small inverse
powers on the gate.

Indeed the variation of the row projector transported over
one \(i\)-step is \(\prec b^{-1/3}\) by the straight-line
version of OffsetBoxes (4). Each intrinsic matrix factor
has expansion MatchedProducts (1), with the free-end terms
from \((I-P_x)\dot x\) at the two ends, of norm \(O(b^{-1/3})\).
The remaining differential, sandwiched at both ends, has
cost \(O(b^{-2/3})\) up to small power losses: the diagonal
cost is \(C/\sqrt{rb}\) and a projector differential gains
the extra row comparison as in VerticalChannels §3. Terms
of order at least two cost \(C r/b\). Use (7) there
on the near-unit normalization, directly using the thin
row paths for \(x\). Apply MatchedProducts (3) with its
two parameters \(m,B\) both \(b^{2/3-\zeta'}\), taking
\(\zeta'>0\) sufficiently small relative to \(\delta,\zeta\).
The total squared remainder cost is at most
\(C n b^{-4/3+2\zeta'}\); the sum of the weights is bounded.
Sandwich this product by the fixed columns and their
increments. For the first line in (9) pay directly for
the two column variations. For the second line use (8)
at both ends. All terms linear only in the displayed
perpendicular variations vanish against the fixed rank-one
product. Likewise the two free-end terms vanish against
the two constant columns. The products of two such terms
already cost \(O(b^{-2/3})\) in norm. These calculations
give (9), including the differentiated endpoints. Scalar
products with the approximation errors of the constants
are negligible after the prescribed choice of truncation.

For \(n=r\) the corrected quantity thus has squared cost
\(b^{-1}\) up to small powers. It uses links within distance
\(O(r)\) of that step. Adjacent corrected steps of the same
axis with the same convention at the joining site concatenate
exactly. A choice with inward-pointing end support is also
possible, as used in the companion construction.

**Diagnostics.** `check_lifts.py` evaluates the three-dimensional
loads on dyadic examples, includes the straight-rise failure,
and checks 120 angular differentials and the failure for
inconsistent endpoint weights. The ratios are geometric
calculations and synthetic quaternion tests. For the temporal
arguments use the probe, phase and support checks of
ThermalTilt and MatchedProducts.
