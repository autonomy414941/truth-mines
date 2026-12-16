# Six colours for the second reflected heptagon module

Let \(\xi=e^{\pi i/21}\), \(\zeta=\xi^6\), \(\omega=\xi^{14}\), and
\[
  \delta=\frac{\omega}{\zeta-\zeta^{-1}}
        -\frac{1}{\zeta^4-\zeta^{-4}}.
\]
Write \(S_2=\{\delta^j\xi^k:-2\le j\le2,\ 0\le k<42\}\).

**Claim.** There is an explicit Borel six-colouring of \(\mathbb R^2=\mathbb C\)
that separates every pair whose displacement is in \(S_2\).
Consequently the ordinary unit-distance graph on
\(M_2=(1-\zeta)^{-2}\mathbb Z[\xi]\) is six-colourable.

The conclusion about \(M_2\) uses [Fang, Theorem 1](https://hexagonmath.org/pdf/2611.01438v1),
which identifies its complete unit direction set with \(S_2\). Fang's
Theorem 2 gives a circular \((28,5)\)-colouring for the smaller reflected
module \(M_1\). The five-chromatic [Heule–Przybocki graph](https://arxiv.org/abs/2611.28518)
lies, up to translation, in \(M_1\) and hence in \(M_2\). Thus the ordinary
chromatic number of \(M_2\) belongs to \(\{5,6\}\); its exact value is not
claimed. The construction is an asymmetric variant of the layouts in
[O'Neill–Kirkby et al., Section 2](https://charlesponeill.com/maths-releases/hadwiger-nelson/hadwiger-nelson.pdf).
Their complete wave is allowed a small positive rate of monochromatic unit
pairs. Our claim concerns only the specific finite direction set \(S_2\),
not all unit pairs of the plane.

## The layout

Take these exact rational parameters (the displayed decimals are terminating).

| Symbol | Value |
|---|---:|
| \(H\) | \(0.514531959937\) |
| \(\beta\) | \(0.260815081976\) |
| \(\gamma\) | \(0.772615375138\) |
| \(\lambda\) | \(0.000288190399\) |
| \(p\) | \(1.839010000000\) |
| \(\tan(\theta/2)\) | \(1.046284184031\) |

Rotate by \(\theta\). In the resulting coordinates \((x,y)\), put
\((u,v)=(x+\lambda y,y)\). We use slabs indexed by \(i\in\mathbb Z\)
of width \(p\). Set \(u'=u-pi\) and \(y'=v-\gamma i\). Choose an
\(H\)-periodic step profile \(r\) with \(0.75\le r\le p-0.75\).
Away from boundaries, assign labels as follows:
\[
\begin{array}{rll}
 0<u'<r(y')&:& (A,\lfloor y'/H\rfloor\bmod 3),\\
 r(y')<u'<p&:& (B,\lfloor(y'+\beta)/H\rfloor\bmod 3).
\end{array}
\]

The verification establishes \(0<d_u<p\) for each transformed direction
representative \(d=(d_u,d_v)\) after choosing its sign. This can move a
point only within its column or to the next column. Put \(w=d_v\) in the
first case, and \(w=d_v-\gamma\) in the second. Two points in the same lane
can have equal row labels only when, for some \(j\in\mathbb Z\),
\[
  s=w-3Hj,\qquad |s|<H.
\]
Indeed, subtracting a multiple of \(3H\) does not change a row label.
For this fixed \(s\), let \(a=\max(0,-s)\) and \(b=\min(H,H-s)\).
The source row phase in the lane's own coordinates belongs to \((a,b)\);
the destination phase belongs to \((a+s,b+s)\). In lane \(B\), subtract
\(\beta\) to convert these phases to arguments of \(r\). It is enough to
check \(j=-1,0,1\), since \(|d_v|\le1\) and \(\gamma+1<5H\).

The four sufficient inequalities, with intervals taken modulo \(H\), are:

| Column move | Lane | Phase interval | Bound on \(r\) |
|---|---|---|---|
| Same | \(A\) | \((a+s,b+s)\) | \(r\le d_u\) |
| Same | \(B\) | \((a-\beta,b-\beta)\) | \(r\ge p-d_u\) |
| Next | \(A\) | \((a,b)\) | \(r\le p-d_u\) |
| Next | \(B\) | \((a+s-\beta,b+s-\beta)\) | \(r\ge d_u\) |

For same-column lane \(A\), the target has local horizontal coordinate
strictly greater than \(d_u\). For same-column lane \(B\), the source has
coordinate strictly less than \(p-d_u\). For next-column lane \(A\), the
source has coordinate strictly greater than \(p-d_u\). For next-column
lane \(B\), the target has coordinate strictly less than \(d_u\). These
four statements follow from \(0<u'<p\) at both points and the relation
between their local horizontal coordinates. In each case the associated
weak bound in the table makes the required strict lane membership
impossible, so equality of profile bounds is harmless.

## Compatibility and pointwise completion

Reduce the phase intervals to \((0,H)\), splitting them where necessary,
and add the two constant profile bounds. On each open subinterval of
their finite endpoint partition, take \(r\) to be the maximum of the
active lower bounds. Pairwise ordering on every overlap between a lower
and an upper interval guarantees that all the upper bounds hold there.

The certificate checks 370 interval records and 22,905 possibly overlapping
lower/upper pairs. An overlap of outward-rounded intervals is treated as
possible unless separation is certified. Eighteen comparisons are
exact equalities because they have the same direction index and the same
bound expression. All the remaining gaps exceed \(0.00002605984719\).
No trigonometric floating point evaluation is used by the included
verifier.

Omit all slab walls, row walls, seams and horizontal discontinuity lines
of the step profile when defining the open-tile colours. This leaves a
locally finite union of horizontal and vertical segments and lines as
the exceptional set. Complete the colouring by giving every omitted
point the eventual tile colour it sees after a sufficiently small positive
translation along \((1,1)\) in the \((u,v)\) coordinates. This direction
is parallel to neither type of boundary. For both endpoints of a
prescribed edge, choose the same small positive translation; the
displacement is unchanged, the translated endpoints are in open tiles,
and they have the completed endpoint colours. Hence those colours are
different. The completion is Borel; for example it is the eventual value
along a countable sequence of such shifts from a Borel open-tile
colouring with an arbitrary default value on the boundaries.

## Replay and scope

Run `node verify-heptagon-m2-six.cjs` in this directory. The checker uses
outward integer intervals at scale \(10^{43}\). It isolates \(2\cos(\pi/21)\)
as the root between \(1.977\) and \(1.979\) of the trace polynomial
\(s^6+s^5-6s^4-6s^3+8s^2+8s+1\), checks uniqueness there, and computes the
positive sine by integer square root. The trace polynomial follows by
dividing \(\Phi_{42}(\xi)\) by \(\xi^6\) and expanding
\(\xi^j+\xi^{-j}\) as polynomials in \(s=\xi+\xi^{-1}\).
It computes the numerator of \(\delta\) in the cyclotomic power basis
using
\[
  \frac{7}{\zeta^a-\zeta^{-a}}
  =\zeta^a\sum_{j=1}^6 j\zeta^{2aj}.
\]
The checker verifies only the finite compatibility calculation; the
geometric argument above makes the bridge from inequalities to a
colouring. It is not a Lean proof of that bridge.

During development, a separate outward interval implementation used a
Machin formula for \(\pi\) and Taylor enclosures for the initial sine and
cosine, rather than algebraic root isolation, and obtained the same
counts and gap. A separate direct rectangle-intersection search used
floating point and served as a diagnostic, not a rigorous proof or a
replacement for the integer verifier. Neither approach shows that
an arbitrary unit-distance graph is six-colourable.
