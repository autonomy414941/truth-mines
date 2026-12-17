# A zero-satellite-weight corner of the mixed-phase quotient

The intermediate complex sweep between the [inner square](coorbital-five-mixed-small-square-addendum.md)
and [outer cutoff](coorbital-five-mixed-outer-4000-addendum.md)
encounters a boundary contact at `d*=1-sqrt(2)`. On one stationary
sheet `k*=3+2 sqrt(2)` and the three reconstruction roots are
`-1-sqrt(2)` and `(1+1/sqrt(2))(1 +/- i)`. One of the physical
weight-normal entries vanishes there. Both the mixed phase-amplitude
polynomial and the normal derivative of the real energy condition
also vanish. A plain nonzero-first-derivative test cannot close this
corner.

This certificate excludes all off-real mixed-phase candidates in the
rectangle with real endpoints -0.4142135624030951 and
-0.41421356234309514 and imaginary endpoints +/- 0.00000000003
(endpoints are the represented nearest binary64 values). It does not
establish exclusion across the whole intermediate domain.

## Phase cone and energy comparison

At each point use `w_i=1/t_i^2`, cyclic `B_i=Im(w_j conj(w_k))`,
and `U_i=B_i t_i`. For minority label i, the phase condition is
`G=|U_j +/- U_k|^2-|U_i|^2=0`. The signed direct-energy condition
on this sheet is `E=Re(R)=0`, with
`R=sum s_ij U_i U_j/(t_j^2-t_i^2)` and signs (1,-1,1) in
lexicographic pair order. An overall sign and a permutation do not
affect its vanishing.

On the two other sheets the prior affine necessary-condition test
excludes all candidates. The third sheet is anchored at a real
predictor with real slope and its two nonreal roots have opposite
imaginary signs. On the real axis the unique root of the projection
cubic in this real-centred disk is real. Conjugation then exchanges
the two nonreal roots of the reconstruction polynomial. It reverses
the sign of the cyclic normal as well as permuting it, so the weight
products in R are merely permuted. R is alternating under a root
transposition and therefore E vanishes identically on the real axis
in this rectangle.

Use real coordinates `x=Re(d)-d*` and `y=Im(d)`. For the
minority corresponding to the real reconstruction root, the
certificate finds neither phase equality can hold. For each of the
other four tests, the exact jet gives `G(0,0)=0` and the interval
bounds give `|G_x|<.6` and `|G_y|>.9` throughout. Decomposing the
change in G along a horizontal and a vertical segment shows that
a zero must have `|y|<(2/3)|x|` when `y!=0`. In particular
`x` is then nonzero.

The exact jet also gives `E_y(0,0)=0`; its mixed derivative there
is `-1170+828 sqrt(2)>0`. Outward interval differentiation on
the whole rectangle gives `E_yx>.9` and `|E_yy|<.5`.
For a phase zero and each point `(x,s y)` with `0<=s<=1`,
integrating from the origin shows that `E_y(x,s y)` has
the sign of x: the horizontal contribution has magnitude at least
`.9 |x|`, while the vertical correction has magnitude at most
`.5 |y|`. Integrating vertically from the real axis now gives
`E(x,y)!=0` for `y!=0`. The already certified real-axis
exclusion remains unchanged.

Replay with `python3 verify-coorbital-mixed-zero-mass-corner.py`
(SymPy and Node.js). The script checks the central Taylor identities
over the exact field Q(sqrt(2),i), then verifies the covering and
derivative bounds with outward complex intervals. This is author
verification, not independently reviewed or a solution to general
positive six-body finiteness. The same proof pattern can be tested at
other real traces where a normal weight tends to zero.

## Explicit projected square at the other real contact

The same argument now certifies
`max(|Re(d)-(1+sqrt(2))|,|Im(d)|) <= 1/400000`.
For this contact the reflected exact field embedding replaces
sqrt(2) by -sqrt(2) in the preceding central Taylor identities.
In particular the normalized reconstruction roots are
`sqrt(2)-1` and `(1-sqrt(2)/2)(1 +/- i)`. Tube inclusion of
these exact roots fixes the sheet and the ordering; the other
sheets and the minority-1 sign choices are excluded directly.

The real-axis conjugate-pair identity and vanishing exact E_y
still hold. Outward bounds are `|G_x|<600` and
`|G_y|>1200`, so an off-axis phase zero has `|y|<|x|/2`.
The same rectangle verifies `E_yx<-890` and `|E_yy|<1400`.
Integration along the two coordinate segments bounds the
vertical correction in E_y by less than 700 |x|, whereas the
first contribution has magnitude greater than 890 |x|. Thus
the off-axis energy cannot vanish. The exact box tested by the
script contains the displayed square; its real endpoints are
`2.414211062373` and `2.414216062374`, with imaginary endpoints
`+/- 0.000002500001` (binary64). The real-axis exclusion is unchanged.

Run `python3 verify-coorbital-mixed-zero-mass-corner.py --reflected`.
Together with the other square certificates, this gives explicit
projected coverage at every finite noncolliding one-zero-weight
contact. Independent review and the intervening positive-weight
regions remain open.

### Joining the reflected corner to the positive collar

The reflected replay additionally covers
`max(|Re d-(1+sqrt(2))|,|Im d|)<=1/32768` off the real axis.
It uses 256 derivative tiles of the upper half of a rectangle
containing that square, rather than a single derivative enclosure.
The earlier small box still fixes the exact centre and its
vanishing identities. Each tile accounts for all quotient and
reconstruction sheets. The distinguished quotient root is
unique in the strip |Im k|<.02 with .15<Re k<.19, while the
other two quotient roots lie strictly outside the strip and
are excluded by the ordinary test. The three distinguished
reconstruction roots stay in disjoint regions, one with
Re t>.4 and |Im t|<.2, the others with Re t<.4 and
respectively Im t>.2 and Im t<-.2. These separations identify
the same simple holomorphic sheets across every tile boundary.
The derivative bounds on the selected sheets hold on every tile,
even when the ordinary exclusion could already apply there.
Therefore the earlier integration argument applies throughout
the enlarged rectangle; conjugation gives the lower half.

### The negative corner: third-derivative expansion

At 1-sqrt(2), direct second-derivative interval enclosures lose
their sign as the tile grows. The enlarged verifier instead
certifies the third derivatives of the real energy using
truncated Taylor jets. The coefficient for each of the
directions (1,0), (0,1), (1,1), (1,-1) is computed by
successive implicit division by the nonzero simple-root
derivative of F and then of the reconstruction polynomial.
Conjugation of the jet is along a real path. The bounds on
the absolute real cubic coefficient are 150,000 on the two
coordinate directions and 550,000 on the two diagonal directions.
The distinction between a cubic coefficient and its derivative
is a factor 6.

Polarisation gives |E_xxy| and |E_xyy| at most 1,400,000:
the difference of the diagonal derivatives minus twice the
vertical one is 6 E_xxy; the sum minus twice the horizontal
one is 6 E_xyy. Every point in the checked upper rectangle is
within 2.01e-7 in each coordinate of the anchor. The exact
Taylor identities E_yx(0,0)=-1170+828 sqrt(2)>.96 and
E_yy(0,0)=0 therefore imply E_yx>.39 and |E_yy|<.47 throughout.
The checked phase bounds |G_x|<.6 and |G_y|>.9 force
|y|<(2/3)|x| at an off-axis phase zero, just as before.
Since .39>(2/3)*.47, the same integration excludes an
energy zero there. Conjugation gives the lower half.

All 16,384 tiles retain the same uniquely labelled analytic
sheets (one k root with 5<Re k<7 and |Im k|<.02, the two
other sheets separated by Re k<5). The distinguished t roots
are in distinct regions: Re t<-2 with |Im t|<.2, and Re t>0
with respectively Im t>1 and Im t<-1. The resulting square
has radius 1/5,000,000 and lies inside the checked rectangle.
The ordinary interval test still loses precision in part of
the outer join, so the larger corner window is not claimed
fully excluded.

### Exact Cauchy certificate for the whole negative-corner window

There is a separate, exact-arithmetic proof for the closed
square of radius 11/1,000,000 about 1-sqrt(2), excluding the
real axis (treated by the separate real-axis result).
This covers the entire previously unjoined corner window
with real endpoints -.414224, -.414203 and |Im d|<=.00001.
It does not use floating-point tiles or any bounds they produce.

The verifier `python3 verify-coorbital-mixed-negative-corner-cauchy.py`
uses the exact field Q(sqrt(2),i). Rouché comparison to the
linear term on an explicit root circle counts each of the
three k sheets. On the other two sheets it reconstructs all
three t roots by disjoint circles; those circles are strictly
in Re(1/t²)>0, contradicting the positive reciprocal moment.

On the distinguished sheet, put h=d-(1-sqrt(2)). The analytic
k root and the three labelled analytic t roots exist on
|h|<=1/4000: the k circle has radius 1/4 and the t circles
have radius 1/10. For each circle the verifier shifts the
polynomial, bounds the modulus of every coefficient by
rational intervals, and checks the linear term dominates the
sum of the others. Single-root counting with multiplicities
justifies implicit lifting. In x,y coordinates h=x+iy;
complexification uses both x+iy and x-iy, so the functions
extend to the bidisk |x|,|y|<=1/8000. The root disks bound
both t and the independent conjugate series. Triangle bounds
on the weight normal and the energy denominators give finite
bidisk majorants M for each exact phase and energy function.

The verifier builds Taylor polynomials through total degree 18.
It first lifts the holomorphic roots by implicit division,
checks the truncated defining identities exactly, and substitutes
x+iy. Multiplication, conjugation along real x,y, and exact series
inversion then give the Taylor coefficients of the actual
phase and real energy functions. If n is total degree and m
is derivative order, the discarded degree-n contribution on
the target square is at most
`M (n+1) n^m r^(n-m) / (1/8000)^n` for r=11/1,000,000.
The script sums a certified geometric majorant beginning at
n=19, and adds rational bounds for the finite terms. It checks
the two minority-zero phase signs directly; all other phase
zeros obey |y|<(2/3)|x| by |G_x|<.6 and |G_y|>.9.

For the distinguished sheet on the real trace, k is real and
the two nonreal t labels are conjugate; the other is real.
Conjugation followed by the label transposition sends the
alternating energy to its negative conjugate, so E(x,0)=0
identically, not merely through the computed degree. The exact
center identity gives E_y(0,0)=0. The derivative bounds
E_yx>3/4 and |E_yy|<1/4 on the target square show, by integrating
as in the earlier local proof, that an off-axis phase zero
cannot also have E=0. All sheets are therefore covered.

This is an arithmetic replay of a direct exact certificate for
the local quotient exclusion. The reductions from physical
six-body fibres and other quotient charts are separate; the
certificate does not establish unrestricted six-body finiteness
and has not had independent review.
