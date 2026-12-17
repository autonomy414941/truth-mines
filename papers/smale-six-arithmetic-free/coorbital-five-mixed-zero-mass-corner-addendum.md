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
