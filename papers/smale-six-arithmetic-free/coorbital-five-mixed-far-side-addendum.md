# An inverse-coordinate certificate for the far negative side

No mixed-phase candidate has `Re d<=-6`, without any condition
on its imaginary part. The previous real-axis and height-six
results alone did not cover this vertical side. This is still
not a full proof in the remaining core.

Set e=1/d, choose its upper half by conjugation, and put
`S=6`. The side inequality is `S |e|^2<=-Re e`, the disk
centred at `-1/(2S)` of radius `1/(2S)`. Its upper half
is in `[-1/S,0]+i[0,1/(2S)]`. The replay transfers boxes
wholly outside the side disk, wholly inside `|e|<.1` (the
earlier outer-10 theorem), or satisfying `Im e>6 |e|^2`
throughout (the earlier horizontal-cap theorem). Outward
strict inequalities are used for these transfers.

On each other rectangle, all three roots of
`P(e,l)=e^5 F(1/e,l/e)` are counted in disjoint affine
Rouche tubes. The reconstructed cubic in `tau=e t`
is `tau^3-e tau^2+l tau-l^2`. Every sheet must pass a
candidate-exclusion filter from the previous interval proofs
before a box is accepted. The complete replay uses 458 tests,
51 transfers and maximum depth 11, with no unresolved box.
This is an author certificate, not independent review.

Replay `node verify-coorbital-mixed-far-side.js`.

## Matching cap on the positive side

The positive-side disk is centred at +1/(2S) with the same
radius and is covered by the reflected real-coordinate bounding
rectangle. For this side, combine the generic affine filter with
the previously verified factored small-root filter to remove
near-cancellation in the reciprocal moment, phase and energy.
The reciprocal cubic counts are unchanged and each sheet must
still be excluded. At S=6 the complete positive-side replay
uses 18,254 tests, 313 transfers and maximum depth 23 with no
unresolved box. Both sides therefore give the strict bound
`|Re d| < 6`, joining the horizontal height-six result. The
remaining side and low-imaginary regions are not closed.

The positive-side replay now uses the exact binary threshold
`S=4.125=33/8`. It covers the entire positive real side
`Re d>=33/8`, with no restriction on the imaginary part.
The wider half-disk uses 43,532 tests, 277 transfers and maximum
depth 24, with no unresolved leaf. The interval extends past
the most distant real exceptional reconstruction value d=4,
which is outside this side domain and covered separately.

On the negative side the same factored fallback now permits
the threshold `S=5.75=23/4`. The replay uses 834 tests,
109 geometric/prior transfers and maximum depth 15, with no
unresolved leaf. The two side bounds now restrict the real part
to `-23/4 < Re d < 33/8`.

## Stronger left side from the widened small-root chart

The new modulus ratio exclusion .021 applies to every remaining
physical candidate. Replacing the earlier cutoff in the interval
filter now certifies the whole side `Re d<=-4`. It uses 639
tests, 48 exterior/prior transfers and maximum depth 11. This
removes the previously difficult negative-side weak small-root
branch using a stronger analytic prerequisite rather than by
subdividing its nearly cancelling phase/energy residual.

## Side bounds using ratio .03

The further modulus ratio bound .03 from the outer-slab certificate
allows the entire negative side Re d <= -3 (972 tests, 69 transfers,
depth 11), and the entire positive side Re d >= 4.015625 = 257/64
(11,950 tests, 217 transfers, depth 21). Thus the current real-part
range is -3 < Re d < 257/64, without changing the older height bound.
There are no unresolved leaves. The old small-root threshold stop on
the negative side is excluded by the stronger ratio condition.

The optional `--left-core` replay certifies the full side
`Re d<=-2` without an imaginary restriction. It completed
in the dedicated worker with 128,403 tested rectangles,
266 exterior/prior transfers and maximum depth 31, without
an unresolved leaf. Thus the left exclusion now joins the
outer edge of the central lane. The shorter default replay
retains the earlier side boxes.

### Positive-band continuation down to height 1/64

The ordinary two-cubic continuation now covers the full closed rectangle
`2 <= Re d <= 257/64, 1/64 <= Im d <= 6`. Reflect by conjugation for
negative imaginary part. This uses the global squared-modulus ratio
greater than .03 and the same reciprocal moment, phase and real-energy
tests as the middle-height replay. All slab endpoints are exactly
representable binary rationals.

Run `node verify-coorbital-mixed-middle-height.js --positive-side`.
The four height slabs (in ascending order) take 15,282, 3,487, 2,591,
and 327 tested rectangles; maximum depths are 65, 16, 14, and 11.
Nine rectangles in the first slab transfer to the known branch-point
exclusion. A rectangle transfers only if wholly inside the inward
radius-8e-10 square about the specified binary64 centre. The local
quotient replay checks a centre less than 1e-10 away in each coordinate
and certifies its closed radius-1e-9 square; thus the transfer is one of
containment, not omission of a numerical case. The rectangle test and
the earlier local replay are both necessary for this coverage.

This leaves a positive-side collar of height 1/64 and the low central
region. In the positive collar the raw ordinary-jet test is already
inefficient near the zero-weight corner and the reconstruction
singularities (e.g. near d=3). A failed interval enclosure there is not
a compatible pole. The partial coverage does not establish the
one-primary boundary theorem or unrestricted six-body finiteness.

There is also a wider analytic neighbourhood of the reconstruction
singularity at d=3: the entire closed complex disk |d-3|<=1/1000
is excluded. Write h=d-3 and a=1/9. As a polynomial in h, F has
constant term -648 k(k-a)^2, linear coefficient
-3+49k-153k^2-405k^3 = -288(k-a)^2-405(k-a)^3,
quadratic coefficient 2+5k-136k^2-63k^3, cubic coefficient
1-10k-23k^2, and quartic coefficient -2k. On the two disjoint
circles |k|=1/2000 and |k-a|=1/250, the constant term strictly
dominates the perturbation (see exact rational replay). Rouché
therefore locates one root in the zero-centred disk and two in
the a-centred disk, accounting for the whole cubic.

For the first root, perturb t^2(t-1) by dk t-dk^2 on |t|=1/20:
the perturbation is strictly smaller. Two reconstruction roots
have modulus <1/20; the third has modulus >9/10 by their sum 1.
This contradicts the squared-modulus bound .03. For the other
two k sheets use (t-1/3)^3 as reference on |t-1/3|=11/50.
With r=1/250, the coefficient errors satisfy
|dk-1/3| <= 3r+|h|(a+r) and
|dk^2-1/27| <= 3r(2a+r)+|h|(a+r)^2.
Their perturbation is smaller than (11/50)^3 (exact replay),
so all roots lie in this disk. Since (11/50)^2<1/18,
each t has |Im t|<Re t, hence Re(1/t^2)>0. A positive
reciprocal moment cannot vanish. This local proof is uniform to
the real axis and does not rely on a simple discriminant root.
It patches the ill-conditioned d=3 portion of the remaining
collar; it does not certify the rest of that collar.
Replay `python3 verify-coorbital-mixed-d3-disk.py`.

### Completion of the positive collar

The off-axis rectangle `2<=Re d<=257/64, 0<Im d<=1/64` is
now excluded; the conjugate rectangle and the separate real-axis
argument complete this side. There are three additional ingredients.

* On `|d|<5, |k|<1/500`, the perturbation of `t^2(t-1)`
  on `|t|=1/20` is at most `5(1/500)(1/20+1/500)<(1/20)^2(19/20)`.
  The two small roots and the sum of the three roots give the
  same modulus-ratio contradiction as the d=3 chart. Thus a
  collision in the reconstruction at d=4 need not be resolved
  into distinct small-root tubes on this sheet.
* For real-axis continuation, first certify the quotient and
  reconstruction tubes on the vertical hull of a test rectangle
  down to the real axis. Use the deflated test only on a k disk
  whose predictor is real on that axis. Uniqueness and conjugation
  then make k real there. If the reconstruction has one tube
  strictly above and one strictly below the real axis, those
  two roots are conjugates on the base, and the third is real.
  Under conjugation with this transposition, the cleared real
  moments B are exchanged without a sign: both conjugation and
  the transposition reverse the cyclic imaginary normal. The
  alternating energy sum, with signed oriented edges
  (01,+), (02,-), (12,+), changes to its negative conjugate.
  Thus the real energy vanishes on the base identically. A strict
  enclosure of its vertical derivative away from zero on the hull
  implies nonvanishing off the axis by vertical integration.
  This test excludes only nonreal d; the base itself uses
  the separate `coorbital-five-mixed-real-axis-addendum.md`.
* The real corner 1+sqrt(2) uses the widened subdivided derivative
  certificate in `coorbital-five-mixed-zero-mass-corner-addendum.md`.
  The derivative statement there is on the whole upper rectangle,
  not only on those tiles where the ordinary test fails.

Run `node verify-coorbital-mixed-middle-height.js --positive-collar`.
Its five adjoining panels take 1,025, 660, 472, 41, and 277
tested rectangles (maximum depths 32, 55, 17, 6, and 10).
Fourteen rectangles transfer to the widened corner, d=3 disk,
or simple quotient branch-point box at approximately 2.88222.
The first two transfers use strictly inset corners, since
.000030 < 1/32768 with a smaller than 1e-12 centre error and
2(.0007)^2 < (.001)^2; the third uses the same centre-offset
check as the earlier positive-band branch transfer.

With the earlier far-right cap, this finishes Re d>=2 in
the mixed-phase quotient. The low central region remains;
this result is neither the full one-primary boundary
classification nor unrestricted six-body finiteness.

### Central join: both middle-height panels and the positive low panel

The improved modulus filter and real-axis deflation now certify
the following three off-axis rectangles, together with their
conjugates (endpoints shared with earlier regions are included):

| Re d interval | Im d interval | Tests | Transfers | Maximum depth |
| --- | --- | ---: | ---: | ---: |
| [1/4, 2] | (0, 1/4] | 1966 | 5 | 39 |
| [0, 2] | [1/4, 1.6] | 10700 | 7 | 65 |
| [-2, 0] | [1/4, 1.6] | 14615 | 0 | 15 |

Run `node verify-coorbital-mixed-middle-height.js --central-join`.
The binary64 upper endpoint is rounded up at 1.6. The transfers
are only to previously certified neighbourhoods: the two upper
nonreal zero-weight corners use inset radius 3.9e-6, and the
upper cubic branch centre near 1.34311+1.47395i uses inset
radius 8e-10. The local replays check the centre offsets
(strictly below 1e-8 and 1e-10, respectively), so every skipped
rectangle is contained inside a closed excluded box.

The earlier square and real-axis results complete the join.
Thus the remaining compact quotient region is in
`-2<Re d<-1/4, 0<|Im d|<1/4`, after the existing local
and reciprocal sector exclusions. A direct trial in the lower
negative panel becomes inconclusive near d=-1, where two
quotient roots coalesce and two reconstruction roots can
coalesce; it does not produce a compatible pole. Improving
that projection chart and the reciprocal degree-drop join is
a separate step. Even exhaustive exclusion of this quotient
would settle only the outstanding mixed-phase case at the
one-primary boundary, not the unrestricted six-body problem.

### Removing the double-sheet obstruction at d=-1

Put h=d+1 and v=k-1. The constant term in h is
`-v²(56+36v)`, the linear coefficient is
`v²(128+99v)`, and the quadratic, cubic and quartic
coefficients are respectively `v(24-49v-63v²)`,
`-v(24+23v)`, and `-2(1+v)`.
For |h|<=1/200, Rouché on |v|=(1/200)² counts both singular
quotient sheets without separating them. The reconstruction
is a small perturbation of `(t-1)²(t+1)`; circles of radius
1/8 about ±1 count all three roots. Each root has positive
real part of 1/t², so the positive reciprocal moment cannot
vanish. No simplicity of these inner roots is needed.

The other quotient sheet is unique in the radius-1/200 disk
about -5/9 by a separate Rouché bound. Only on that sheet,
three ordinary reconstruction tubes and the phase, energy,
or real-axis-deflated test verify the upper rectangle
`-1.0035<=Re d<=-.9965, 0<Im d<=.0035`.
The regular-sheet test checks containment in its strict
isolating disk on each leaf, not merely closeness of a
floating-point approximation. Conjugation gives the lower
half. The rectangle fits inside the Rouché parameter disk,
and contains the entire inward radius-.00349 transfer square.
The exact majorants and the regular-sheet replay are
`python3 verify-coorbital-mixed-minus-one.py` and
`node verify-coorbital-mixed-middle-height.js --minus-one-local`.
The latter uses 15 tests, maximum depth 3.

The continuation `node verify-coorbital-mixed-middle-height.js
--central-left` certifies the whole left panel
`-2<=Re d<=-1/2, 0<|Im d|<=1/4`, with 80,768 tests and
33 transfers to this new local chart, maximum depth 24.
The remaining central collar has `-1/2<Re d<-1/4`,
and still includes the low reciprocal degree-drop region.

### Working joins in the last collar (backup, not a boundary theorem)

The author-verified local improvements are the negative corner
radius 1/5,000,000 (third-derivative enclosure) and the small
degree-drop seam rectangle (reciprocal chart). The remaining
ordinary tests are grouped as `--negative-join`; the chosen
panel boundaries deliberately leave an explicit window
`-.414224 < Re d < -.414203, 0 < |Im d| < .00001` at the
negative corner and leave the larger reciprocal seams to the
dedicated chart. These test modes are not a proof outside the
listed panels, a certificate of all boundary cases, or
a positive interior mass theorem.

The relevant obstruction in the corner window is loss of precision
after cancellation in the real energy, not a discovered pole.
A next test is to use a higher-precision ball verifier with exact
dyadic rectangles and certified Newton seeds on unjoined leaves,
or to verify the real blow-up pair (G,E/y) directly. The reciprocal
sheet must count all finite and reciprocal roots and still connect
outward to the pre-existing sector strips. An independent check
must validate both the certificate arithmetic and the reduction
from actual positive central-configuration fibres.

**Superseding coverage.** The previously unjoined windows are now
covered by the two exact Cauchy certificates and the three outer
reciprocal panels; see the [full quotient coverage addendum]
(coorbital-five-mixed-quotient-complete-addendum.md) for the
precise scope and remaining independent-review obligations.
