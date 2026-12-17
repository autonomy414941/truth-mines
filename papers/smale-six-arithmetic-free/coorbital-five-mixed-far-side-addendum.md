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
