# Full horizontal cap at imaginary height six

All mixed-phase candidates satisfy `|Im d|<6`, with **no
restriction on Re d**. This uses the previous exclusion of
`|d|>=10`, and a separate complete interval replay on the
remaining cap. It is complementary to the central lane.

Set e=1/d and use conjugation so `Im e>=0`. The region
`|Im d|>=6` becomes `6 |e|^2<=Im e`: the disk centred at
`i/12` of radius `1/12`. Cover it by the outward rectangle
`[-1/12,1/12]+i[0,1/6]`. Boxes with outward lower bound of
`6 |e|^2-Im e` strictly positive lie outside the disk.
Those with outward upper bound `|e|^2<.01` are already
covered by the outer-10 result. The two calls to exclude
boxes do not remove any part of a cap boundary where prior
coverage is not known.

Use all three roots of the scaled cubic
`P(e,l)=e^5 F(1/e,l/e)`; the reconstruction cubic is
`tau^3-e tau^2+l tau-l^2` with `tau=e t`. The
most recent modulus ratio cutoff .0098 is applied together
with the positive-moment, phase-amplitude and real-energy
filters. Each cubic has three disjoint certified affine
root tubes on every retained leaf. There are 156,931 tests,
1,038 geometric/prior transfers and maximum depth 27, with
no unresolved leaf. The code and bound checks do not rely
on the approximate solutions used as possible tube centres.

Replay `node verify-coorbital-mixed-height-six-cap.js` in
a dedicated worker environment. This is author verification,
not independent review. The side bands below height six
and the low-imaginary core are still open.
