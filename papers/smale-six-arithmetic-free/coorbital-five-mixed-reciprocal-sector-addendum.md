# A connected reciprocal-sector certificate

The intermediate sweep around the projection degree drop at
`d=-3/7` was expensive in the original k and t coordinates.
This replay certifies the full rectangle
`-.432 <= Re d <= -.42`, `.001 <= Im d <= .008`,
and its conjugate. The rectangle lies outside the previous
tiny reciprocal exclusion box. It is not a certificate for
the entire intermediate core.

For two finite sheets, use ordinary affine Rouche tubes for
F(d,k) and for the reconstruction. For the third sheet, write
`k=C^(-3)` and `tau=C^2 t`; the exact polynomials are
`C^9 F(d,C^(-3))` and
`tau^3-C^2 tau^2+d C tau-d`. Rouché gives one C-root
tube on each tested rectangle. The central proposal chooses a
cube-root branch, but neither its numerical value nor the
principal-branch convention is used as a root count.
On the stated rectangle d is neither zero nor -3/7, so the
constant coefficient of the reciprocal polynomial in C
does not vanish. For both ordinary tubes, the interval
containing `1-C^3 k` excludes zero; the two ordinary tubes
are also disjoint. The resulting distinct k roots exhaust the
original cubic, despite using a degree-nine chart for one
of them.

On each of the three sheets, three disjoint reconstruction
tubes count all triplet roots. The tests for positive moment,
mixed phase and real direct energy are invariant under the
common nonzero factor C^2. Therefore the reciprocal sheet is
tested in its bounded tau coordinates instead of boxing
large t roots. A leaf is accepted only when every sheet is
excluded. All inequalities are outward in binary64 and the
cover includes the stated decimal endpoints.

Replay `node verify-coorbital-mixed-reciprocal-sector.js`.
This author verification is a step toward joining the
intermediate coverage, not independent review or a general
six-body finiteness result.

## Two connections to the real axis

The same certificate now joins the upper rectangular sector to
the real trace through the two closed strips
`[-.432,-.430]+i[0,.001]` and
`[-.423,-.420]+i[0,.001]`. The replay checks every sheet on
both strips, including the exact real boundary. Reflection gives
the corresponding lower strips. This does not assert coverage
in the central interval between the two strips, which contains
the original degree drop.

## Lower connected band

The interval between the two real-axis connections is also
covered down to imaginary part .0001: the same algorithm checks
the entire closed rectangle with real part in [-.432,-.420] and
imaginary part in [.0001,.001], and its conjugate. This leaves
only the central strip below .0001 inside the local sector,
except the previously certified small degree-drop box.

## A seam rectangle around the reciprocal degree drop

The updated local quotient replay uses |1/k|<2.5e-7 in the
closed radius-1.4e-8 square at -3/7. Exact rational majorants
still put the normalised triplet in the regular chart.
The reciprocal continuation now joins that square to the
whole rectangle with real endpoints -.42857151 and -.42857135
and upper-height endpoints 0 and 8e-8. Run
`node verify-coorbital-mixed-reciprocal-sector.js --seam`.
It checks 173,543 rectangles (maximum depth 28) and transfers
244 only when wholly inside the local square, restricting to
its inward radius 1.39e-8. Reflection gives the lower half.
Every accepted nontransfer leaf is required to avoid the exact
degree-drop parameter, so that the original cubic degree count
applies. The rectangle does not cover the larger low seam by
itself; both side joins to the earlier reciprocal strips remain.
