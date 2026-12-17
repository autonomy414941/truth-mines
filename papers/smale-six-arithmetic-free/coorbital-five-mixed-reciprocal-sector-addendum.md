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

## Exact connection of the degree-drop region to both side strips

The earlier tiny reciprocal seam can now be bypassed. Let
`d0=-3/7`, `e=1/k`, and choose `u^3=d0 e`. Rescale
`tau=C^2 t=s z` with `C^3=e`, `s^3=d0`, and `u=Cs`.
The reconstruction is then
`z^3-(u^2/d0) z^2+(d/d0)u z-d/d0=0`.
On |d-d0|<=1/40000, the reverse quotient polynomial has exactly
one small e root with |e|<(1/20)^3/|d0|. Two separate k disks
account for the finite sheets, including the exact degree drop,
and their reconstructions have Re(1/t²)>0 throughout. Away
from d=d0 the small e root is nonzero; its inverse is disjoint
from both finite k disks and counts the third sheet.

The reverse polynomial gives a unique analytic d(u³) on
|u|<=4/25, with |d-d0|<3/1000 and real coefficient symmetry.
Rouché against z³-1 places the three z roots in disjoint
radius-3/20 disks at the cube roots of unity. Across the larger
u disk none of the associated energy denominators vanishes.
This bounds the complexified real energy E(u,v) on the
bidisk with v independent of u and with v=conj(u) on the
physical slice. The definition is the same cyclic reciprocal
normal and real alternating edge sum; common rescaling from
t to z does not change whether E vanishes.

The exact symmetries give a stronger condition than a
numerical energy interval at each rectangle. If zeta is a
primitive cube root of unity, u->zeta u rotates all z roots by
zeta² and cyclically permutes their labels, preserving E.
Conjugation swaps the two nonreal central labels and negates E.
Consequently coefficients of E(u,v) have indices differing
by a multiple of 3 and satisfy c_ab=-c_ba. This is an exact
all-orders consequence of the symmetries, not inferred from
the Taylor truncation. For a>b, the factor
`(u^a v^b-u^b v^a)/(u^3-v^3)`
is a sum of (a-b)/3 monomials of total degree a+b-3. Hence
E has factor u³-v³; the exact degree-16 jet and the bivariate
Cauchy tail bound show that its cofactor cannot vanish for
|u|,|v|<=1/20. The leading absolute lower bound is above .408,
and the sum of variation and the tail is below .045.

Thus the necessary real-energy equality on the reciprocal
sheet forces u³ real and then, by uniqueness and real
coefficients of the recovered d branch, d real. The previously
verified real-axis result handles those parameters separately.
Run `python3 verify-coorbital-mixed-reciprocal-cauchy.py` to
check the exact root contours, field jets, tail estimate and
inscribed rectangle at the join. This proof does not require
the earlier tiny seam replay.

The three complementary rectangles are checked by
`node verify-coorbital-mixed-reciprocal-sector.js --outer-seams`.
They take 5,851, 6,625, and 1,255 tests, respectively, at maximum
depths 23, 25, and 17. Together with the inscribed rectangle
of the new exact disk they cover the entire previously omitted
low sector between the two old real-axis connection strips.
