# Complete eleven-slot local rounding at maximal support

For four prescribed unit pairs and three ports, the forest support
bound limits an extreme's positive residual support to fourteen edges.
The earlier real seven-/nine-slot results settle all eleven-slot
unit-containing faces by unit-chain reduction. The half-integral,
two-factor, twelve-edge and thirteen-edge proofs cover every smaller
support. The computation below finishes the fourteen-edge case and
therefore all real eleven-slot local points. This holds by convex
combination of the extreme-point laws; weights need not be rational.

Suppress degree-two paths in each unit-free support while retaining
pure cycles separately. The degree surplus is six, so the kernel has
at most six vertices. Kernel loops must be odd and have length at
least three; among parallel threads at most one can have length one.
The Birkhoff reachability test and the degree-rank bound reduce the
11,894 thread presentations to 7,917 distinct presentations before
the uncolored quotient and 2,377 uncolored support graphs.

On every surviving graph the affine degree-one region has dimension
three. The all-pairs cut must be tight because the forest projection
has z(E)=3, so on the positive support span there are three independent
active cut equations including this one. The all-pairs cut has eight
slots. Enumerate every independent triple of possible cut normals
on four, six and eight slots including one such eight-slot equality.
If some eight-slot equality already holds identically after the
degree equations are eliminated, allowing all triples is safe.
Use exact integer Cramer intersections, discard nonpositive weights
and recursively label prescribed pairs and ports; verify all required
union cuts, the all-pairs equality and full active rank. This produces
11,434 normalized presentations, 7,593 weighted orbits, and
17,440,128 fixed-port/fixed-pair labeled points. The numbers of
orbits with denominators 4, 6, 8, 10, 12 and 14 are respectively
3,852, 2,630, 872, 227, 8 and 4.

The law fixture is checked by a standard-Python exact-rational and
integer replay for each representative. The complete regeneration
independently reconstructs the expected key set and checks equality
with the law fixture. A missing representative must be rejected.
Connectivity, parity and subdivision-stable charges are checked
edge by edge. The [tight-pair structure](eleven-fourteen-tight-pairs.md)
suggests a recursive route beyond the finite result, but the
[fixed-law obstruction](tight-pair-fixed-law-obstruction.md) shows
why the recursion cannot simply lift an arbitrary compressed law.
No unrestricted metric TSP result is claimed.
