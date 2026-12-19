# Complete the nine-edge hub appendage exclusion (922)

Author proof, not independently reviewed. Hubs A and B have
separation d and two common fixed-radius satellites. The
remaining bars A–P and P–Q have fixed positive lengths a and
ell. Continue the zero-place and infinity bounds of the
previous 922 notes. The sign and phase refinements of those
notes are not needed beyond their bounds and nonvanishing
of BP at d=0.

The varying BP signed distance must have a zero on the
complete normalized physical curve. It cannot have a zero
at d=0, by the zero-place proof. At a finite nonzero d, both
common satellites are finite in the algebraic hub frame,
and BP zero together with AP fixed forces P finite by
two-circle projection. If Q had a pole, its bar to P would
make its other column tend to that of P, distinct from the
corresponding A column because AP is fixed positive and P
is finite. Then A's forces are all regular despite the
single centre pole, impossible. Thus Q is finite. At B the
only other possible zero is BQ, since the common satellites
have positive fixed radii. One zero is impossible; if both
BP and BQ vanish, they must share a coincidence column as
in the finite-site force comparison in the 7-edge notes
(opposite single-column zeros cannot balance both forces).
That would make the fixed P-Q distance vanish. Hence no
zero of BP at finite nonzero d.

It remains to exclude a zero at d=infinity. Both appendage
coordinates are O(d) at every infinity place, by the
symmetric residual note's uniform bound (the proof is
phase independent). Fix a place at which BP tends to zero.
Since AP is fixed, the two scaled limits of P are either
(1,0) or (0,1) in (z/d,w/d); exchange columns to use (1,0).
At B the w force from P grows strictly faster than d,
and the other known forces and centre are O(d). Therefore
BQ also vanishes, with at least one of Q's scaled limits
equal to 1. The fixed P-Q bar says Q matches P in at least
one scaled column. If z_Q/d != 1, these two requirements
would force w_Q/d both 1 and 0. Thus z_Q/d->1. If w_Q/d
were not 1, then z_Q-d=o(1/d) by BQ zero and likewise
z_P-d=o(1/d) by BP zero; their mutual squared distance
would vanish because w_Q-w_P=O(d). Hence Q tends to the
scaled B corner (1,1), and its fixed bar to P gives

    z_Q-d ~ ell^2/d,

since z_P-d=o(1/d) and w_Q-w_P~d.

Measure orders in powers of 1/d. Let k>0 be the BP
distance order, j>0 the BQ distance order. At B the
w growth orders of their forces are 1+3k and 1+j,
respectively (the latter follows by substituting
w_Q-d = r_BQ^2/(z_Q-d)). Hence j=3k. In its z row the
Q force order 3j-1 cannot exceed both d order one and
the P force order k-1, which is strictly smaller.
It follows that j<=2/3. In particular w_Q-d has order
2j-1<1.

At any L satellite (z/d->0,w/d->1), the Q squared
distance diverges, because its z difference is
asymptotic to d and its w difference has order
2j-1, dominating the satellite's O(1/d) correction
from d. The corresponding w force is O(d) or less.
At any R satellite (z/d->1,w/d->0), its z coordinate
is d-b_i^2/d+O(d^-3), so the Q squared distance
tends to the positive value ell^2+b_i^2. That w
force too is O(d). In the Q w row, the A distance
diverges, P-Q is fixed, both satellite terms are
therefore O(d), and the centre term is O(d).
But the B force has order 1+j>1. Contradiction.

Thus BP has no place to vanish, excluding the type
922. This argument needs no common-phase assumption
and does not carry signs of complex distances
between the places.
