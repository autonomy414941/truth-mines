# Degree 20, multiplicity seven: m=4 mask 2255 author checkpoint

This is an author-computed scratch cover, not an independently verified
submission. The other three m=4 masks and five higher-index masks remain open.

Combine with the m4 initial checkpoint. For the remaining exterior charts,
the projection uses the low-witness equations and Q(b)=Q(c)=Q(d)=0 for
nonzero b,c,d. For 2255 the H1 first form gives s=5r+15d. The gcd of
XQ(X) and (5X+15d)Q(5X+15d) handles all exterior pairs without requiring
a common full splitting field. See the two export logs and the projection
script, with repeat-test run separately on the three double-root charts.
The two-outer input includes the exceptional branch b=1 of the three-outer
projection. The repeated charts require the positive-residue pair to obey
the divided difference in addition to the two evaluations if two
actual roots are used. A double residual root allows at most two actual
roots counted with multiplicity. The repeat test processes 118 layouts
over the needed residue fields; 112 reject at digit 1 and six at digit 2
with full normalized Jacobian column rank.

The projection excludes the remaining regular simple charts via H1 at
second or third weight except four rational nonsingular lifts
(reject at digits 2/3), the all-but-7 true alias layouts (resultants/gcd),
and two singular pivot layouts at (b,c,d)=(0,15,1). For their first
layout (r,s)=(0,15), adjoining H1 restores full rank; all six possible
u Frobenius orbits reject at digit 1. For (r,s)=(1,1) the simple
residue forces r=s=d=a as actual aliases. H1 second form is
proportional to (c-u)(7(c+u)+5d). The alternative u=2d-c=6 is
not a root (unscaled Q(6)=3), so u=c is a true simple alias.
The first and second forms now vanish identically modulo 19,
and the cubic of the exact H1 evaluation is 11, independently
of any corrections of positive scaled valuation. The test
covers arbitrary ramification, not just the discrete-grid lifts:
a full rank normalized residual derivative forces earlier
fractional corrections to vanish, and can be reapplied after
subtracting the unique preceding integer-digit lifts.
