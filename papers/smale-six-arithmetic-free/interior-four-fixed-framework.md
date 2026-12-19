# No physical curve can carry four fixed positions

Author proof, no independent review. This improves the previous
four-fixed-body arguments: there is no further requirement on
the two remaining bodies' fixed distances. Hence any distance
closure by successive two-circle intersections that fixes four
labels is enough to exclude an infinite fixed-mass six-body
physical curve. This applies for arbitrary positive masses.

Fix the four distinct positions in a direct-isometry gauge
and complete the same algebraic physical arc. Their z and w
coordinates are two lists of distinct constants, because they
are real positions in this gauge. If the curve is nonconstant,
some coordinate of the remaining P,Q has a pole at some place;
otherwise all positions would be constant.

## Allowed poles and their common finite column

Suppose only P is unbounded. Its forces are regular at all
fixed sites except possibly one: if it has two pole columns,
all are regular by the squared metric; otherwise the only
exception is equality in its bounded-column limit. The finite
Q can have vanishing squared distance to at most two fixed
sites, at most one in each column. Therefore some fixed row
has both regular interactions and forces the centre bounded,
contrary to the lone pole of P. Thus both P,Q are unbounded.
For each of them at most one fixed site can have a nonregular
force, so a fixed row forces the centre bounded in both columns.
Their mass-weighted poles therefore cancel in each column.

If both columns have poles, P and Q have opposite weighted
leading coefficients in both; thus their coordinate differences
have poles in both columns. All P force terms (fixed sites
and Q) are then regular, since the inverse cube decays faster
than either growing column numerator. But P's corresponding
right-hand centre term is unbounded. Thus only one column
has poles, say z_P=Z and z_Q=c*Z+O(1) where
c=-m_P/m_Q<0. Both w columns are finite.

If any fixed-site interaction is unbounded, the centre's
boundedness forces both P,Q interactions at that site to be
unbounded. This requires their w limits to equal the fixed
site's w. Otherwise all fixed-site interactions are bounded.
The P z row then has only the mutual Q interaction to balance
its pole; after dividing by Z, it yields
m_Q*(c-1)*r_PQ^(-3)->-1. Consequently the mutual squared
distance is bounded and nonzero in the limit, and because
z_P-z_Q has a pole, w_P-w_Q tends to zero. In either case
write W for their common finite w limit.

## Compare the leading weak column at the fixed rows

For at least three fixed sites j, w_j!=W. At each the
squared metric to P is asymptotic to Z*(W-w_j), and to
Q it is asymptotic to c*Z*(W-w_j). Thus the leading
correction to the fixed w row from P,Q is a nonzero
coefficient times Z^(-3/2). In a common square-root
scale, the leading coefficient is

    (W-w_j)^(-1/2)*( +/-m_P +/- i*m_Q*|c|^(-3/2) ),

where the signs include the distance branches and a
choice of the site square root. The coefficient cannot
vanish because the two summands are in perpendicular
complex directions and have positive magnitudes.
Here the sign of c justifies the phase i even though
the common Z scale is complex. In each fixed row the
other forces and position are constant. Taking limits
gives the same constant centre limit in these rows,
so the leading correction above must be identical for
all those sites. Squaring a common nonzero coefficient
reveals that its product with (W-w_j) has at most two
values (the two squares of +/-a +/-i*b). Three distinct
w_j cannot satisfy this. Contradiction.

This argument uses the force equations at the fixed
rows, does not assume that a pole is physical or that
signed distances have global positive signs, and needs
no classification of the finite collision type. Its
direct use is limited by the availability of four
fixed positions, not merely a four-body support at
one place.
