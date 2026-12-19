# Ordinary triangle with four auxiliary edges

Author proof candidate for a generic positive mass divisor, conditional
on the previous exhaustive strongest-depth shape classification.
This is not an independent audit or a solution for all masses.

## Mass equation and roles

Write O,A,B for the literal ordinary triangle; E,F are the extra
auxiliary labels. In one auxiliary w class both extras are in the
two far z rows, and the two possibilities, up to exchanging the
rows, are both extras in A's row or one in each row. Write the five
masses as o,a,b,e,f, and L,T for the A and B aggregate far row
masses. Set S=L+T, x=T/S and

    h^3=a^2*L/(b^2*T), theta=h/(1+h),
    o^2=a^2*L/(S*(1+h)^3).

The signed cubic equations as in the three-auxiliary analysis give
these formulas with h the positive real cube root: the normalized
real conormal makes theta real, and the two cubed ray magnitudes
make theta and 1-theta positive. The normal, divided by U, is

    N_O=-1,
    N_A=1-theta+a*l, N_B=theta+b*r,
    l=(x-theta)/(2*L), r=-(x-theta)/(2*T),
    N_i=m_i*l or m_i*r for an extra in the A or B row.

These are also the logarithmic derivatives of the displayed equation.
The cubic is irreducible at L=0 by the valuation modulo three
(L depends on an extra independent mass); at S=0 the cubic
extension is unramified and 1+h generically nonzero, so o^2 has a
simple pole, and the square extension is irreducible. Also o^2
generates the cubic field: the square of the origin cannot be
rational since (1+h)^3=1+h^3+3h+3h^2. Thus the equation for o has
degree six. The finite samples in the witness suite give support
five and no opposite-equal normal pair. Any four-label projection
is dominant by the nonzero normal entries, and the sixth label
mass is free.

A duplicate positive-branch detector must have the same support.
Sending each extra mass independently to zero leaves all other
masses positive. This is impossible at an alternative origin or
far label, since the origin formula is strictly positive if all
other masses are positive and o<min(a,b). Sending both extra
masses to zero now shows that the origin is the strictly smallest
of the surviving three masses, hence the same origin. To fix
the row of a specified extra, evaluate its logarithmic derivative
at the no-extra limit; the derivatives for the two rows are
(b-a)/(2*a*(a+b)) and (a-b)/(2*b*(a+b)), respectively, hence
generically different.

## Strongest partners

The smaller literal triangle detectors and pure K4 possibilities
have normal support at most four. A source-free ordinary triangle
or sourced two-auxiliary triangle is also impossible on any triple
by dominance. The pure auxiliary rank-one partition and the binomial
from split two-pair auxiliaries cannot hold identically: they
either involve a free mass, depend on fewer than five labels, or
solve for o rationally. The usual four-cell equations have the
cells disjoint, so that o appears in at most one factor. The
previous zero-normal, K5/K6, and disconnected-ordinary exclusions
apply with the same hypotheses, avoiding any genericity assertion
on individual exceptional intersections.

For O3+A5 with an origin, all six labels are in the origin/far-row
model, with an additional extra in the displayed formula. Its
irreducible positive mass branch has full normal support
generically: the extra derivatives have the common factor
x-theta, generically nonzero, and taking a, respectively b,
to zero makes N_A, respectively N_B, tend to 1. It therefore
cannot equal a detector independent of the exterior mass. Without
an origin there is an aux-only opposite-equal pair, as also in
O3+A6 of type 4+2. In type 3+3 the normals in the outside class
are all nonzero and sum to zero. Our witness rules out any
three-entry subset with zero sum: its complementary two-entry
subset of the five supported entries would be opposite-equal.
The same argument treats a split ordinary six-edge group when
both triangles have zero normal sum: five supported entries
would split 2+3 (a single nonzero entry cannot sum to zero).

Sourced K4+A3 has support at most four; K4+A5/A6 has the
opposite-equal pair or the known centre contradiction.
K4+A4 uses the finite-field conic witness below. Other mixed
profiles with K4 plus an O3 end require the previous geometry or
a three-mass condition. For two O3 ends, one cannot be source-free
by dominance. The six-mass irreducible cubic from O3--A4--O3
and the O3--A5--O3 case depend genuinely on all six masses:
for the latter all five input masses genuinely affect the
squared origin formula (use the positive limits listed in the
pure-K4 audit). If its origin is free the formula also cannot
hold identically. The O3--A6--O3 witness below handles the
common-label case; the disjoint case already violates the two
centres.

There is an essential five-mass exception to the preceding
parameter-count check: the full auxiliary triangle case of
O3--A4--O3 has exactly the same mass equation as the both-extras
in-one-row detector. Use the conormal instead. In the notation
of the mixed-ten calculation, the ordinary triangle in w has
masses d,x,v at 0,1,-(x+y+h)/v (here h denotes the second
non-shared arm mass, not the cube-root parameter above).
The ordinary triangle in z has masses x,y,h all at the same
auxiliary leading w site. Their shared label is x; the sixth
label has zero conormal. Comparing the strictly positive
origin functions and their one-mass-zero limits as above
identifies d=O, x=A, v=B (up to exchanging the detector's far
rows); y,h are the extras. At d the normal fixes the common
scale U, since d participates only in its w triangle and has
no auxiliary contribution. The local w force at v has only the w-triangle and the
auxiliary residual in its row (the z triangle is at a different
depth in this column). This gives the same expression
N_v/U=theta-(x-theta)/2 as the one-row detector (with T=v).
In particular theta is real. Its z column is source-free, and
the two directed cube equations with the same far-row ratio
then determine the same positive theta and 1-theta.
The auxiliary product at x is the same as in the one-triangle
model after normalizing U. Indeed the total degree at v is
known, there is no z-triangle contribution there, and its
auxiliary term fixes the product at x via the known opposite
ratio of the w sites. Thus the extra ordinary degree sum at
x supplied by the z triangle is zero. Its three ordinary
residues sum to zero because the unsourced exclusive column
forces them proportional to cyclic differences. Two incident
residues summing to zero then force the third residue zero,
contradicting a strongest edge. This rules out the duplicate
mass equation even on the both-extras-in-one-row surface.

## Exterior distance obstruction

Suppose the strongest pole has just the matching five-label
detector. At its normalization gamma, the five common absolute
w sites have nonzero leading coefficient W at depth -2*gamma.
The sole exterior label p has at that depth the coefficient
minus W times the core-to-exterior mass ratio, by w centre.
In particular all its w differences to the core have depth
-2*gamma. Its auxiliary order is strictly lower than gamma,
so its z absolute depth is strictly greater than gamma.
Consequently every edge from p to a far row has depths
(gamma,-2*gamma) and a pole in its squared distance.

If some edge to p had positive ordinary order, its unique
possible core endpoint would be O (the only core label in
the z origin row). At p, its fixed A equation forces an equal
order auxiliary. The z force at p would then require the
leading ratio w_p/(w_p-w_O)=-2 by the ordinary/auxiliary
derivative factors of the two cancelling terms. But the ratio
from centre of mass is core mass/total mass, in (0,1).
Thus exterior distances never vanish at this strongest pole.
On a complete normalized positive-dimensional fibre any
exterior zero would give positive strongest order and hence
the same detector, which we just excluded. The exterior
distance functions must be constant on that curve, since a
nonconstant rational function on the complete curve has a
zero. This contradicts the required pole at each far row.

## Exact arithmetic traces

The K4+A4 conic trace is the same as the prior three-auxiliary
witness: use the extra N/m entry for z_A, barycentre for z_C,
and quadratic moment for t=z_B. The witness removes collision
factors only when O is the original origin and the extra label
is an original extra attached to a candidate label of the same
original far row. Assign to all candidate far labels the
original two row coordinates (fixed by that extra and the
centre of mass). The conic then vanishes by the original z
moment, so it has the corresponding linear factor identically;
the factor represents a collision of two candidate ordinary
labels, either A with one of B,C, or B with C. These divisions
are therefore made before lifting nonsingularity, and the
remaining conic degree and gcd tests are over F_1009.
For the two-triangle A6 test the sole zero-normal position
is either the common label or an ordinary arm (the extra
entry cannot vanish). The prior degree-three cleared system
covers every permutation in both types. Lift each witness
through the two defining mass equations by their nonzero
Jacobian in h,o; the monic finite quotients from the conic
or first equation preserve their degree. The Bezout/rank
nonidentity consequently holds over the generic mass field.
