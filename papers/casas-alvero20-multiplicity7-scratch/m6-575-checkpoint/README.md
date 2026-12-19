# Mask 575 at multiplicity seven: author checkpoint

Use a,b,c,d,e,f for H7 through H12 and r for H16. The leading
exterior scale is 1/6 and E is K X^12+sum(q_j X^j), q6=-1.
The first H1 equation forces the exterior residues r=f.

If f is nonzero and a simple E root, the residue equality is an
actual equality. Once r=f, the successive H1 leading forms are
-2(e-f)^2, (d-f)^3, 7(c-f)^4, and -5(b-f)^5, with respective
weights 8,9,10,11. Simplicity makes each forced equality actual,
so none is just a congruence. The final weight-12 equation is
1-6K(a-f)^6=0. Normalize f=1 and substitute K from this equation
and q0 from Q(1)=0. Q(a)=0 and H7(a)=0 then have a unit gcd
over F19, even allowing extension residues.

If f=0 and q0 is nonzero, zero angular witnesses are the exact
center. The same cascade applies and forces b=c=d=e=f=r at the
center and a exterior. Normalizing a=1 gives the incompatible
K=16 and K=14.

If f is nonzero repeated, normalize f=1 and impose Q'(1)=0.
The c=d=e=1 residue cluster has unit gcd of the (a,b) resultant
with the b-root condition, so it is empty without assuming
actual equality. For at most two additional exterior low
witnesses (among a,b,c,d,e), the 16 small saturated systems
give one live profile (a,b,c,d,e,f,r)=(4,1,0,0,0,1,1), K=14.
Its angular zero is not an E root and its root at 1 is double.
Because e=0, equality r=f would contradict the H1 quadratic.
Thus b must be one of the two distinct roots f,r. Both
partitions reject at the first digit by full-column-rank
systems using the extra divided difference.

Further repeated-root charts and the all-inner weighted sextic
are not yet covered. The raw inner output is not a list of
distinct admissible profiles: its degenerate collisions and
zero coordinates still need to be removed. The naive job
completed r<=3 but did not finish r>=4 in its budget. The
alternate factorization at r=4 removes the two spare root
coefficients via the first two Viète equations before Gröbner
elimination. Do not treat an incomplete projection as an exclusion.

## Further verified angular/small mixed strata
For f=0 and q0=0, exactly one exterior label among a,...,e is
impossible. The a/b-only branches contradict the leading q0/q1
respectively, and c/d only reduce to the unit weighted quadratic
or cubic ideals. For e only, the remaining inner quartic has three
simple profiles with nonzero constant. H1 forces r-f to have
valuation 1/3; this is precisely the inner root scale because
two distinct witnesses cannot have the same nonzero simple
residue. At that scale their residue difference is fixed; all
60 choices (including the cubic residue field) reject. With two
exterior low labels, the ten univariate projections are empty
after the same degree-two/three inner obstruction is applied.

When f is a nonzero repeated root and only c,d,e are additional
exterior labels, a,b are inner and q2 must vanish by the weighted
inner quadratic obstruction. Solving q0=q1=q2=0 and Q(1)=Q'(1)=0
fixes the high coefficients. The two bivariate root constraints
with q2=0 have unit sieved projection; d or e equal to 1 are also
empty. With e=d=f as exterior residues (with c varying), the
univariate projection and the explicit b extension towers show
no candidate common E/H7 root. Remaining extension reports in
these tower logs correspond to irreducible factors split by
another listed tower for the same rational base c.

## Remaining barriers and resumption
For f=0 with exactly three other exterior witnesses the residue
projection is now ten rational layouts. The two inner-root
layout has ratio 4 by the leading E/H7 difference. The affine
H1 forces the mixed depths in the candidate code. Use only
the conservative-offset variant: with exterior b, the inner
E row has generic lower weight controlled by q1 and may not be
normalized initially by its eventual value after the exterior
constraints. The four nonsquare (quadratic extension) placements
reject in that conservative replay. Other placements still
produce rank-deficient first-digit systems and are unresolved.
The nonconservative diagnostic does not prove their exclusion.

The all-inner sextic profiles through four distinct nonzero
labels have been saturated; the counts of live angular *patterns*
are 2,22,18,3 (not yet the count of individual residue profiles
or lifts). At r>=5, grevlex and F5B both stall within their trial
budgets on the four-variable factorized root equations; the
first word where a=0 is impossible because zero then consumes
at least two of the six roots. The most direct further route
is to eliminate the first two Viète coefficients at r>=5
or build a small characteristic-19 multivariate certificate.
The dense repeated-nonzero exterior chart is also open.
