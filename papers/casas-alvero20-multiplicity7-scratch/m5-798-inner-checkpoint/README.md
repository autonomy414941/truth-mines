# Mask 798: all marked witnesses inner

Author-side calculations only. Combine with the shallow and
simple-critical checkpoints. This excludes the branch in
which all the marked displacements have valuation >1/7
or are the exact center. The 1/7 exterior branches with
zero normalized constant or a repeated marked residue are
not included.

Let s denote the minimum positive valuation among the
strictly interior nonzero roots of E = f(1+X)/X^7.
There are such roots in this branch: at the 1/7 scale Q0=0
(otherwise every marked center residue would already be the
exact center), and the residual polynomial is X^5 times a
separable degree-seven binomial. The original multiplicity
is exactly seven, so the five inner roots of E are nonzero.
Triangular Hasse descent makes their leading polynomial a
quintic psi(X)+q0, with psi as in the critical chart.
The top X^12 term is now of strictly higher valuation.

H1 first forces r=e at the residue level. The exact
E(0)-2H1 constant has valuation two and coefficient 9
after division by 19^2; its linear terms vanish modulo
19^2. Consequently s<=1/2 and, for s<1/2, H1's quadratic
residue relation (u-d)(u+d-2e)=0 holds, even before deciding
whether r and e are actual aliases. If every low mark has
residue zero, this also forces u=r=0; the quintic must
then have nonzero constant to allow a minimally valued
root, forcing all marks to be exact centers (impossible).
Thus at least one low mark can normalize the profile.

With r=e as an actual alias, E(0)-14H1 has no quadratic
part modulo 19^2 and has constant coefficient 11 after
division by 19^2. This implies s<=1/3. For s<1/3,
if u=d is also an actual alias, the two cubic relations
force c=d=e, reducing to the existing integer resultants
when the residues are simple. The reflected branch with
nonidentical residues cannot occur: its projection is
the K=0 version of the critical simple calculation,
including e=0 and d=0 or u=0 cases. In the double-root
quintics, the cubic of E(0)-14H1 is nonzero so s<1/3 is
also impossible when r=e; the zero-constant exceptions
are resolved below. The only regular digit lift is s=1/3.

The low atlas used grevlex/lex checks and a separate
projection via q1, field factorization, and triangular
gcd for e!=0,d not 0/1. The d=0,1 special charts use
small lex bases; quadratic and cubic extensions of the
rational residue charts were both replayed. For s=1/3,
K=t^3/19=-11/T3, where T3 is the cubic of E(0)-14H1
modulo 19 after the alias. The exact normalized lifts
exclude all regular profiles; the two apparent singular
pivots need the first nonzero H1 row after the u=d alias.
The two double-root profiles with r=e, and one simple
zero-constant profile, are handled by explicit partitions
with divided differences where required, or leading
inconsistency. The remaining actual r!=e double-root
profile and the other zero-constant profile have at most
two actual marked noncenter roots if s<1/2. Their 40 exact
integer bivariate resultant gcds are constant, with the
distinct-root cases tested by the divided difference.

Finally for s=1/2, r=e would give the earlier constant
contradiction, so r!=e. The same quintic low atlas,
before placing u, gives precisely the double-root profile
with d=e=b=1 or the simple-zero profile with b=1 and
c=d=e=0. The u values excluded by the angular constant
relation are omitted; the remaining placements give 48
exact lifts. The 40 digit-one and eight digit-two
rejections are full column rank. This eliminates the
inner branch but not the exterior degenerate charts.

As a separate small calculation, m5_anchor_only.py checks
the chart with only H7 outer among the low marks for
799/2207/575/895. Each final integer gcd is one; this does
not eliminate any of those four masks.
