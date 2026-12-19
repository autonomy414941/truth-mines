# Mask 798: critical zero normalized constant

Author checkpoint only. This excludes the full e=0 residue
chart when the critical constant q0 is zero, irrespective of
whether H11=H16 are actual aliases. It also excludes the
e=1, d=u=0 residue chart if H11=H16 are actual aliases.

At e=0, H1 forces r=0 in residue but not in characteristic
zero. Eliminating H1's linear term from E(0) by subtracting
2H1, the next residue forces u=d or u=-d. At least one of
b,c,d is nonzero (the all-marked-inner chart was handled
independently). If d is nonzero, use d=1; the root equation
at d solves K from Q(1)=0 because q0=0. The equations at
b,c construct an exact univariate projection resultant;
for c=0 or 1 use the separate polynomial in b. If d=0 and
c is nonzero, orient c=1 and use the same separate univariate
calculation. If d=c=0 and b is outer, orient b=1 and Q(1)=K
is impossible. The native field extractor checks every
surviving profile, including the factor of degree 106.

In the normalized lift, zero-residue marks may occur at
the exact center or at noncenter roots, with the maximum
number determined by the zero multiplicity. Nonzero
repeated residues use partitions independently and exact
divided differences on split placements. The counts in
the e=0 lift log are 165 leading inconsistencies, 230
full-rank lift inconsistencies, and 28 first-digit
rank-deficient charts. Every one of the 28 has
(b,c,d,e,u,r) residual (0,0,1,0,1,0), q0=0, K=14.
The root 1 of Q is simple, so u=d is an actual alias.
The H1 linear term is 12(r-e) after division by 19.
Under r=e and u=d the quadratic H1 term cancels identically,
and with b,c,e,r inner, the cubic equals 6d^3 in residue.
Thus H1 forces r-e to have valuation 3/7, so its contribution
to quadratic terms is higher than 3/7. In E(0)-2H1 the
linear term cancels and the quadratic cancels under
r=e,u=d, while the cubic coefficient is
(14-2)*6=15 modulo 19 times d^3. This would give E(0)
valuation 1+3/7, contrary to its required valuation
at least 12/7. This removes the rank-deficient charts
without assuming anything about fractional lifts.

At e=1 with d=u=0 and actual r=e, the third compatibility
forces c=1 or c=1 +/- sqrt(3). The latter give no valid
placements in the field atlas. There are three c=1
profiles; all actual root partitions are handled with the
normalized H1 and E differences, including double residual
roots at 0 or 1 and the degree-12 profile. The choices
fail either at leading order or the first exact lift digit.

Not covered: e nonzero and coincident nonzero witnesses
that split into distinct actual roots (in particular r/e,
u/d, or other group-alias failures at repeated roots).
