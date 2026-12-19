# Mask 447 (m=6), current scratch checkpoint

This is an open research backup, not an independently audited certificate
or an intended public PR. The previous directory contains the provisional
coverage of masks through m=5. This is the only remaining exact-
multiplicity-eight mask, not the whole degree-20 problem.

Working normalization: slope r=1/5, low ratios a,b,c,d,e,f corresponding to
H8 through H13, high ratios g,y for H15 and H16. The normalized outer
polynomial is Q(T)=lambda*T^11+T^6+q5*T^5+...+q0. The leading H1 equation
forces y=f as residues. If f is nonzero and simple, or f=0 and Q(0) is
nonzero, this is an actual alias, and the next H1 term gives
7(g-f)^2-5(e-f)^2=0. In the g=f case the next powers identify H12,
H11 and H10 as well. The H9 ratio b is NOT forced to coincide: the
degree-five term and the constant 19^2 have the same valuation. Its
equation and the root/H8 gcd reduce the branch to a single rational
candidate, excluded by a digit. See mult8_m6_aliased_base.py.

For f=0 and Q(0) nonzero, the nontrivial progression is normalized by e=1
and g=+/-6. The bivariate eliminations use resultants of degree 2358
and verify five extra interpolation points. Native replay and direct
digit checks handled the 47 rational layouts and two quadratic field
layouts. The q3 condition is a cubic; evaluation and root tests use the
source field, not a floating approximation.

For a=0, Q(0)=Q'(0)=0 is necessary because the H8 witness is a genuine
noncentral root. If some low marker is outer, the f nonzero cases and
simple nontrivial progressions are controlled by the lower-degree
bivariate resultants in the *_a0_* scripts. The final ambiguous f=0
chart gives an inner weighted quartic and exactly two possible normalized
lower profiles; 232 exact mixed-scale layouts were inconsistent. If
all six low markers are inner the local polynomial is instead a sextic,
and this is still an open component of the work.

For f=1 and a outer, fix e and the progression g=1+k(e-1) with k=6 or
13. The repeated-f chart uses Q(1)=Q'(1)=0 in place of the progression.
Set R(T)=sum_{j>=2} q_j*T^j. The constraints at the fixed roots solve
q0,q1,lambda linearly; the two-by-two denominator Delta(e) is univariate.
Then E(c)=0 solves q3=z linearly when its denominator is nonzero.
The remaining H9/H11/H8 constraints are bivariate resultants in e,c.
The large generic projections completed (one degree 29326), and
intersecting with the H8 projection sharply shrinks the squarefree
candidate set. Primary replay uses mult8_m6_f1_coeff_replay.cpp with
mult8_m6_f1_coeff_pair.cpp and the corresponding projection factors.
Some finite branches with c equal to an anchor are processed separately.
Special e=0 or g=0, Delta(e)=0, and the exceptional H10 denominator
must not be silently omitted or treated as ordinary generic profiles.
A compiled F19^2 scan provides additional sample checks, not coverage
of arbitrary residue fields or of its rank-deficient systems.

All-low-inner profiles are normalized for a weighted sextic. If the
H13 ratio is nonzero simple (or zero absent from the sextic), the
rho<1/2 analysis uses eta=F^5/19, x=F and u=19/F^2, where F is the
chosen inner shift. Implicit elimination followed by projection to the
cokernel gives a three-column first-order test. At one explicit branch
the x column vanishes but eta/u remain independent; min(v(eta),v(u)) is
strictly below 2*rho, so the quadratic error cannot interfere. The
rational boundary cases at rho=1/4 and 1/3 are handled by lagged
scale-digit tests. The larger-scale rational test produced 16 initial
integer or half-step corners before higher-step follow-ups. This log
does not certify completion of all higher-scale or nonrational sextic
profiles.

Reference comparison: Massri v6, arXiv:1806.09561, Theorem 7.9 covers
multiplicities at least eleven for degree twenty, not the exact cases
studied here. Theorem 7.10 is a separate three-selected-witness result.
No claim here that the characteristic-zero case is settled or that
existing positive-characteristic comparisons prove these lifts.
