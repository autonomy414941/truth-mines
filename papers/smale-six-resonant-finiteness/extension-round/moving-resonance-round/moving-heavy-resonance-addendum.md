# Moving-heavy extension: two resonant arcs through the quarter point

This is an audited extension of the v4 physical proof candidate, not
a new peer review of v4, a claim of priority, or a result on arbitrary
positive masses. Normalize one heavy mass to 1. Write the other
weights as b,c,l1,l2,l3. The candidate holds under

    |b-1|, |c-1/4|, l1, l2, l3 < eta_mov,
    eta_mov = 2^(-(2^(2^42)+1)),

with all masses positive algebraic, and some finite place at which
the first three masses and every nonempty sum of them are units,
and the last three valuation orders are a common positive multiple
of (1,6,35). The explicit cutoff is intentionally overconservative.
The unit-sum condition, rather than the residue values or prime-field
square classes, is what matters in the arithmetic pole lemma.

## Arithmetic pole reduction is unchanged

Every full-depth integer comparison depends on zero valuations for
the fixed triple, not their values. The free-auxiliary, ordinary-cycle
and mixed tests are unchanged. The mixed test uses the omitted
label's weighted centre and auxiliary cap, so it needs no coefficient
hypothesis. An auxiliary-only graph violates the fixed subset-sum
unit condition. Thus at any singular leading place the fixed
ordinary triangle occurs, whether or not it satisfies any
finite-residue resonance. Its pair joining the two heavy labels
of masses 1,b has a zero. Select a pole of that distance at a
different place. There all distance reciprocals are bounded and
all coordinate products are regular. The two large labels 1,b
cannot be in any one finite-distance block. The physical U is still
constant on the algebraic signed component, with uniform upper
bound U<300 and U^3>=A^3/M. The latter has lower limit 3/2.

## Checking leading residues rather than treating heavy masses as constants

If feasibility persists at arbitrarily small positive box radii t,
the necessary real semialgebraic block relations admit a Puiseux
branch on which b,c have order zero and residues 1,1/4. This is
a second valuation; the finite place above has already done its
work and is not imposed on this branch. On every such branch:

* The attachment classification, finite middle bond, single-sided
  critical torque, two-plus-tail formulas and exact divided signed
  forces use the masses themselves over a characteristic-zero
  field. None requires the equality of the two large masses.
  Positive inertia bounds are obtained only from a physical point
  of the source component, and persist as inequalities on U.
* An honest four side containing just one large mass can even
  reduce to an exactly unit heavy mass: divide every mass of
  that block by its heavy mass h, and every position and signed
  distance by the positive cube root of h. This retains lambda=1
  and rescales its energy by h^(-5/3); h has residue 1.
  The two-heavy analysis uses Dziobek with the exact variable M
  and c_i=m_i alpha_i. The possible order-zero sums of positive
  mass terms remain nonzero. Weighted inertia and the pole,
  zero and binary branches use just orders, exact Dziobek
  differences and positive leading masses, also in the equal
  light-scale subcase. A binary limit is defined by comparing
  the leading cube to the residue of M, not by asserting the
  equality as functions. In particular A1+A2<0 in that branch
  is still the exact consequence of r^(-3)-M^(-1) having
  positive order. The two-heavy nonbinary corner equations
  contain the heavy masses only through their residues and the
  leading M; the exact stress identities hold before taking
  those residues. The three-halves light-scale branch uses
  I0=ab/r and A/Q=v^3/(a u^2)>0 with a the positive residue
  of the appropriate heavy mass. The bounded corner still gives
  R=1+-3sqrt(3), and at the specified pair of residues its
  energy cube is at most (28+6sqrt(3))/80 <3/2.
* The three-extremes torque (T) has coefficients
  sigma_i+i rho^3 tau_i with real positive rho and signs +-1.
  In the single-fixed-extreme case the heavy coefficient has
  positive order-zero magnitude, so the two light x-orders are
  the same -d_B,2d_C. In the two-fixed-extreme case put a,b for
  their leading masses, use x_H=1, and observe that the opposite
  ratio tends to zero. If the light x-order is below 2d_L, the
  two heavy torque terms cancel; their leading relation gives
  x_Q=(b/a)^2 and the light order -d_L. If its order is 2d_L,
  the leading x-centre gives x_Q=-a/b. These give the same
  residues 1/16 and -4 as before. Neither equals 1, so each
  pair x-order supplied to the exact four QF_LRA checks is
  unchanged. The sign restriction in the large-light partial
  case depends only on the positive leading values a and
  b times (b/a)^2, as before. Exact x-force rows and only
  differences of the extreme y-rows suffice for the check.
  The heavy force residue cubes are b(1-(b/a)^2),
  a(1-(a/b)^2), or a+b, giving 15/64, -15, or 5/4,
  respectively. The fixed-tail heavy cube is its residue
  1/4. All resulting energy gaps are strict at the parent
  physical lower limit, exactly as in v4.

These observations do not treat a restricted family of real
light ratios or require a leading coefficient of any light
mass to be distinct. They keep the Puiseux/SMT interfaces of
v4 rather than reusing an equality of the heavy masses.

## Explicit cutoff and preservation of the small-block estimates

In certified-common-cutoff.md allow b,c to be variables and add
the four affine strict inequalities for t around b=1,c=1/4.
There are two placements of the big heavy label on the four
side. For each placement the two honest and three partial
templates are unchanged except for their actual variable masses.
The inputs have at most 39 quantified real variables, degrees
at most 6, integer coefficient l1 norm at most 3381 after positive
denominator clearing (the maximum is 6+15^3 from MU^3-A^3).
The exact polynomial budget was recomputed even with the signs
held as formal variables; instantiating them to +-1 cannot
increase it. The same full-minor projection has univariate
log norm at most 2^(8*2^39)=2^(2^42). Preclusion on some
sufficiently small interval, just checked by the residue audit,
therefore extends all the way to the stated explicit eta_mov.

The low-rank and small-block inequalities do not present another
ineffective threshold. For t<=2^-24 all fixed units lie in the
interval about 1 and the third mass lies within t of 1/4. In
the collinear decomposition retain the gap delta=5/64, R<6,
and use a lower individual fixed mass 1/5. The heavy-cut
error is then at most 40(12t+3t/delta^2)<1/6 after subtracting
and dividing by the heavy separation when it is >=1/4.
This gives its squared modulus <2, after which its inertia
contribution is at most 2ab/(a+b) for the two actual fixed
weights. Bounding each at the upper endpoint and adding 432t
retains the bound 41/100. For shorter heavy separation use
the direct bound (1/4+t)/16+432t. With at most one fixed mass,
the bound 144*4t<1/100 is unchanged. Complete rank-zero blocks
and partial triples satisfy the same two numerical bounds
using their exact energy formulas, t^(2/3)<1/2048 and
(1/4+t)^(2/3)<2/5. At most two finite blocks contain a
fixed pair; the combined upper bound is 83/100<1. The
physical lower bound is again >1 for the whole box
($A>=3/2-O(t)$; concretely
A>=b+c+bc>(1-t)+(1/4-t)+(1-t)(1/4-t) and M<=9/4+6t,
which gives A^3>M). All used rational margins are replayed
in the companion symbolic check.

## Real resonant arcs and the old sufficient criterion

In particular take s positive rational close to 1, and either

    (1,b,c) = (1,s^2,s^2/(1+s)^2)       [harmonic resonance]
    (1,b,c) = (1,s^2,s^3/(1+s^2)^2)     [cube resonance].

The first obeys 1/sqrt(c)=1+1/s, and the second obeys
c^2(1+b)^4=b^3. They are distinct for s != 1 since
(1+s^2)^2-s(1+s)^2=(s-1)^2(s^2+s+1).
For any rational prime p not in {2,3,5}, rational s of unit
residue 1 can be chosen arbitrarily close to (but not equal to)
1, e.g. 1+p/k through integers k prime to p. The masses have
residues (1,1,1/4). The possible nonempty subset sums are
therefore units; control of the three light orders is independent.
This makes both families nonempty despite the tiny proven window.

For the harmonic family the nonzero Tomar §7.3 projective witness
works for every positive rational s and any fourth mass d. Choose the
first three coordinates mass-centred with cycle differences

    X_12=s,    X_23=-s^2/(1+s),    X_31=-s/(1+s),

and X_4=0. In the indicated orientations take P_ij=1/X_ij
with P symmetric under reversing an edge; take P_i4=0.
Set the drift projective parameter to zero. Indeed
X_ij^2=m_i m_j on this cycle. The cyclic weighted force
m_i m_j P_ij^3 X_ij and drift flux
m_i m_j P_ij/X_ij are identically 1. Therefore all four
force rows and all three cleared drift rows vanish.
The three cyclic cocycle terms result from the sum of the
reciprocal values of A_ij=P_ij^2 X_ij; that sum is
X_12+X_23+X_31=0. Every triple involving label 4 has at
least two zero A terms, so all four cocycle rows vanish.
The coordinates are not all zero and the coefficient vector
P is nonzero, exactly as required in the projective
closure, not an actual open C4 solution. The symbolic replay
checks all 11 rows without specializing s or d. Hence this
branch lies entirely in Tomar's explicitly exceptional
polynomial locus by §7.3 Proposition 7.11 and §8,
[Hexagon 2611.00377v1](https://hexagonmath.org/pdf/2611.00377v1#page=27).
It also zeros the same Chang-Chen harmonic symmetric
factor as the quarter point.

The cube branch has a *different* projective witness, valid for all
positive s and arbitrary fourth mass d. With c=s^3/(1+s^2)^2,
take the already mass-centred coordinates (s^2,-1,0,0), set
P12=1, P13=P23=-(1+s^2)/s, P_i4=0, and use drift parameter
(s^2-1)/(1+s^2). The three weighted force fluxes in cyclic
orientation each equal s^2(1+s^2). The two nonzero coordinate
rows have drift sums respectively

    s^2/(1+s^2) - 1/(1+s^2),
    -1/(1+s^2) + s^2/(1+s^2),

which both match the given drift. The zero third coordinate is
equal to the fourth: every term in its cleared drift row is
zero (the only term not containing the zero difference uses
P34=0). The three reciprocals 1/A_12,1/A_23,1/A_31 sum to
1/(1+s^2) -(s^2+1)/(1+s^2)^2=0. All other cocycle rows have
at least two zero A values. This is again a nontrivial point in
the projective parameter space, not a point of open C4, and the
companion symbolic replay verifies all eleven projective rows.
Thus **both** arcs are in Tomar's explicit polynomial exceptional
set. The earlier Xia sequentially separated small-mass regime
can overlap these sets: the result is a candidate at individual
arithmetic fibres with no real hierarchy, not a priority claim
or a proof of disjointness from other sufficient criteria.
