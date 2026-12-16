# An explicit common (very small) light-mass cutoff

This is a conditional upgrade of v4's "sufficiently small." It assumes
the geometric/Puiseux exclusions in v4 and the centre/auxiliary audit,
not an independent complete review of them. An explicit rational
choice valid for every one of their pole branches is

    eta_eff = 2^(-(2^(2^40) + 1)).

This is intentionally enormous overkill in bits. It is not an
experimentally located cutoff, a useful numerical bound for
applications, or a proof for all positive masses.

## Exact residual formulas and variable budgets

Use positive t as the upper bound on each of the three real light
masses. Include 0<U<300 and M U^3 >= A^3 for the positive real
total energy, where M and A are the original six-mass sum and
sum of pair products. All other coordinates here are complex;
the equations in them stand for both real and imaginary parts.
Use reciprocal distances h_ij, and for every pair of the four
side impose

    (x_i-x_j)(y_i-y_j) h_ij^2 = 1.
    F_i(v) = v_i - sum_{j != i} m_j (v_i-v_j) h_ij^3
    V = sum_{i<j} m_i m_j h_ij.

The definition of h is signed: in particular it is nonzero, with
no condition of reality or sign. The metric relation and all x
force equations alone suffice to derive the partial I=V identity
by multiplying the x equations by m_i y_i and summing.

There are two honest templates up to relabelling the three lights.
The masses in the four side are (1,l1,l2,l3) or (1,1/4,l1,l2);
the two opposite masses a,b are the remaining ones. Use both
complete force rows F_i(x)=F_i(y)=0, both weighted centres, and
one complex reciprocal B of the opposite distance:

    (a+b)B^3 = 1,     U=V+abB.

Each has 34 real variables besides t: 3 light masses, U, 16
coordinate components, 12 reciprocal distance components and
two components of B. They cover a complete four side whether
from the (4,2) extreme pattern or single attachment in (3,2;1)
after the critical-slope torque exclusion. No noncollinearity
hypothesis is needed; the v4 proof handles its special subcases.

In the partial template the three extreme masses (H,P,Q) have
m_H=1. The tail K has mass c; the opposite extreme pair has
masses a=1,b. There are three assignments up to light labels:
(m_P,m_Q,c,b)=(1/4,l1,l2,l3),(l1,l2,1/4,l3),(l1,l2,l3,1/4).
Impose x_H=1 and x_K=y_K=0 by substitution, not extra variables.
Use weighted x-centre of the extremes, all four x-rows, and
just F_H(y)-F_P(y)=F_H(y)-F_Q(y)=0. These are exactly the
partial balances, not a tail y-equation. Let D,Q0,theta represent
the three distances D,theta D,Q0D of the opposite side, via

    theta^3=1,       ab Q0^2=(a+b)(a+b theta^2),
    Q0^3(D^3-c)=a+b,        U=V+(a+b theta^2)D^2,

with D,Q0 nonzero. Use rho>0, a rho^2=b for the ratio in (T).
For the two non-H extremes introduce complex s_i satisfying
s_i^2 x_i=1, and set s_H=1 (both signs are absorbed in the
per-term sign choices). Finally impose the exact outgoing torque

    sum_{i in {H,P,Q}} m_i s_i(sigma_i+i rho^3 tau_i)=0,

for any one of the finitely many sign choices. There are 37 real
variables besides t: 4 for the masses and U, 10 for the remaining
coordinates, 12 for the signed reciprocals, 6 for D,Q0,theta,
4 for the s_i, and 1 for rho. Nonzero constraints on complex
numbers are squared modulus >0. Permuting labels or enumerating
sign choices does not introduce any additional variables. Both
templates may include more solutions than actual pole data; the
Puiseux exclusions of v4 apply to these necessary block equations
themselves, including partial torque and positivity.

The companion exact symbolic program clears each rational
polynomial's denominators by a positive integer. It checks the
degree and coefficient one-norm even with the six signs temporarily
treated as variables: specializing each to +-1 cannot increase
either. The maximum degree is 6 and maximum coefficient one-norm
91461 in all five templates. Use the loose common input bounds
D_0<=8 and B_0<=2^64 to count a projection. Earlier explicit
small-block bounds apply to all other pole cases for t<=2^-17.

## Sign stability by a full-minor cylindrical projection

This uses the method of cylindrical algebraic decomposition
(Collins, 1975, https://doi.org/10.1007/3-540-07407-4_17),
with a deliberately redundant projection and the following
specific norm bound. For each elimination variable y keep all
coefficients of every input polynomial in y and all Sylvester
minors of every pair of their truncations in y, including
each truncation paired with its derivative. Use ordinary square
Sylvester matrices for their formal degrees, omit zero and
constant pairs when rank information is automatic. Each possible
degree after specializing the lower variables has its own
truncation represented. Nullified polynomials are detected by
their coefficients, and have zero sign throughout the stack.

Here is why the projection suffices, without a genericity
assumption on the base cell. Over a connected sign-invariant
base cell of the projection family, the degree of every
non-nullified polynomial is constant. The rank of each relevant
Sylvester matrix for the resulting true degrees is constant
because every minor has constant sign. The rank-defect formula
for univariate polynomials gives constant gcd degree, both
with the derivative and between every pair. In particular
the distinct complex roots count of each polynomial is constant.
Locally, put disjoint small disks around the distinct roots
at a base point. Degree and leading coefficient remain nonzero,
so continuity of the multiset of polynomial roots preserves
the total multiplicity in every disk. The constant count of
distinct roots forces exactly one distinct root in each disk;
its multiplicity is locally constant. A disk around a real root
may be chosen invariant under conjugation, so its unique distinct
root stays real. For a pair of polynomials choose disks around
the union of their roots. Roots that are not shared stay distinct
locally. A shared root could only separate, decreasing gcd degree
by its fixed positive minimum multiplicity; the constant gcd
degree forbids this. Thus the real roots in the union of the
family vary continuously as sorted, noncrossing sections over
the cell, with fixed coincidence patterns. Each section and
intervening open sector is connected, and every original
polynomial has constant sign on it, by continuity. This argument
also covers lower-dimensional cells and roots of persistent
multiplicity. Starting with univariate sign cells on t and lifting
successively gives a sign-invariant cylindrical decomposition for
all input formula polynomials. Every stack cell projects
surjectively onto its base cell. Hence existential feasibility
is constant on each original t cell.

## Norm estimate and threshold

At a given stage let total degree be <=D and integer coefficient
one-norm <=2^b. Coefficient extraction in y does not increase
either bound; one derivative multiplies the norm by at most D.
Each Sylvester minor has size at most 2D, and multiplying
polynomials multiplies their one-norms at most. The determinant
expansion gives degree <=2D^2 and one-norm bounded by

    (2D)! (D 2^b)^(2D).

So one may take D' = 2D^2 and b' <=
2D [b + log2 D + log2(2D)] before an integer rounding.
Equivalently one can take any integer bound above this right
side (using the displayed powers of two below avoids all
rounding solubility issues). By induction after k eliminations,

    D_k <= 2^(4*2^k - 1),       log2 norm_k <= 2^(8*2^k).

Indeed with u=2^k one has 2D_k <=2^(4u), and the new log norm
is at most 2^(4u)(2^(8u)+8u) <=2^(12u+1) <=2^(16u).
At most 37 eliminations give log norm <= 2^(2^40).
We can pad lower-variable formulas with dummy variables if
desired; all bounds are increasing. There is no dependence
on the number of sign cases or polynomial minors in these
degree/one-norm estimates.

For a nonzero final integer polynomial in t divide out its
largest power of t. The constant term has magnitude >=1 and
the combined nonconstant term magnitude is <=2^(2^(2^40))*t
for 0<t<=1. For t<=eta_eff this is <=1/2, so no final
polynomial has a root on that interval. It belongs to one
positive sign cell adjoining zero: each residual feasibility
formula is constant there. The prior real Puiseux proof excludes
each residual formula for all sufficiently small positive t;
hence each is false throughout (0,eta_eff]. No CAD search or
approximate numerical feasibility check is needed.

Consequently, subject to the v4 geometric proof, for every
arithmetic mass vector with max(l1,l2,l3)<eta_eff the
corresponding normalized physical planar fibre is finite.
The strict mass inequality allows t=eta_eff in the formula;
no claim is made at equality. The arithmetic hypothesis from
the prime addendum is unchanged. This is a rational floor,
not the optimal endpoint of the small-light interval.
