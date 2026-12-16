# Completing the harmonic resonant arc for rational parameters

This is a consequence of the earlier v4 physical proof candidate and
its signed pole/energy classification, not an independent formal
proof of those ingredients. It removes *all rational* values from
the remaining harmonic parameter exceptions. In particular the
candidate applies for every positive rational s to the heavy triple

    (1, s^2, s^2/(1+s)^2),

under the same finite-place unit conditions and light valuation
orders proportional to (1,6,35), for sufficiently small real
positive lights. There is no real light-ratio hypothesis. Swapping
the first two masses and scaling maps s to 1/s, so take 0<s<=1.
The quarter point s=1 has already been covered. The two relevant
Tomar projective witnesses were checked separately; this entire
harmonic arc is excluded from the sufficient F != 0 locus, not
asserted to have any infinite fibre by that exclusion.

## Reducing the finite signed energy list to nine equations

Put b=s^2, c=b/(1+s)^2, and

    L = (b+c+bc)/(1+b+c)^(1/3),     B_h = hc/(h+c)^(1/3),
    P_h = h c^(2/3)/(1-(c/h)^2)^(1/3),    h in {1,b}.

The previous harmonic note bounds the positive U_* below by L
and identifies U_* with an actual normalized limiting real
three-body energy, not an arbitrary positive number. Its signed
limit list is now reduced using *actual* branch placement.

A small-block pair (h,c) contributes zero, or a root-of-unity
phase times one of B_h, h c^(2/3), c h^(2/3). Each pair contributes
at most once. The b-side maximum is b c^(2/3). Since

    L/c = 2(1+s+s^2)*[(1+c)/(1+b+c)]^(1/3)
        >= 2^(2/3)(1+s+s^2)
        > 1+s^(4/3)(1+s)^(2/3) = 1+b c^(-1/3),

the sum of a low 1-side term (modulus at most c) and any
b-side term is still below L. The strict inequality follows
from 2^(2/3)>3/2, s^(4/3)(1+s)^(2/3)<2s, and
1/2-s/2+3s^2/2>0 on (0,1]. Thus the 1-side must give
modulus c^(2/3), strictly larger than every b-side modulus
when s<1. If it had nonreal sixth-root phase, a b-side phase
could not cancel the imaginary part: any nonreal sixth root
has imaginary magnitude sqrt(3)/2. If it were negative
real the total energy would remain negative. Thus the seven
remaining small-block equalities are

    U_* = c^(2/3) + z,
    z in {0, +-B_b, +-b c^(2/3), +-c b^(2/3)}.

This also covers the double partial side when the small fixed mass
is the shared tail. In the other double case with a light tail,
a two-fixed 1-side or b-side contributes P_h or (c/h)P_h
up to phase, without another nonzero limiting block. P_b/b
has cube s^4/[(1+s)^4-1] <= 1/4, so P_b and (c/b)P_b
are below L, since L>=b/(1+b)^(1/3). Also c P_1<c<L.
Only the equality U_*=P_1 remains. Its phase must be positive
since it is the only nonzero term.

A one-heavy honest side is already excluded by the ray-distance
comparison or its zero limit. Two-fixed honest pole, zero,
binary, 3:2 and low-light branches are either void, below L
or covered by single small-block terms. The bounded nonbinary
corner is the only remaining honest case and contributes by itself.
It is below L for h=b: writing K=(1+3sqrt(3))^(2/3),
K B_b/c < (7/2) s^(4/3) <= (7/2) s <
(3/2)(1+s+s^2) < L/c. The h=1 corner gives the quadratic
choice (U_*^3/B_1^3)^2-56(U_*^3/B_1^3)+676=0.

## Integer eliminants

Rescale all masses by (1+s)^2 to get the integer-polynomial
mass triple

    (a',b',c') = ((1+s)^2, s^2(1+s)^2, s^2).

Energy cubes scale homogeneously by the fifth power of this
mass factor, so we may use these masses on both sides. Let
W=U_*^3. The seven sum conditions are exactly necessary cubic
conditions

    (W-A-B)^3-27ABW=0,

where A is the scaled cube of the positive c^(2/3) term and
B is zero or the scaled signed cube of one of the three
b-side terms. This follows by cubing U^3-u^3-v^3=3uvU.
The other two conditions are W=P_1^3 and the corner quadratic
above, also evaluated at the scaled triple. These are only
necessary for colliding energies; extra complex branches of
the cubic are harmless.

For Lagrange, W=(a'b'+b'c'+c'a')^3/(a'+b'+c').
For each Euler middle choice, let (A0,B0,C0) be the appropriate
order of (a',b',c') from left to right and let the adjacent
gaps be d,dx with x>0. Set

    T = x^2 (1+x)^2,
    D = (A0+B0) T + C0[x^2-(1+x)^2],
    H = A0 B0 x(1+x) + B0 C0(1+x) + A0 C0 x,
    f = x D + A0(T-x^2) - (B0+C0)(1+x)^2.

The force difference of the first two rows gives d^3=D/T;
the difference of the last two rows gives f=0. Direct
potential substitution yields W=H^3/[D x(1+x)]. At an actual
configuration x>0 and d>0, so all denominators just introduced
are nonzero. The heavy-cube denominators are also nonzero
for 0<s<1. Clearing integer denominators, take the
resultant in x with f, or directly take the numerator after
Lagrange substitution. This gives 4*9=36 nonzero univariate
integer polynomials in s.

## Exact rational obstruction and replay

For each of 36 results remove its integer content and all
factors s, s-1 and s+1; these do not matter on (0,1).
The reduced degrees run from 11 to 162. For each one the
exact verifier finds a small prime p (between 2 and 47 in
this run) at which it has nonzero leading coefficient and
no root among all p residues. This precludes *all* rational
projective roots: if s=n/d were a root with gcd(n,d)=1,
reduce its homogenized equation modulo p. If p divides d,
the unit leading term at [n:0] contradicts the equation;
otherwise n/d reduces to one of the tested residues. This
modular certificate is independent of the finite place
imposed on the masses: even p=2 or 3 can be used here.

Run the following in the artifact directory:

    for k in 0 1 2 3; do python fast-eliminants.py "$k" reduced; done

All four final candidate dictionaries are empty. The
reduced-cert logs record the prime, degree, SHA256 of the full
integer coefficient list and run outcome for each polynomial.
The subresultant computations, signs and finite field
evaluations are exact. In particular this step is not a
numerical check of approximate roots or a priority claim.
