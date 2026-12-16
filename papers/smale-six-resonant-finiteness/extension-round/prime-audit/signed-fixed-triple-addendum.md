# Explicit arithmetic finiteness for nonresonant fixed triples

This is an addendum to the independent two-tree/centring audit. For
positive algebraic fixed masses a,b,c let

    D4 = Res_X(X^4-(c/a)^2, (1+X)^4-(c/b)^2).

For each of the three choices of unpaired mass c, put
A=(ab)^2/(a+b), B=-(bc)^2/a, C=-(ca)^2/b and set
D3=(A+B+C)^3-27ABC. Suppose D4 and all D3 are nonzero. There is an
explicit finite set of excluded primes of the number field of the
fixed masses: omit places where any nonempty fixed subset sum, D4,
or a D3 fails to be a unit. One can additionally omit places above 2
and 3 for simplicity. Every remaining place gives a signed individual
fibre result, including when its residue field is not prime.

Let the three positive light masses below mean the three free labels;
for this statement they need not be small in the real ordering.
Allow them to be positive algebraic numbers in a finite number-field
extension and require some place over the chosen fixed-mass place
to give their valuation triple a common positive multiple of
(1,6,35). The fixed-mass valuations are zero. Then the complete
normalized signed fibre is finite. The only computations are the
ordinary-cycle, free-auxiliary and mixed-tree certificates already
checked for that profile. All valuation comparisons are homogeneous
in the positive multiplier. In particular there is no condition on
the unit parts of the light masses.

To see this, if a positive-dimensional irreducible signed component
existed, choose a curve and a place detecting a distance zero.
The ordinary cycle and free-auxiliary sieve allows only the
fixed triangle or the fixed auxiliary/mixed alternatives.
Mixed two/three-leaf possibilities are ruled out by joint centre
constraints and the cap on the omitted auxiliary body, not by
any residue sign. The auxiliary-only case violates the fixed
subset-sum unit condition. If a fixed ordinary triangle is selected
with no common depth with auxiliary edges, normalize its first weight
to 1. The sum and fourth-power identities give a common root of
X^4-(c/a)^2 and (1+X)^4-(c/b)^2 in the residue field extension.
Their resultant is a unit, a contradiction. If there is a common
depth, the cube-ratio identity of corrected-proof.tex gives D3=0 in
the leading coefficient field, again a contradiction. All
denominators are fixed masses or fixed subset sums, which are units.
Since every distance would otherwise have constant nonzero value
on a projective model, and fixed distances give a finite rotation-
normalized set, such a curve cannot exist.

For positive real a,b,c, the displayed D4 is nonzero unless some
permutation has 1/sqrt(c)=1/sqrt(a)+1/sqrt(b): the fourth roots span
two perpendicular axes and three nonzero terms can sum to zero only
on one axis. For the cube expression with positive A and negative
B,C, put x=-B>0,y=-C>0. Its equation is (A-x-y)^3=27Axy,
forcing A>x+y. Dividing by A, the left side is strictly increasing
in A on that interval, and its unique solution is
A=(x^(1/3)+y^(1/3))^3. Substitution gives c^2(a+b)^4=(ab)^3.
Thus the stated hypotheses hold for every nonresonant positive
algebraic fixed triple. This is an individual-fibre statement, not
generic all-fibre finiteness for small masses.

For fixed (1,1,t), the unshared triangle needs 1/t^2 in {16,-4}:
the ratio of its last two weights is a fourth root of unity and
they cannot be negatives. For t=1 only primes 3 and 5 pass this
condition among odd primes. Its cube difference is -135/8.
Fixed subset sums introduce only primes 2 and 3. Thus the signed
conclusion holds for all p outside {2,3,5}.

For t=2 the unshared case can occur only at the odd primes 3,7,17.
The cube differences are -5103/8 and -22411/216, with numerator
factorizations up to sign 3^6*7 and 73*307. The subset sums exclude
2 and 3. Hence the signed conclusion holds outside
{2,3,7,17,73,307}.

Separately, the quarter triple is resonant, so the statements here do
not imply signed finiteness there. Its physical theorem candidate from
the previous addendum at p outside {2,3,5} now also allows positive
real algebraic light masses whenever some extending place has orders
a common positive multiple of (1,6,35). The characteristic-zero
physical signed component descends to the algebraic number field,
and its primary curve places can still be taken over its algebraic
closure. All the block exclusions work over the real algebraic
closure as before. No conditions on general transcendental light
masses or on arbitrary positive masses are implied.
