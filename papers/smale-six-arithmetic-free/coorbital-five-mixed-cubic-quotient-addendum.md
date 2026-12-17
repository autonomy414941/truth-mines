# A cubic quotient for the mixed stationary shape search

**Draft author candidate.** The remaining mixed-phase stationary
triplet search can use a three-sheeted projection in a symmetric
shape coordinate instead of the degree-nine labelled projection.
All finite ramification and leading-drop neighbourhoods of this
cubic are excluded by the physical weight or phase conditions.
The symmetric coordinates are bounded above and away from zero
at potential physical candidates. This is a reduction for exhaustive
search, not exhaustion of the finite candidate set.

## Symmetric reduction

By changing signs of the signed square roots, the four signed
stationary polynomials reduce to the single symmetric homogeneous
degree-16 polynomial P with all edge derivative signs positive.
The cross amplitude must then allow both relative signs of the two
matching-phase terms and all three possible singleton labels, as in
the [projection branch note](coorbital-five-mixed-projection-branches-addendum.md).
Let p,q,r be the elementary symmetric functions of the three roots.
For p q r nonzero set the invariant coordinates
```
k=r/(p q),       d=q^2/(p r).
```
In this note k is a shape invariant, not the phase ratio.
Normalizing p=1, the unordered square roots are the three roots
of
```
t^3-t^2+d k t-d k^2=0.
```
Exact symmetric reduction gives the stationary equation
```
F(d,k) = -2 k d^4
        +(1+14k-23k^2)d^3
        +(-7-13k+71k^2-63k^3)d^2
        +(12-35k+42k^2-27k^3)d-2k = 0.
```
More precisely, the original P divided by p^16 equals d^4 k^7 F.
The k-leading coefficient is -9 d(7d+3); the k-discriminant is
```
4 d (d-3)^2 (d+1)^4
  (25d^7-254d^6+1094d^5-2440d^4+2697d^3-778d^2-1040d-24).
```
Thus the nontrivial projection branches reduce to a degree-seven
polynomial, rather than the degree-38 factor of the labelled chart.

## The excluded coordinate axes have explicit neighbourhoods

Normalize the maximum square-root modulus to 1. The previous
[modulus cutoff](coorbital-five-mixed-modulus-cutoff-addendum.md)
gives `|r|>10^-5`, and `|p|,|q|<=3`.
At p=0 and q=0 respectively, the exact symmetric polynomial
specializes to
```
-q^2(2q^3+9r^2)(q^3+7r^2),
-p r^4(2p^3+27r).
```
In either specialization the sum of absolute coefficients in
the omitted variable, after dividing by that variable and
evaluating absolute bounds `(|p|,|q|,|r|)<=(3,3,1)`, is
less than 10^8.

If |p|,|q|<=10^-9, normalize r=1 by common rescaling.
The resulting |`p'`| and |`q'`| are below 5e-8 and 2.5e-6.
The three roots lie in radius-10^-4 disks around the cube roots
of unity: on those circles the unperturbed product is greater than
0.00029, whereas the perturbation is less than 0.000003.
After normalizing one square root to 1, this falls in the
[already excluded regular mixed chart](coorbital-five-mixed-local-exclusions-addendum.md)
(up to permutation and conjugation).

If |q|<=10^-55 but |p|>=10^-9, the q-axis formula gives
`|2p^3+27r|<10^-18`, so |p|>.05. On normalizing p=1 the
triplet cubic is therefore a perturbation of
`t^3-t^2+2/27`, with q below 10^-50 and r within 10^-14 of
-2/27. Its ideal roots are `1/3,1/3±1/sqrt(3)`, real
and nonzero. The interval checker places the perturbed roots
in disks with strictly positive reciprocal real parts.
Their positive weighted moment cannot vanish.

If |p|<=10^-55 but |q|>=10^-9, the p-axis formula yields
`|(2z+9)(z+7)|<10^-9` for z=q^3/r^2.
Thus z is within 10^-9 of one of -9/2,-7: first use the product
to bound the distance to the nearer root, then the separation
2.5 to sharpen that bound. Normalize q=1, choosing a sign so r
is near either i sqrt(2)/3 or i/sqrt(7), within 10^-7. The
interval checker locates all three roots of the perturbed
cubic and finds strictly negative reciprocal real parts in
both cases. This again contradicts the positive moment.
Together we may therefore impose |p|,|q|>10^-55 in
maximum-modulus normalization. The resulting bounds on d,k are
very conservative (for example `10^-111<|d|<10^61)) but explicit.

## Branch neighbourhoods in the cubic chart

The [exact symbolic verifier](verify-coorbital-mixed-cubic-quotient.py)
generates the cubic, the axis formulas and its discriminant. The
[outward interval verifier](verify-coorbital-mixed-cubic-quotient.js)
certifies seven disjoint disks covering the roots of the degree-seven
factor, and checks radius-10^-9 boxes about those roots and about
d=3,-1. Above each retained box it first covers all three k roots
with multiplicity and then all three square roots reconstructed by
the second cubic. It tests the modulus cutoff, real positive triplet
weights, and the six signed mixed-phase amplitude differences.
The degree-seven roots and d=3,-1 are all excluded in this way.
At the real degree-seven root near -0.41157522 the certified
box has half-width 2e-8, giving a larger overlap with ordinary
simple-root continuation on the adjacent shells.
Numerical root seeds are used only to suggest disks; Rouché
bounds, disjointness and degree counts certify the covers.

The only nonzero leading-drop value d=-3/7 is checked on a
box of half-width 1.5e-10. The leading coefficient is evaluated
as -9d(7d+3), retaining the exact small factor. There are two
certified bounded k roots and one reciprocal root in |1/k|<1e-8.
The two bounded roots are excluded by the same physical tests.
For the reciprocal root with finite k, choose v^3=k and normalize
t=v^2 c z with c^3=d. The resulting monic cubic in z differs from
z^3-1 only by its sum coefficient of modulus
1/(|v|^2 |d|^(1/3)) < .000007 and its pair-sum coefficient
of modulus |d|^(1/3)/|v| < .0018 (using .4<|d|<.5).
On each radius-.0009 circle about a cube root of unity, the
product lower bound for |z^3-1| exceeds .00269, while the sum of
the perturbation terms is less than .001812. The three disks
therefore reconstruct all roots, and every normalized ratio
has deviation at most 2(.0009)/(1-.0009) < .002 from its
regular value. This is within the already excluded regular chart.
This also covers the reciprocal continuation across the degree drop.

In the interval replay there are 20 finite k disks, rejected by
the modulus cutoff (one), positive reciprocal weights (18), or
phase amplitude (one). The axes and reciprocal k disk are
separately accounted for above. Thus every remaining candidate
can be locally tracked with the cubic invariant projection and
a cubic triplet reconstruction, away from its exceptional branches.
Tangential zeros in the resulting two-real-dimensional search
have not been certified absent. Calculation and proof are author
checks, not independent review or Lean verification.

## A moderate effective annulus in the projected coordinate

The interval check also proves the stronger projected bound
`10^-6 < |d| < 10^5`. At the large end let e=1/d and
`k=l/e`. The cubic `e^5 F(1/e,l/e)` has, uniformly on
`|e|<=10^-5`, one l-root in each radius-.0003 disk about
`0,-2/9,-1/7`. The root about zero is exactly the branch
`k=e a`, with a in a radius-.01 disk about 1/2, verified
by the scaled cubic `e^3 F(1/e,e a)). For this branch the
triplet sum is 1, its pair-sum is a and product is e a^2.
At |t|=.001, the term a t dominates the other three terms
of the triplet cubic. Thus one root is inside .001, while
another has modulus at least 1/3 (the sum is 1). This
violates the earlier squared-modulus ratio cutoff.
For the other two branches normalize the pair-sum to 1:
the new sum is `e/sqrt(l)` and product is `sqrt(l)`.
The sum has modulus below .0001 and the product is within .001
of one of the p-axis cubic values (up to global sign). All
three reciprocal real parts are then negative by the certified
root disks.

At the small end write `d=e^2`, `k=l/e`. Uniformly on
`|e|<=.001`, `e F(e^2,l/e)` has one l-root in each
radius-.004 disk about `0,±i sqrt(2/27)`. The small branch
is `k=d a`, where a lies in the radius-.01 disk about 6
by `F(d,d a)/d). Its pair-sum and product are d^2 a
and d^3 a^2; now -t^2 dominates on |t|=.001, again
violating the modulus cutoff. On the two other branches
the pair-sum e l is within .0003 of zero and product l^2
is within .0023 of -2/27. All reconstructed reciprocal real
parts are positive on the verifier's root disks, excluding
a positive moment in this region as well.

The [annulus verifier](verify-coorbital-mixed-invariant-annulus.js)
checks these uniform cubic disk counts for the full complex
parameter rectangles containing the indicated e disks. Only
the bounded annulus remains for validated continuation.

The reconstruction cubic's discriminant is
`d k^2[d-4+d(18-4d)k-27d k^2]`. The resultant of F with the
bracket is exactly `36(d-4)d^2(d-3)^4(d+1)^4`.
The remaining value d=4 is therefore checked by the same
radius-10^-9 neighbourhood test. One k disk reconstructs
square roots with a forbidden small modulus, and the other
two fail positive reciprocal weights. The total count including
d=4 is 23 finite k disks: two modulus exclusions, twenty
positive-moment exclusions and one phase-amplitude exclusion.
Both the invariant projection and triplet reconstruction are
thus regular at every surviving physical candidate.
