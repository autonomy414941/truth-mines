# Two local exclusions in the remaining mixed-phase search

**Draft author candidate.** Two singular neighbourhoods can be removed
from the real mixed-phase search for physical five-site coorbital poles:
the regular triplet near a common phase, and an explicit frame box near
the secondary real-value candidate at an equal opposite pair.
The remaining mixed-phase parameters are not exhausted. A trial
three-dimensional interval search was not completed and no global
interval result is claimed.

## A regular triplet neighbourhood

Use normalized signed square roots (1,T,U) and let
`omega=(-1+i sqrt(3))/2`. Consider the explicit chart
`|T-omega|<=1/500, |U-omega^2|<=9/1000`.
Its conjugate or relabelled charts follow as usual. In this chart only
the all-plus signed stationary polynomial P from the
[common-phase finite note](coorbital-five-common-phase-finite-addendum.md)
can vanish. The other three have nonzero constants at the regular
point of real part at least 9 in magnitude, and the sum of their
absolute nonconstant contributions is less than 9 on the larger
box `(1/100,2/100)`.

Write `z=T-omega`. The stationary equation gives a unique holomorphic
branch `U(z)` over `|z|<=1/100` inside
`|U-omega^2+z|<1/100`: the linear term is
`-27(U-omega^2+z)`, and the exact coefficient bound for all
higher terms on that circle is below 27/100. Rouché applies.
Every stationary shape in the stated smaller chart is on this branch.

Put `v=T^-2,w=U^-2`. Normalize the weights to (1,b,c). The reciprocal
moment and its conjugate give
```
b=(w-conj(w))/(v conj(w)-conj(v)w),
c=(conj(v)-v)/(v conj(w)-conj(v)w).
```
The mixed phase ratio is `k=-(1+bT)/(cU)`. Reality of the pair
mass ratio and of the direct limiting triplet value require,
respectively,
```
G=|1+bT|^2-c^2 |U|^2=0,
E=Re[bT/(T^2-1)-cU/(U^2-1)+bcTU/(U^2-T^2)]=0.
```
Here the direct signed energy is i times the expression in E, so
a physical real value forces its real part to vanish. Set
`z=x+iy`. The first nonzero homogeneous parts are
```
G_2=24(x^2+2 sqrt(3)xy-y^2),
E_3=-(17/3)x(x^2-3y^2).
```
On the unit circle these are proportional to
`2 cos(2 theta-pi/3)` and `cos(3 theta)`. At a zero of the former,
the latter has absolute value 1/sqrt(2).

The [exact series verifier](verify-coorbital-mixed-regular-jet.py)
computes all coefficients through degree 14 over Q(sqrt(-3)).
For the tail use holomorphic complexification of z and its conjugate
as independent variables on the radius-1/100 bidisc. There
`|T-omega|<=.01, |U-omega^2|<=.02`; the changes of v,w from their
central values are below .021 and .043, respectively. Thus the moment
determinant stays above 1.5 in modulus. Both masses are below 2
in modulus, all three displayed direct denominators exceed 1.6 in
modulus, and both complexified functions have modulus below 20.
Cauchy's coefficient estimate sums the tail; together with the
exact coefficients this gives
```
|G-G_2| < 1.3 |z|^2,    |E-E_3| < 2.3 |z|^3
```
for `0<|z|<=1/500`. If G=0, then
`|2 cos(2 theta-pi/3)|<1.3/24`. The angle theta is within .014
radians of a zero direction of the leading phase function, so
`|cos(3 theta)|>.65`. Then E cannot vanish by the second error
bound. At z=0 the triplet is all-equal and already excluded.
This proof uses the first critical-value coefficient only, not a
singular division by a vanishing pair mass ratio.

## A uniformly evaluated divided second coefficient

For the general mixed chart let `k=(i-e x^3)/(i+e x^3)` be the
unit phase ratio, with pair ratio x^2 and e=±1. Use the
[previous quadratic coefficient](coorbital-five-exceptional-codimension-addendum.md).
Let lambda be the triplet direct reciprocal-moment derivative,
B_+ its limiting positive moment, H the direct triplet shape
Hessian, and `Delta=t_2^3-k t_3^3` with t_1=1.
The mixed double-cancellation exclusion ensures the relevant
shape derivative is nonzero. Divide out `1-x^2` for x not 1
(the equal pair case was already excluded). Write
```
g(k)=sqrt(A B)/(A^(1/3)+B^(1/3))^3,
A=|1-k|^2, B=|1+k|^2,
W=(s_A g(k)(2 lambda-B_+)/2-lambda) k H conj(Delta^2),
```
where s_A is the direct pair sign. The second coefficient and
positive pair scale imply `Im W=0` and
`Re(k) Re(W)<0`. In fact
`g(k)=x^3/(1+x^2)^3`,
`D'/p=-i B_2 Delta/(1+k)), and
`(1+k)^2/|1+k|^2=k`. Inserting these identities in the
quadratic coefficient leaves a negative real positive-factor
multiple of `(1-x^2)W` as the candidate scale p.
Finally Re(k) has the sign of 1-x^2. This test has no division
by any quantity tending to zero at k=±1 or k=±i.

For an explicit local application, use the real frame from the
[mixed boundary note](coorbital-five-mixed-boundary-charts-addendum.md),
with orientation signs `n_1,n_3>=0,n_2<=0), (h_j=n_j^2).
Set `r` to the first amplitude among the equal-phase pair,
normalized so their amplitudes sum to 1. With t_1 of positive
phase, define unit phases
```
e_2=(-n_1 n_2+i n_3)/sqrt((1-h_1)(1-h_2)),
e_3=(-n_1 n_3-i n_2)/sqrt((1-h_1)(1-h_3)),
S=(r,1-r,|r+(1-r)e_2|),
Q_j=(S_j/(1-h_j))^(2/3),  B_j=Q_j(1-h_j).
```
These reconstruct the signed square roots as `sqrt(Q_j)e_j`;
the reciprocal moment follows from the real-frame construction.
Then normalize t_1 and B_1 to 1 for the derivative formulas.
The [outward interval check](verify-coorbital-mixed-secondary-box.js)
excludes the entire box of radius `10^-4` about
`(h_1,h_2,r)=(.29434825,.29434825,.5)`.
It tests all four stationary edge patterns, real limiting value,
and the divided second-coefficient condition for both pair signs.
This covers the secondary neighbourhood where direct checking
of the unscaled quadratic coefficient is poorly conditioned.

Both local verifiers are author checks, not independent review or
Lean formalization. A remaining route is to subdivide the rest of
the real-frame domain with centred estimates around the known
singular charts, or to compute the finite algebraic candidate set.

## Enlargement of the regular chart

The same regular exclusion holds for both normalized root deviations
at most 1/280. Such points are in the original Rouché tube since the
sum of the two deviations is below .01. Keep that bidisc and evaluate
the energy after subtracting its central value. The determinant changes
by at most twice (.021+.043+.021*.043), so it has modulus above 1.6.
The two normalized weights differ from one by less than .14 and .11.
The three energy denominators have modulus above 1.67; comparing their
terms to the central terms gives a Cauchy majorant .5 for E rather than
20. The central real part vanishes, making this bound applicable also
after holomorphic complexification. The phase majorant is unchanged.

The degree-18 exact jets give phase error below 3 and energy error
below 3.4 in the same homogeneous units. If G vanishes, the angular
distance to a leading phase-zero direction is less than .032, from
sin(.064)>1/16. Thus the absolute cosine of three times the angle
exceeds .61 and the energy leading coefficient has magnitude greater
than 3.4. This widens the reciprocal chart at d=-3/7 via the explicit
cube-root disks in the quotient note; the other intermediate sheets
are unaffected. This is author verification, not independent review.
