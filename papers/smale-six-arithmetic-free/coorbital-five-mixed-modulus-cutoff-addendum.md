# An explicit modulus cutoff for mixed coorbital poles

**Draft author candidate.** In any remaining mixed-phase physical
2+3 pole, the squared moduli `Q_i=|t_i|^2` of the three signed square
roots must satisfy
```
min Q_i / max Q_i > 10^-5.
```
This gives an explicit removal of the vanishing-square-root end
of the mixed-phase search. It does not exclude the comparable-modulus
vertex region or certify the remaining interior candidates.

## Reduction to a uniform singular chart

Use the [mixed boundary frame](coorbital-five-mixed-boundary-charts-addendum.md),
with `h_i=n_i^2` for the real normal of the isotropic frame and
`B_i proportional to Q_i(1-h_i)`. The moduli of the three cross-phase
terms, divided by a common factor, are
`S_i=Q_i^(3/2)(1-h_i)`; these obey the triangle inequalities.
Temporarily order the labels by `Q_1<=Q_2<=Q_3=1`.

First `Q_2>0.01`. Otherwise the triangle inequality gives
`1-h_3<=2 Q_2^(3/2)<=.002`, so the first two square roots are almost
orthogonal: the cosine of their phase difference is at most .0011
in absolute value. In the stationary terms
`Y_ij=(t_i^2+t_j^2)t_i^3t_j^3/(t_i^2-t_j^2)^2`,
the quotient `Y_i3/(t_i^3 t_3)` differs from 1 by less than .031
for i=1,2, because it equals `(1+z)/(1-z)^2` with `|z|<=.01`.
The two leading terms with either sign have combined magnitude
greater than `.99 |t_2^3 t_3|`, since the cubes are still nearly
orthogonal. Meanwhile `|Y_12|<.102 |t_2^3 t_3|`, by
`|t_1^2-t_2^2|^2=(Q_1+Q_2)^2-4 Q_1 Q_2 cos^2(delta_12)`.
Neither the two errors nor the remaining term can cancel the sum.

Now suppose `Q_1<=10^-5`. For both larger labels j the ratio
`Q_1/Q_j<.001` yields `|Y_1j|<=2 Q_1^(3/2) Q_j^(1/2)`.
Stationarity bounds the remaining term by `4 Q_1^(3/2)`, so
`|t_2^2+t_3^2|<=16(Q_1/Q_2)^(3/2)<.00051`.
It follows that `Q_2>.9994`, and repeating the estimate gives
`|t_2^2+t_3^2|<17 Q_1^(3/2)` and
`|cos(delta_23)|<9 Q_1^(3/2)`. The amplitude triangle inequality
then gives `|h_2-h_3|<27 Q_1^(3/2)`. The frame identity implies
`h_2 h_3 <=81 Q_1^3`, hence `h_2+h_3<33 Q_1^(3/2)).
The two larger square roots must have opposite cross phases:
if they had the same phase, their nearly orthogonal terms with
amplitudes near 1 could not be cancelled by S_1.

Relabel the larger two if necessary so label 2 has the same phase
as the small label. Normalize its square root and its weight to 1;
write `t=(T,1,W)`, `B=(epsilon,1,C)`,
`rho=|T|<=.01`, and `L=epsilon/rho^2<=.01`.
The latter bound follows directly from
`L=(1-h_1)/(1-h_2)` in the frame and the bound just proved.
The [boundary identities](coorbital-five-mixed-boundary-charts-addendum.md)
therefore hold exactly:
```
T=rho t, |t|=1, z=t^-2, Z=1+L z,
C^3=|1+epsilon T|^2 |Z|, W=i tau sqrt(C/Z), tau=±1.
```

## A uniform test without division by the small scale

Set `mu=epsilon/rho^5`, so `L=mu rho^3`. Write
`C_1=(C-1)/L`, `U=z-C_1), and denote the three direct edge signs
by s,r,w (the symbol r in this paragraph is a sign).
The shape derivative V_T of the direct signed intratriplet
potential divided by epsilon is the exact expression
```
S = i s (1+T^2)/(1-T^2)^2
  + i r C W(W^2+T^2)/(Z (W^2-T^2)^2)
  - i w C mu U W/(t^3 Z^2 (W^2-1)^2).
```
The second term uses `W-T W_T=W/Z). On `rho,L<=.01` the
first two terms have total magnitude between 1.2 and 1.7:
the first differs from i s by less than .001, and the second
from tau r by less than .08, using
`|C-1|<=.01`, `|W^2+1|<.021`, and `|Z-1|<=.01`.
Also `|C_1|<.35`, by the difference-of-cubes identity and
`(|Z|-1)/L=(2 Re z+L)/(|Z|+1)`.
The coefficient of mu in the last term has magnitude between
.14 and .4, using `.65<|U|<1.35`. Thus stationarity implies
`1<=mu<=30`. We check the full box `rho in [0,.01]`,
`mu in [1,30]`, and all unit t, not only the endpoint.

The remaining necessary tests are evaluated without dividing by rho or L.
Let `W_1=(W-i tau)/(i tau L)=-U/[Z(sqrt(C/Z)+1)]).
Subtract the real constant tau w C/2 from the triplet energy and
divide by L^2. Its imaginary part must be zero; the resulting
complex expression is
```
(i/mu)[s t/(1-T^2)+r C t W/(W^2-T^2)]
    + tau w C W_1^2/[2(W^2-1)].
```
The last term uses the exact identity
`W/(W^2-1)+i tau/2 = (i tau/2)(W-i tau)^2/(W^2-1)`.

For the second coefficient let H_s be the t derivative of S
at fixed rho, mu, C and C_1. Then `V_B''=mu rho^4 H_s`
in the T shape coordinate. The t derivative of W is
`L W/(t^3 Z)`. Put `lambda_1=lambda/L`,
`Bp_1=B_+/L = rho^2 T^2+(z-2 C_1-L C_1^2)/Z`.
For lambda_1 differentiate the signed direct energy in the
reciprocal normal m with `W_m=W/(2Z)); use
`W^2+1=L U/Z` in the heavy-pair term. The small-heavy
contribution has the harmless prefactor `epsilon/L=rho^2`.

The phase ratio satisfies
`k=i tau (1+epsilon T) sqrt(Z)/C^(3/2)`, and the signs of
Im k and tau agree on the tested box. Hence for the opposite
ratio x we have `x^6=(1-Re k)/(1+Re k)` and
```
Re k/L = -tau Im[rho^3 t sqrt(Z)+z/(sqrt(Z)+1)]/C^(3/2),
Z_2=(1-x^2)/L = 2(Re k/L)/[(1+Re k)(1+x^2+x^4)].
```
Put `eta=i+tau x^3, eta'=i-tau x^3` and
`J=eta rho^3+eta' C W/(t^3 Z)`; then
`D'/p=mu rho^2 J`. For each direct large-pair sign s_A the
candidate `p/L^2` from the previous quadratic coefficient
is a positive real multiple of
```
Z_2 [s_A x^3(2 lambda_1-Bp_1)/(2(1+x^2)^2)
          -lambda_1(1+x^2)] H_s conj(J^2).
```
This follows by substituting in the quadratic coefficient; the
omitted factor is `2/(mu |J^2|^2)`. The nondegeneracy and nonzero
mixed first derivative were already established for any actual
candidate. Thus this expression must be real and positive.

The [outward interval verifier](verify-coorbital-mixed-small-uniform.js)
evaluates these three necessary tests on the stated box, over all signs
and the four rational parameterizations of quarter circles for t.
It keeps rho fixed as a full interval when possible, subdividing
mu and the quarter-circle parameter; division failures are inconclusive
and lead only to further subdivision. The replay checked 22,752 boxes
with no unresolved box. Square and cube roots use verified outward
endpoints, not unverified approximate signs. This establishes the
explicit modulus cutoff. This is an author check, not independent
review or Lean formalization.

## Explicit cuts on the real-frame simplex faces

Together with the modulus cutoff, the two remaining thin-chart estimates
give the conservative effective restrictions
```
10^-300 < h_i < 1-10^-110  for every i.
```
These constants are not optimized. They define a fully explicit compact
region for a subsequent exhaustive search; this addendum does not perform
that search.

For the upper cut, suppose h_1>=1-eta with eta=10^-110. Keep max Q=1
and use the preceding min Q>10^-5. Then S_1<=eta and the other
amplitudes are at least `(10^-5)^(3/2)(1-eta)`. Their phase difference
is nearly orthogonal, by `|cos(delta_23)|<=eta/(1-eta)). Those labels
cannot have matching cross phases, so label 1 is the weak member of
the matching pair. With label 2 normalized as above,
```
epsilon=B_1/B_2 < 10^-100,    10^-3 < |T| < 10^3.
```
Use the boundary-chart variables `Z=1+epsilon/T^2` and
`W=i tau sqrt(C/Z)`. The modulus equation implies
`|C-1|<2*10^6 epsilon`, and then
`|W^2+1|, |W-i tau|<6*10^6 epsilon`.
Clear the shape equation S by
`(1-T^2)^2(W^2-T^2)^2(W^2-1)^2 Z^2`.
Its result differs from
```
4 [i s(1+T^2)^3+tau r(1-T^2)^3]
```
by less than `10^45 epsilon`. For this coarse bound one may bound
`|1-T^2|,|W^2±T^2|<2*10^6`, `|W^2-1|<3`,
`|W|,|C|,|Z|<2`, and `|T^-3|<10^9`. The heavy-edge term
after clearing has a factor Z-C; the other terms are bounded
by telescoping their products against the values at epsilon=0.
The limiting polynomial has degree six and leading coefficient of
modulus >1, so any solution is within 10^-4 of one of its roots
(otherwise the six root distances give an absolute lower bound
10^-24). These roots have squares `±i d`,
`d in {2-sqrt(3),1,2+sqrt(3)}`.

The [comparable vertex verifier](verify-coorbital-mixed-comparable-uniform.js)
tests the 192 signed rectangular boxes around these centres, with
the full interval `epsilon in [0,10^-100]`. Here scale the
derivatives by epsilon rather than L: compute
`(C-1)/epsilon` using the difference of cubes,
`(W^2+1)/epsilon` using Z-C, and
`Re(k)/epsilon` by the square-root difference divided by
`sqrt(Z)+1`. Then `x-1=O(epsilon)),
`B_+,lambda=O(epsilon)`, `D'/p=O(epsilon)), and
`V_B''=O(epsilon)`. The resulting test is the real-positive
condition for p/epsilon. The boxes are rejected either by the shape
stationarity test or this scale test, for both opposite-pair signs.
This excludes the upper face region.

For the lower cut let h_1<=10^-300 after relabelling in increasing
h order. The upper cut just proved gives `1-h_j>10^-110`.
In a phase gauge t_2 real, the two other unit phases are within
`10^-39` of the pure imaginary axis for t_1 and the real axis
for t_3. Indeed the frame gives
`|cos(delta_12)|<=sqrt(2*10^-190)` and
`|sin(delta_23)|<=10^-40`. Put `nu=10^-5`.
If `|Q_2-Q_3|<=nu^2/10`, then
`|t_2^2-t_3^2|<.11 nu^2` and `|t_2^2+t_3^2|>=nu).
Thus `|Y_23|>80`, whereas each other term has magnitude at most 2
by its nearly opposite squared phases. Otherwise compare the Y terms
to their values at the ideal real and imaginary phases, with their
moduli held fixed. The ideal Y_23 is real with magnitude at least
`2 nu^4`. Its relative difference from the actual term is at most
`100*10^-39/|Q_2-Q_3|` by the product rule and the squared
denominator. The other ideal terms are purely imaginary, and each
changes by at most `1000*10^-39/nu^3`: their reference squared
phase difference has magnitude Q_1+Q_j>=2 nu, and the difference
of reciprocal squares is bounded by the phase perturbation times
a constant over that magnitude cubed. These strict inequalities
prevent cancellation of the real part for any signs. This completes
the lower face cut. Both exact interval replays are author checks.
