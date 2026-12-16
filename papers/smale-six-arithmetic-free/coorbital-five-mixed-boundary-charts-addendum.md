# Boundary charts for the remaining mixed-phase search

**Draft author candidate.** The mixed-phase first, stationary, real
critical-value, and second critical-value conditions used in the
[finite-set reduction](coorbital-five-mixed-phase-finite-addendum.md)
exclude all escape cases of the real-frame parameter space, including
the singular end where a triplet mass and its signed square root both
vanish. This is a compactification analysis for checking the remaining
finite interior candidates. The compact region is not quantified here
and those interior candidates are not excluded. The previously proved
abstract finiteness by itself already rules out an infinite sequence of
distinct physical exceptions; the point here is to eliminate the
specific spurious limiting charts of the necessary equation system.

## Which faces require computation?

Let Q_i=|t_i|^2 for the signed square roots of the inverse reciprocal
positions. The real and imaginary rows of
`sqrt(B_i) t_i/Q_i` have equal norm and are orthogonal by the
reciprocal moment equation. If n is their unit real normal and
`h_i=n_i^2`, their Gram projector gives
```
B_i proportional to Q_i (1-h_i),
cos(arg t_i-arg t_j)=-n_i n_j/sqrt((1-h_i)(1-h_j)).
```
The cross phases have equal modulus; thus a necessary triangle
inequality holds for the amplitudes `Q_i^(3/2)(1-h_i)`.
All arguments below refer to sequences in the real-frame chart with
these positive masses and sign choices; pass to a subsequence to fix
signs and convergent projective shape ratios.

Normalize max Q_i=1. If two Q_i tend to zero, the amplitude triangle
forces the remaining h to tend to 1. The two small t phases are
then asymptotically orthogonal. The two cross stationary terms involving
the largest t have leading terms `t_i^3 t_large`. The remaining
term is smaller: orthogonality keeps its squared-position difference
bounded below by a constant times the sum of its squared moduli.
Cancellation first requires the two small moduli to be comparable
and then their cubed phase ratio to be real up to sign. This
contradicts the orthogonal limit. If only one Q_i tends to zero,
its two stationary terms tend to zero; the other two squared
positions must approach opposites with equal moduli, since their
single remaining stationary term must vanish and cannot collide.
The triangle amplitudes of those two labels then have equal limit,
so their h have equal limit. Since their phases are orthogonal,
at least one of those h is zero in the limit and hence both are.
Thus the h vertex is at the small-Q label.

If Q remain mutually comparable but one h tends to zero away from
a vertex, exactly one h tends to zero. The other two t can be made
real in the limit and the remaining one purely imaginary. The
same-phase pair cannot collide: it would have the only divergent
stationary term. Otherwise its stationary term is real nonzero,
and the other two purely imaginary. No signed sum vanishes.
This leaves only an h vertex with Q comparable or with the
vertex label Q tending to zero.

In both vertex charts the vertex label has vanishing weight,
and the other two t become orthogonal. In the comparable chart
their limiting amplitudes must be equal, by the first coefficient,
giving equal limiting weights and moduli on those two labels.
They must have opposite cross phases (a same-phase pair of
orthogonal nonzero terms cannot cancel). Thus the vertex label can
be called 1 with the same phase as label 2, the minority phase is
label 3, and we can set `B=(epsilon,1,C)`, `t=(T,1,W)`.
In the small-Q chart amplitude equality and the same phase
conclusion also follow, since the vertex-label amplitude vanishes.
Write `tau=±1` and fix the gauge so `W→i tau`.
The reciprocal moment and cross modulus then give the exact identities
```
W=i tau sqrt(C/(1+epsilon/T^2)),
C^3=|1+epsilon T|^2 |1+epsilon/T^2|.
```
In the small-Q chart `epsilon/|T|^2→0` by the frame weight formula.

## Comparable square-root moduli at the vertex

Use signed direct edge signs (s,r,w), independently ±1, so the
triplet direct energy is
```
i [s epsilon T/(1-T^2) + r epsilon C T W/(W^2-T^2)
   + w C W/(W^2-1)].
```
As before, a single collision of squared positions cannot occur at
a stationary limit (the heavy squared positions are distinct).
The order-epsilon shape potential up to a shape-independent term is
`F(T)=i s T/(1-T^2)+tau r T/(1+T^2)`.
Stationarity at the limit forces
`i s(1+T^2)^3+tau r(1-T^2)^3=0`. Thus
`T^2=±i d` with `d in {2-sqrt(3),1,2+sqrt(3)}` and the appropriate
sign relation. These roots are simple for the shape derivative.

Let C=1+epsilon c1+o(epsilon) and x=1+epsilon xi+o(epsilon), where
x is the opposite large-pair square-root ratio. The two exact identities
above and the first cross coefficient give
```
c1=2 Re(T)/3,
xi=tau(Im(T)+Im(1/T^2)/2)/3.
```
For example k=-(1+epsilon T)/(C W)=i tau exp(i epsilon
(Im(T)+Im(1/T^2)/2)+o(epsilon)), and
`x^3=|i(1-k)/(1+k)|`.
In the notation of the previous quadratic coefficient, the leading
`lambda/epsilon` and `B_+/epsilon` are respectively
```
lambda1= -tau r T(1-T^2)/(2(1+T^2)^2)
          +tau w (1/T^2-c1)/8,
Bp1=T^2-2c1+1/T^2.
```
Here the reciprocal normal m is varied by replacing the denominator
of W by `1+epsilon/T^2-m` before differentiating; the heavy-pair
direct term has zero first derivative at W=i tau.
The shape second derivative divided by epsilon tends to F''.
The derivative D' divided by p epsilon tends to
`(i+tau)(1-1/T^3)`. These quantities are evaluated at the limiting
T, and neither latter factor used as a divisor vanishes.

From the quadratic critical-value coefficient the candidate pair
scale therefore satisfies
```
lim p/epsilon =
 2 F'' xi [-s_A(2 lambda1-Bp1)/4+4 lambda1]
    / ((i+tau)^2 (1-1/T^3)^2).
```
The factor s_A is the direct pair sign, since the pair derivative
factor l(x) equals `-s_A (x-1)/4+o(x-1)`.
The [exact verifier](verify-coorbital-mixed-vertex-limit.py) checks all
192 signed algebraic values in Q(sqrt(2),sqrt(3),i). Every imaginary
part has magnitude greater than 1/50, using rational enclosures
of the basis radicals. Thus a real positive pair scale is impossible.

## The small square root at the vertex

Let `rho=|T|→0`, `t=T/rho`, `L=epsilon/rho^2→0`, and
`z=t^-2=a+i b` for real a,b. Set `U_0=(2/3)a+i b).
The exact modulus equation gives
`C-1=L a/3+o(L)`, and `W^2+1=L U_0+o(L)`.
In the shape stationarity equation the two small-light edge
derivatives contribute `epsilon(i s+tau r)+o(epsilon)).
The heavy-pair derivative contributes
`tau w epsilon L (U_0+o(1))/(4 T^3)`: use
`W_T=epsilon W/(T^3(1+epsilon/T^2))` and
the factor W^2+1 in the direct derivative.
Since U_0 has modulus bounded away from zero, stationarity forces
`e=epsilon/rho^5) bounded away from zero and infinity, and in
the limit
```
i s+tau r=-tau w e U_0/(4 t^3).
```

The physical signed triplet direct value is real. Its two small-light
terms have leading sum `epsilon T(i s+tau r)), and the heavy-pair
shape correction is `-tau w L^2 U_0^2/16), by the second derivative
at W=i tau; its remaining leading term `tau w C/2` is real.
Using the stationary balance and `epsilon rho e=L^2`, the imaginary
part divided by L^2 is therefore
`-tau w Im(U_0 z/4+U_0^2/16)=-tau w a b/2`.
Thus a b=0. If z were real then U_0/t^3 would be purely real or purely
imaginary, contradicting the stationary balance with both s,r nonzero.
Hence z=i b, b=±1.

In this limit `lambda/L→tau w z/8`, `B_+/L→z`, and
`(x-1)/L→tau b/6`. When differentiating the shape equations keep the
masses fixed, so the leading shape Hessian is
`-5 tau w epsilon L z/(4 T^4)`. This comes from differentiating
`T^-3((epsilon/T^2)-(C-1))), with
`C-1=o(L)` at the limiting direction. The leading first-coefficient
shape derivative is `-p(i+tau)epsilon/T^3`.
Consequently `(D'/p)^2/(2V_B'')→-4i/(5w)`.
The second critical-value equation now gives
```
lim p/L^2 = -(5/24) [tau w s_A (1-tau w/4)/4 + 1/2] < 0.
```
This contradicts positive pair scale. The strict sign holds for either
pair sign s_A and either sign tau w. This closes the singular
small-square-root vertex chart.

The remaining task is to turn these face calculations into explicit
search bounds or use them with algebraic root isolation, and eliminate
mixed-phase candidates in the interior. These are author checks, not
independent review or Lean formalization.
