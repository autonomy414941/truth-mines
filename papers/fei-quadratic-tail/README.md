# The extreme small-coefficient tail of Fourier entropy

Proof draft for external novelty and proof review. No kernel-checked
proof is claimed. The Fourier entropy--influence conjecture remains
open.

For p_S=hat(f)(S)^2, let T_r(A,f) be the sum of
p_S log_2(1/p_S) over |S|>=r, p_S>0, and
log_2(1/p_S)>=A |S|^2. Then, over nonconstant Boolean signs,
```
sup_f T_1(A,f)/I(f) = (1+o(1)) A 2^(-A/2).
```
For each fixed integer r>=1, the exponential rate of the corresponding
supremum is r/2: its base-two logarithm divided by A tends to -r/2.
The upper bound also applies to real |f|<=1 with the unnormalized
squared Fourier coefficients and L1 edge variation in place of I.
This controls only the indicated tail. In particular the interval
between linear and quadratic surprise in the Fourier degree remains
uncontrolled at the scale required for FEI.

## A bounded-capacity flow certificate

Use natural logarithms within the convex penalty
psi(x)=x^2(3-2 log |x|), psi(0)=0, on [-1,1]. It is convex,
and its Fenchel conjugate satisfies, uniformly for
2^(-j-1)<|a|<=2^(-j), j large,
psi*(a)>=c a^2/(j+1) for an absolute c>0. For example substitute
x with the sign of a and magnitude |a|/(32(j+1)) in the supremum.
For chosen Fourier labels take a_S=psi'(hat(f)(S)), and put the
other a_S to zero. At the chosen labels Fenchel equality then
gives
```
sum psi(hat(f)(S)) = E f G - sum psi*(a_S),   G=sum a_S chi_S.
```
The tangent is allowed at the endpoints of the domain, though
only very small coefficients will be used here.

Write an antisymmetric edge flow as phi_i(x), where
phi_i(x^i)=-phi_i(x). Its divergence is sum_i phi_i(x).
If |phi_i|<=C and G=div(phi)+R, summation by parts gives
E f G <= C TV(f)+E|R|, with
TV(f)=sum_i E| (f(x)-f(x^i))/2 |. For signs this is I(f).
It thus suffices to route the selected G with residual norm at
most sum psi*(a_S).

Consider one coefficient layer 2^(-j-1)<|a_S|<=2^(-j), with
maximum Fourier degree k>=2. Here and below each layer has its
own k, and layers need not have the same maximal degree. Fix
a real q>2. Choose capacity c_j, and set
```
D=floor(4^j [ c c_j^(q-1)/
              ((j+1)(q-1)^((k-1)q/2)) ]^(2/(q-2))).
```
The small constant c is at most the constant in the conjugate
bound. If a vertex lies in at most D currently unassigned
supports, assign those supports to the vertex and delete it;
repeat until the remaining support hypergraph has minimum
degree >D (ignore isolated vertices). The assigned part gives
phi_i=sum_{S assigned to i} a_S chi_S. It is antisymmetric and
each i has at most D terms. Clip it to [-c_j,c_j]. After factoring
chi_i, Bonami's inequality for degree at most k-1, together
with (|x|-c_j)_+ <= |x|^q/c_j^(q-1), gives
```
E |phi_i-clip(phi_i)|
 <= (q-1)^((k-1)q/2) sigma_i^q / c_j^(q-1)
 <= c sigma_i^2/(j+1),  sigma_i^2=sum_{S assigned to i} a_S^2.
```
These residuals fit the conjugate penalties of the assigned
coefficients.

Let M be the number of supports left in the core. If it is
nonempty, its vertex count u obeys
D < sum_{l=0}^{k-1} binom(u-1,l) <= u^(k-1), and kM>uD.
Thus M>=D^(k/(k-1))/k. Discard the entire core as a residual
when M>=C_0 (j+1)^2 4^j: its L1 norm is at most sqrt(M)2^-j
by Parseval, no larger than the sum of its M conjugate penalties
for a sufficiently large absolute C_0. No coefficient is
charged twice.

Set c_j=2^(-b j/k), with 0<b<1. Choose q sufficiently large so
(q-1)b/(q-2)<1. For j>=B k^2 with B sufficiently large depending
on b and q, the core threshold holds. Indeed the lower bound on
(k-1) log_2 M after subtracting 2j(k-1) is at least
```
[2-2(q-1)b/(q-2)] j - O_q(k^2+k log(j+1)).
```
The floor in D loses at most one logarithmic unit here, because
the unfloored expression is exponentially large for j>=B k^2.
The displayed quantity exceeds
(k-1)log_2(C_0(j+1)^2) for large B; use k<=sqrt(j/B) and
log(j+1)=o(sqrt(j)). This proves the required bound with universal
constants once b,q are fixed.

## Summing layers and finding the sharp rate

If u=log_2(1/hat(f)(S)^2), the tangent magnitude is
4(1+(ln 2)u/2)2^(-u/2). Hence, for any fixed gamma<1/2 and
sufficiently large A, the chosen labels u>=A |S|^2 satisfy
j>=gamma A |S|^2. For the selected degrees at least r>=2, every
nonempty layer thus has j>=gamma A k^2 and j>=gamma A r^2.
Superposing the clipped flows and using a triangle inequality
for their residuals gives total capacity at most
```
sum_{j>=gamma A r^2} 2^(-b sqrt(gamma A j))
 = O_{b,gamma,r}(2^(-b gamma A r)).
```
The estimate follows by an integral comparison with the
substitution y=sqrt(gamma A j). Converting the psi bound to
base-two entropy proves the upper exponential rate r/2, taking
b and gamma arbitrarily close to 1 and 1/2, respectively.
For r=2 choose specifically b=.55, gamma=.49, q=4; the answer is
then O(2^(-.539 A)), smaller than the level-one regime.
For singletons, |hat(f)({i})|<=E|D_i f| immediately gives
T_1(A,f) restricted to degree one <=A 2^(-A/2) TV(f) for all
large A, by monotonicity of x log_2(1/x^2) there.

For the matching leading constant, take a sign of the OR of
q0 disjoint width-s AND gates (tribes). Every singleton
Fourier amplitude equals its coordinate influence by monotonicity,
namely a=2^(1-s)(1-2^-s)^(q0-1). Choose s=floor(A/2)+1 and
the least positive q0 such that a<=2^(-A/2). Then
a/2^(-A/2) tends to one, and the singleton contribution divided
by total influence is a log_2(1/a^2). This matches the full
upper bound to leading constant.

For each higher fixed cutoff r, let f_n be the sign of
S_n/sqrt(n)-t, with S_n the sum of n independent cube bits.
Use any fixed t with He_(r-1)(t) nonzero. Its normalized level-r
coefficient, paired with the normalized elementary symmetric
degree-r polynomial, converges to a nonzero Gaussian Hermite
coefficient. Indeed the coefficient of z^r in
product_i (1+z x_i/sqrt(n)) converges jointly with S_n/sqrt(n)
to the coefficient of z^r in exp(zZ-z^2/2); these are fixed-degree
polynomials in the normalized sum with bounded second moments.
Pairing with the threshold converges by the central limit theorem,
the absence of an atom at t, and uniform integrability. The
Hermite integral is nonzero by integration by parts. Thus each
degree-r coefficient squared is Theta_r(n^-r), with the total
degree-r mass bounded away from zero. The influence is O(sqrt(n))
by the largest-binomial-atom bound. Choose n to be a sufficiently
large fixed multiple of 2^(Ar), so the degree-r coefficients
qualify. The ratio is at least Omega_r(A 2^(-Ar/2)), giving the
matching exponential rate.

## Relation to existing bounds

The external problem is the
[Fourier entropy--influence conjecture](https://teorth.github.io/optimizationproblems/constants/71a.html).
The second-sensitivity-moment bound in
[Upper bounds on Fourier entropy](https://doi.org/10.1016/j.tcs.2016.05.006)
concerns the total entropy. This draft instead isolates a
coefficientwise tail and evaluates its supremum normalized by
first-moment influence as the quadratic threshold grows. It does
not improve an unconditional asymptotic bound on total Fourier
entropy. The entropy and influence facts for tribes are classical;
the claim for review is the upper bound on the extreme tail.

Run `python3 -E -B -O papers/fei-quadratic-tail/check.py` for
exact small-cube and rational lower-witness checks. It does not
verify the uniform upper-bound proof or the Hermite limit.
