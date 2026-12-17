# Four-adder entropy for bounded density with arbitrary marginals

For four iid binary-cube inputs at Rényi order 3/2, write p/U=1+g.
If |g|<=13/50, the uniform law strictly maximizes output entropy
unless p=U, in every dimension. The result assumes neither fairness
of marginals nor any reflection, Fourier support or Fourier-l1 cap.
At fair marginals the separate theorem with bound 2/5 is stronger.
This advances a restricted case of
[Gu, Conjecture 5.4](https://arxiv.org/pdf/1809.07364#page=21),
not the unrestricted conjecture.

Use A,B=-b,C,D, t_j, I2=E(t_1t_2), I3=E(t_1t_3),
I4=E(t_1t_4), T=E t_1^2 and the fair output escort nu from the
preceding proof. Put M=13/50, s=57/40. The test 1+s t_1 is positive.
Split the density perturbation as g=l+r, where l is the Walsh
degree-one component and r all degrees at least two. Write
T_l/T=x, T_r/T=w=1-x; when T=0, g=0. Let rho=b/A.

The degree-three contribution to the Fenchel bound is

    6 E t_3 + 9 s I2 - (s^3/2) E t_1^3.

We group this expression before taking absolute values, including
all positions of the resampled probe row. This cancellation is
needed for the singleton component. The degree-two pair contribution
is bounded below by -9 T (rho*x+rho^3*w). The terms of degree at least
four retain the estimates

    |I3|/T <= M^2 (.824 x+.687 w),
    |E t_4|/T <= M^2 (.386 x+.386^2 w),
    |I4|/T <= M^3.

The first two follow from the same split of weighted multiplier
norms as in bounded_fair_no_symmetry: the probe prefactor is now
lambda_p (minimum degree one) and the true-role damping uses the
degree-one and degree-two values. The fifth-order bound is from
the verified five-replica operator.

## Cancellation of singleton triangles

A triple of distinct Walsh supports contributes only if its XOR
is zero. For two singletons i,j and the pair {i,j}, sum first over
the possible probe roles. In terms of the sum of unweighted Fourier
amplitude products over ordered distinct i,j, the aggregate cubic
coefficient is

    K = 18 b^2 + 9s A(A-2b) - (3/2)s^3 A^2.

For example, the probe expectation contributes A^2+2AB before its
coefficient 9s is applied: the probe on the two-point support gives
A^2, and each of the singleton probe roles gives AB. The ordered
amplitude sum is E_U[g l^2], with its diagonal zero (E g=0);
its absolute value is <=M ||l||_2^2 = M T_l/A. Exact constants
give |K|/A<.054.

Next consider one singleton i and two nonsingleton sets whose XOR
is {i}. They are W and W union {i}, with i outside W and m=|W|>=2.
For each such **unordered** triple of distinct supports the first
two cubic terms give coefficient
36 B^(m+1)+18s[A B^m+A^m(A+B)].
The probe cube contributes -3s^3 A^(m+1). To handle the part of the
probe cube with only r factors, write its expectation as
E[t_(1,r)^2 t_1] - E[t_(1,l) t_(1,r)^2].
The first term costs at most M T_r; the second adds s^3 A^(m+1)
to the preceding mixed coefficient. Thus the normalized mixed
coefficient, after removing A^(m+1), is

    c0 + c1 (-rho)^m,
    c0 = 18s(1-rho)-2s^3,  c1=18s-36rho.

Put h_l=T_sqrt(A)l and h_r=T_sqrt(A)r. The sum of mixed amplitude
products including A^(m+1) is E_U[h_l h_r^2]/2, since each
unordered pair W,W union {i} is counted twice in the cube integral.
With the extra multiplier (-rho)^m it is
E_U[h_l (T_(i sqrt(rho))h_r)^2]/(2i sqrt(rho)); all surviving
pairs have degree sum 2m+1, so the complex degree multiplier gives
exactly the stated phase and factor.

By the fourth moment bound for a linear Rademacher sum,
||h_l||_4<=3^(1/4) sqrt(T_l). Real and complex L2 to L^(8/3)
contractions (interpolated between order two and four) and
3^(1/4) sqrt(A)<=A^(1/3) give
||h_r||_(8/3)^2<=T_r^(2/3)||r||_2^(2/3).
For the complex multiplier this bound acquires an extra rho^2,
since every support in r has degree at least two; division by
sqrt(rho) leaves rho^(3/2). As T<=A M^2, the sum of both mixed
cubic contributions is bounded in absolute value by

    M T sqrt(x) w^(2/3) * [3^(1/4) A^(1/6)/2]
                              * (|c0|+|c1| rho^(3/2))
    <= 5.14 M T sqrt(x) w^(2/3).

The zero-singleton terms of E t3 and I2 are bounded by the old
degree-at-least-two estimates applied just to r:
|E t3(r)|<=.166 M T_r and |I2(r)|<=.807 M T_r.
Together with the residual probe-cube cost M T_r, this completes
the bound for all cubic terms.

## Comparison

Divide the Fenchel inequality's gain over the fair power by T>0.
The preceding estimates give a lower bound

    6s-1.5s^2-9(.484 x+.484^3 w)
    - M[(.996+7.263s+.5s^3)w+5.14 sqrt(x) w^(2/3)+.054x]
    - 6s M^2(.824 x+.687 w)
    - 1.5 M^2(.386 x+.386^2 w)
    - 1.5s M^3.

An exact one-dimensional interval check on x in [0,1] verifies a
positive margin in 70 intervals. The scalar arithmetic and the
five-replica certificate are checked separately. Run:

    python3 -E -B -O papers/four-adder-two-walsh/verify_parity_gated_bias.py
    python3 -E -B -O papers/four-adder-two-walsh/verify_bounded_any_marginal.py
    python3 -E -B -O papers/four-adder-two-walsh/verify_five_probe.py

The analytic reduction is a prose proof, not Lean-verified or
independently reviewed.

## Raising the cap to .33 with unequal probe weights

The same strict conclusion holds with |p/U-1|<=**33/100**.
It requires a different test and retaining the actual residual
spectral energy: use the positive part of 1+a t_l+b_* t_r,
with a=31/20 and b_*=9/10. The extra dimensionless variables
are x=T_l/T and z=T/M^2 for M=.33; w=1-x and v=1-z x/A.
Thus ||l||_2^2=M^2 z x/A, ||r||_2^2<=M^2 v and
z<=A^2/(w+A x). All statements below apply to nonzero T.

**Even degree credit.** Let y be the degree-two fraction of T.
Because the remaining degree-three-and-up energy is at most
A^3 times its unweighted energy, T_r<=A^3 ||r||_2^2+(1-A)T_2.
Hence y >= [w-A^3 v/z]_+/(1-A). The pair term is bounded
below by -9[(b/A)x+(b/A)^3(w-y)]+9(b/A)^2 y after normalization.
In particular, configurations maximizing the total energy z
cannot simultaneously discard the beneficial degree-two pair term.

**Cubic cancellation.** Repeat the singleton-triangle calculation
with the weight a or b_* according to the probe role. For two
singletons and their union, the coefficient on the ordered
singleton amplitude sum is now
18 b^2+9[b_* A^2+2a AB]-(3/2)a^2 b_* A^2.
Its absolute value divided by A is <.813. For one singleton and
two higher supports, the same two products S and S_rho occur.
After using t_r^3=t_r^2 t_1-t_l t_r^2 in the residual test cube,
the constants replacing c0,c1 are
18 b_*(1-rho)-3a b_*^2+b_*^3 and 18a-36rho. Retain the actual T
and ||r||_2 in their L4 and L^(8/3) Holder bounds, instead of
replacing T by its upper bound A M^2. The absolute loss divided
by T from these triangles is <=5.84 M z^(1/6) sqrt(x) w^(2/3) v^(1/3).
This bound includes the t_l t_r^2 piece restored from the
all-residual test cube.

For the pure r contributions use the following stronger normalized
bounds, retaining the energy dependence:

    6 |E t3(r)|/T <= 6 M sqrt(z) w^(3/2),
    9 b_* |I2(r)|/T <= 9 b_* M z^(3/64) w^(67/64) v^(29/64),
    (b_*^3/2) |E[t_r^2 t_1]|/T <= (b_*^3/2) M w.

The second follows from the same L2/4/4 probe contraction with
energy exponents 9/16,49/64,49/64, which sum to 67/32.
The contraction costs satisfy the inequalities with these powers
of sqrt(A); this and all following constants are checked exactly.

**Higher-degree terms.** Put G=a l+b_* r and J=a^2 x+b_*^2 w.
In the four-row ordinary quartic use energy exponent 49/64
at each position. In the one-probe/three-row moment use
exponent 47/64 at each ordinary row and the L2 probe norm
directly, split at singleton degree. In the five-replica
moment use the previous 2/21 and 10/21 energy exponents.
The respective normalized bounds are

    |E t4|/T <= M^2 z^(17/32),
    |E[t_G t3]|/T <= M^2 z^(13/128)
                         sqrt(.974 a^2 z x/A + .949 b_*^2 v),
    |E[t_G t4]|/T <= M^3 J^(1/21)
                            (a^2 z x/A+b_*^2 v)^(19/42).

Here t_G is the conditional probe of G. Probe constants .974
and .949 bound the squared and fourth powers of lambda_p.
These terms appear in the Fenchel lower margin with coefficients
3/2, 6, and 3/2, respectively. The positive quadratic probe
gain, less the cost of its square, is 6(a x+b_* w)-(3/2)J.

**Clipping cost.** The untruncated test is 1+b_* t_1+(a-b_*)t_l.
Put delta=a-b_*, q=1-b_*M>0. Under the reference escort,
each M_1(K) is symmetric and subgaussian with variance proxy
A: the second moment equals A, the fourth and sixth moments
are <=3A^2 and <=15A^3 respectively; higher even moments
are at most the sixth moment (|M_1|<=1), while the Gaussian
moments grow from order six since 7A>1.
Thus t_l is subgaussian with variance proxy T_l.
Clipping increases the linear Fenchel test, since R>=0; it
increases the cubic cost by at most
(1/2) E[(delta |t_l|-q)_+^3]. Integrating the two-sided
subgaussian tail and using (q+u)^2>=q^2+2qu bounds this
cost divided by T by 6 delta^6 (A M^2)^2/q^3 < .0048.

The new normalized margin is now a function of x and
z in their displayed feasible region. The exact verifier
parameterizes z=t*A^2/(w+A x), 0<=t<=1, substitutes a
certified lower bound on y, and checks the positive margin
by 2465 outward-rounded boxes. Run
`python3 -E -B -O papers/four-adder-two-walsh/verify_bounded_any_033.py`
in addition to the scalar and moment verifiers above.
No further bound on p or its marginals is used. The reduction
is not Lean-verified or independently reviewed.
