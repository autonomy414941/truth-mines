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
