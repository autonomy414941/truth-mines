# What the annular kernels already imply for Korenblum's problem

A single sequence supported in degrees 0 through 30 passes all the annular
kernel, sharp circle and three-circle tests at **every** radius
$6911/13100 \le c < 1$, yet has strictly negative signed Bergman moment.
The two-measure criterion of Wikström therefore fails throughout this
interval. The result bounds the reach of the coefficient method. The
actual Korenblum constant remains open.

## The comparison with prior work

In the normalized Bergman space $A^2(\mathbb D)$ the problem asks for the
largest inner radius $c$ for which pointwise domination $|f|\le |g|$ on
$c<|z|<1$ implies $\|f\|_2\le\|g\|_2$. With Taylor coefficients $a_k,b_k$,
the signed data are $d_k=|b_k|^2-|a_k|^2$. The desired squared norm
difference is $\sum_{k\ge0}d_k/(k+1)$. Write $x_k=(-d_k)_+$, $y_k=(d_k)_+$,
$q=c^2$ and $t=\rho^2$.

* [Frank Wikström, *Contractive multipliers on annular Hardy spaces and
  Korenblum's constant*](https://arxiv.org/pdf/2611.39110), Theorem 1.2
  and Propositions 4.6–4.7, obtains kernel and sharp circle inequalities
  from analytic domination. Theorem 5.1 combines them using two measures.
  The paper proves $c_2\ge0.52755$. Proposition 7.2 gives a 21-entry
  obstruction to the criterion for $c\ge0.527558$ and checks the circle
  inequalities separately. Remark 7.3(a) reports a floating-point
  threshold near $0.5275572$ and suggests that the kernels determine
  the limit of the combined method.
* [Lluis Eriksson, *Universal Sharp Korenblum Radius, Quantitative Stability,
  and Single-Measure Obstructions in Radial Fock and Weighted Bergman
  Spaces*](https://airr.science/papers/ARR-2026-3W2EB0ER0V9XV8DZ/),
  Theorem 1.5(1), equation (13), obtains a three-circle comparison for
  analytically dominated pairs. Part (2) concerns the extra hypothesis
  $x_0=0$. We make no assertion about the optimum with that restriction.

The results here concern **arbitrary signed data**. No holomorphic
realization is assumed. The implication holds at every $0<c<1$,
independently of the Bergman weights. The new exact obstruction radius
satisfies $0.527557251 < 6911/13100 < 0.527557252 < 0.527558$.
The numerical estimate in Remark 7.3(a) is distinct from the previously
certified bound. We do not claim an exact threshold.

## Theorems

All names below are in `TruthMines.Results.KorenblumKernelInequalities`.
See [`Statement.lean`](Statement.lean) for the claims and [`Solution.lean`](Solution.lean) for the certified entry points.

For $d\in\mathbb R^{\mathbb N}$ assume $\sum_k |d_k|t^k<\infty$ for each
$q<t<1$. The kernel tests require

$$
\sum_k d_k\,\frac{(1+s)q^k}{q^k+s}\ge0 \qquad(s>0).
$$

Define

$$
\Phi(z)=\prod_{j\ge0}\frac{1-zq^j}{1+zq^j},\qquad
\sigma(t)=\Phi(c)^2\Phi(t)\Phi(q/t),\qquad
\beta_c(t)=\frac{1-\sigma(t)}{1+\sigma(t)}.
$$

Here $\Phi(t)$ includes the factor $(1-t)/(1+t)$ from Wikström's
equation (26). At the inner endpoint $\beta_c(q)=1$.

* [`sampled_variation`](KernelImplication.lean) needs only the tests at
  $s=(c/t)q^j$ for $j\in\mathbb Z$ and summability at the chosen
  $q<t<1$. It proves $\sigma(t)\sum_k|d_k|t^k\le\sum_k d_kt^k$.
* [`kernel_iff_kernel_and_circle`](KernelImplication.lean) shows the
  kernel tests already imply
  $\sum_k x_kt^k\le\beta_c(t)\sum_k y_kt^k$ for $q\le t<1$.
* [`kernel_implies_three_circle` and `kernel_iff_all_tests`](ThreeCircle.lean)
  show that adding both the sharp circles and all of the following
  comparisons leaves the feasible signed sequences unchanged. For
  $q<t<1$, $s,\lambda\ge0$ and $s+\lambda>0$,

$$
\sum_k \frac{x_k}{1+s q^{-k}+\lambda\beta_c(t)t^{-k}}
\ \le\
\sum_k \frac{y_k}{1+s q^{-k}+\lambda t^{-k}}.
$$

* [`coefficient_obstruction`](Obstruction.lean) proves the uniform
  finite witness statement above. In particular, allowing all three-circle
  tests cannot remedy the failure at this radius.
* [`no_moment_criterion`](MomentCriterion.lean) rules out precisely the
  pair of inequalities (27) for every $6911/13100\le c<1$.
  For finite positive measures $\mu,\nu$ on the real line with
  $\mu(\{1\})=0$, put
  $H_k=\int_{(0,\infty)} (1+s)q^k/(q^k+s)\,d\nu(s)$.
  It is impossible to have, for every $k\ge0$,

$$
\int_{[q,1]}\beta_c(t)t^k\,d\mu(t)+H_k
\ \le\ \frac1{k+1}\ \le\
\int_{[q,1]}t^k\,d\mu(t)+H_k.
$$

## Proof outline

**Circle bounds.** Put $v_k=d_kt^k$ and
$u_j=t^j/(1+(c/t)q^j)$ on the integers. The sampled kernel tests say
$u*v\ge0$. The sequence $u$ satisfies
$(1+cbq^j)u_{j+1}=(a+cq^j)u_j$ with $(a,b)=(t,q/t)$.
The point mass at zero satisfies the same relation with $a=b=-c$.
Subtracting $b$ times the forward translate, then $a$ times the backward
translate of the result, replaces $(a,b)$ by $(qa,qb)$. Both iterations,
normalized at zero, converge with a common summable bound to $c^{j^2}$.
The upper and lower variation estimates for the two convolutions meet
at this Gaussian. The accumulated factors are exactly the four products
in $\sigma$. The endpoint follows by taking $s\to\infty$ in the kernels.
See [Variation](Variation.lean), [GaussianLimit](GaussianLimit.lean) and
[SharpCircle](SharpCircle.lean).

**Three circles.** Separation in the product topology shows that every
choice $\beta_c(t)t^k\le h_k\le t^k$ is a pointwise limit of positive
mixtures of $1/(1+pz)$ on $z=q^{-k}$, $p>0$. A positive rank-one update
of a diagonal matrix and the spectral theorem preserve this family of
mixtures under $h\mapsto h/(1+bzh)$. Inversion of the argument gives
the analogous constant term. Choose the upper endpoint for negative
$d_k$ and the lower endpoint otherwise, then transform $h$ to
$h/(\lambda\beta_c(t)+(1+sz)h)$. For $s,\lambda>0$ the transformed
approximants are bounded by $q^k/s$. The limit $s\downarrow0$ uses
summability at $t$, and $\lambda=0$ is a kernel test. See
[CircleInterpolation](CircleInterpolation.lean), [Stieltjes](Stieltjes.lean)
and [SeriesComparison](SeriesComparison.lean).

**Rational certificate.** [BergmanWitness](BergmanWitness.lean) uses
the polynomial construction in Wikström's Section 7. Put
$U=13100^{60}$, $u_i=6911^{2i}13100^{2(30-i)}$ for $0\le i\le30$.
The 14 integers $r$ in `roots` were found by approximating the roots
of a monic polynomial for the shifted Hankel form and scaling by
$10^{23}$. Only the resulting integers enter the proof. With
$P(Y)=Y\prod_r(rU-10^{23}Y)^2$, Lagrange interpolation gives

$$
\sum_{i=0}^{30}d_i\frac{(1+s)u_i}{u_i+sU}
=\frac{(1+s)P(sU)}{\prod_{j=0}^{30}(sU+u_j)}\ge0 .
$$

For the other sign, `BergmanWitness.check_pos` checks that the sum of
integer lower bounds for $-d_i/(i+1)$ is positive by kernel reduction.
[`kernel_mono`](Obstruction.lean) propagates the same data to every
larger inner radius below one. Integrating the two comparisons for this
finite sequence gives the contradiction to (27).
