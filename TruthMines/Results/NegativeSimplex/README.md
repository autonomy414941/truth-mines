# Negative Gaussian simplex stability with a uniform relative error

[Isaksson and Mossel, Conjecture 1.4(ii)](https://arxiv.org/abs/0903.3362)
asks if the regular simplex minimizes same-label probability under
negative Gaussian correlation. This directory proves a multiplicative
approximation, uniform in the number of labels and the ambient dimension.
Exact minimization remains open in general.

## Result

Let $X,Z$ be independent standard Gaussian vectors, $Y=-tX+\sqrt{1-t^2}Z$,
and let $A$ be any measurable assignment of probabilities to $q$ labels.
Write
$$
S_{-t}(A)=\mathbb E\sum_i A_i(X)A_i(Y).
$$
This includes all deterministic partitions. The two draws use the same
assignment with independent label randomness, with no balance requirement.
The simplex assignment $S$ chooses the largest of $q$ independent standard
Gaussian scores. Subtracting their common average leaves the winner unchanged
and realizes the regular simplex in its usual $(q-1)$-dimensional span.

Set $m_q=\mathbb E\max_{i\le q} X_i$ for independent standard normal scores,
$U_q=q m_q^2/(q-1)$, and $\lambda=t/(1-t)$.
For **every $q\ge3$ and $0\le t\le1/107$**, in every finite positive dimension,
the following inequalities hold.

$$
q S_{-t}(A)\ge \exp(-\lambda U_q-9000t^2),
\qquad
q S_{-t}(S)\le \exp(-\lambda U_q+9000t^2).
$$

The formal claim definitions are in [Statement.lean](Statement.lean) and the
headline proofs (`uniform_lower`, `uniform_upper`, `negative_simplex`) are in
[Solution.lean](Solution.lean). In particular `negative_simplex` proves

$$
S_{-t}(S)\le \exp(18000t^2)\, S_{-t}(A).
$$

The constants are explicit and loose. The point is the quadratic order in
$t$ for the **logarithmic** gap with no dependence on $q$.
It covers arbitrary joint limits $t\downarrow0$, $q\to\infty$,
including $t\log q\to\infty$. In this regime even an additive error
$o(1/q)$ can be much larger than the simplex probability itself.
For instance one may take $t=1/\sqrt{\log q}$ for sufficiently large $q$.

## Comparison

The original Gaussian conjecture includes every negative correlation.
The voting and MAX-$q$-CUT regime has $t\le1/(q-1)$.
[KKMO, Proposition 11.4](https://www.stat.berkeley.edu/~mossel/publications/max_cut_final.pdf)
addresses the endpoint, and
[Prajapati, Theorem 1](https://github.com/infinityscroll/jmlr-research-notes/tree/fb35eb0e4b162d697bdcafabf847211b1a9744fe/preprints/negative-voting-simplex)
claims exact optimality in that regime for all sufficiently large $q$.
We make no priority claim for the overlapping regime.
Here the upper endpoint for $t$ is an absolute constant.

Applying [Borell's inequality](https://arxiv.org/abs/1210.4126)
to each cell separately discards compatibility of the cells.
Even for equal masses, the resulting scalar halfspace benchmark has
logarithmic derivative $-(q\varphi(b))^2$ at $t=0$, where
$\varphi$ is the standard normal density and $\Pr[X_1>b]=1/q$.
This follows by differentiating the bivariate density at independence.
The simplex derivative is $-U_q$. The halfspace benchmark misses a
nonvanishing part of this coefficient even as $q$ grows.

For clarity, the following comparison is elementary background outside
the formal theorem. With $\Phi$ the normal CDF, write
$
q\varphi(b)-m_q
=q\int_{\mathbb R}(x-b)
 \big(\mathbf 1_{x>b}-\Phi(x)^{q-1}\big)\varphi(x)\,dx .
$
The integrand is nonnegative. For $b\ge1$, restrict to
$[b+1/(2b),b+1/b]$. On this interval $\varphi(x)$ is at least a
constant times $\varphi(b)$, and $1-\Phi(x)$ is at least a constant
times $\varphi(b)/b$ by integration up to $b+2/b$. Since
$\varphi(b)/b\ge1/q$, the factor $1-\Phi(x)^{q-1}$ is bounded away
from zero. Thus $q\varphi(b)-m_q\gtrsim 1/b$, and
$(q\varphi(b))^2-m_q^2$ is bounded below by a positive constant.
The correction $U_q-m_q^2$ tends to zero by [Growth.lean](Growth.lean).
Our bounds retain the simplex coefficient uniformly, even when a Taylor
expansion of the agreement itself has ceased to be useful.

## Lower bound

* [Kernel.lean](Kernel.lean) derives the Gaussian density $K_t$ relative
  to two independent Gaussians. It uses translation of real Wick
  exponentials to avoid evaluating a dimension-dependent determinant.
* For a cell of mass $p>0$ with conditional mean $\mu$, couple a standard
  Gaussian $X$ to a sample $Y$ from the conditional law. Put
  $W=\mathbb E\|Y-X-\mu\|^2$. Give two independent copies of this
  coupling the density $K_t(X,X')$. The marginal couplings stay fixed.
  A tangent bound on the exponential of the change in log density yields
  $$
  S_{-t}(\text{cell})\ge p^2
  \exp\left(-\lambda\|\mu\|^2-\frac{2t^2}{1-t^2}W\right).
  $$
  The terms linear in displacement cancel by Gaussian regression.
  The centered cross term uses Gaussian maximal correlation, proved for
  the lifted law by projecting in real $L^2$. See
  [Correlation.lean](Correlation.lean) through [Transport.lean](Transport.lean).
* Choose $a\ge1$ by $a\exp(a^2/2)=q$.
  The central estimate is a coupling with
  $W\le33+54(a^2-\|\mu\|^2)+1008/(qp)$.
  For dual potentials, take slices perpendicular to the conditional mean.
  Apply the [Gaussian marginal inequality](../Quantization/Prekopa.lean)
  in the transverse variables, then use a Laplace density on the scale
  $1/a$ around $a$ in the remaining variable. This scale recovers the
  factor $a$ in the equation for $q$. See [Slice.lean](Slice.lean)
  and [Transverse.lean](Transverse.lean).
  [Dual.lean](Dual.lean) passes from bounded continuous potentials to
  actual couplings by finite approximation, convex separation and
  lifting the resulting finite plan. A constant loss here affects only
  the term multiplied by $t^2$.
* Sum using an exponential tangent that remains valid for zero cell
  masses. The coefficient of the weighted sum of squared centroids has
  the correct sign up to $t=1/107$. The sharp Gaussian quantization
  theorem from [Quantization/Solution.lean](../Quantization/Solution.lean) bounds that sum
  by $U_q$. The estimate $a^2-U_q\le36$ completes the argument.

## Upper bound

[Copula.lean](Copula.lean) conditions on the candidate winner. Opposite
monotonicity bounds the joint lower-tail probability of each competing
pair by the product of its marginals. Thus $q S_{-t}(S)$ is at most the
mean of the scalar $K_t$ evaluated at two independent maxima $M,M'$.
The maximum satisfies
$$
\mathbb E\exp\left((a|M-a|+(M-a)^2/2)/6\right)\le14.
$$
This controls every order of the exponential remainder around $a$
and gives the desired bound with $m_q^2$ in place of $U_q$.

The difference $U_q-m_q^2=U_q/q$ matters when $t<U_q/q$.
In that range [Entries.lean](Entries.lean) computes the second Gaussian
chaos of the winner using permutation and reflection symmetries.
[Maximum.lean](Maximum.lean) bounds the variance contribution by
replacing one score with a fresh challenger and integrating the
overshoot. [Small.lean](Small.lean) uses these estimates to retain
the exact linear coefficient and finish the uniform comparison.
