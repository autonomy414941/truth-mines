# Superlinear digit complexity for Euler's number and exponential values

The Results entry points in `TruthMines.Results.ExponentialDigits` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

For every integer $b\ge 2$, let $p_b(x,n)$ be the number of different
length-$n$ blocks anywhere in the fractional digits of $x$ in base $b$.
Then

$$
\lim_{n\to\infty}\frac{p_b(e,n)}{n}=+\infty .
$$

More generally, the same limit holds for **every irrational real $x$
algebraic over**

$$
X=\overline{\mathbf Q}\big(\exp(\alpha):\alpha\in\overline{\mathbf Q}\big).
$$

See [e_complexity_growth and exponential_complexity_growth](Digits.lean).
The definition of the [digits](../MahlerPeriods/DigitBlocks.lean) uses
successive floors. The [factor count](../MahlerPeriods/WordCount.lean)
counts distinct blocks, including overlapping occurrences.

There is also a uniform separation theorem. Fix $K\in\mathbf N$ and
$C\in\mathbf R$. For all sufficiently large $N$, take **any** word $v$
of length $N$ in the base-$b$ alphabet with at most $Km$ distinct length-$m$
factors for each $1\le m\le N$. The first $N$ fractional digits of $x$
and $v$ differ at more than $C\log N$ positions. Only factors contained
in the finite word count. The word can change at every $N$.
See [exponential_prefix_distance](Digits.lean).

## Comparison

[Adamczewski](https://arxiv.org/abs/1205.0961) obtained the first lower
bound for the complexity of $e$ using its irrationality exponent.
For exponent two, [Bugeaud and Kim, Theorem 1.4](https://arxiv.org/pdf/2510.02059#page=3)
give a lower bound of $8/7$ on the liminf of the ratio, and
[Bugeaud, Kaneko and Kim, Theorem 1.3](https://arxiv.org/pdf/2510.17177#page=3)
give $4/3$ on its limsup. Here the ratio eventually exceeds every constant.
The result gives neither a rate of divergence nor normality.

[Adamczewski and Bugeaud](https://annals.math.princeton.edu/2007/165-2/p04)
proved superlinear growth for irrational algebraic numbers.
The [curve-period result](../MahlerPeriods/README.md) treats numbers
algebraic over a field containing logarithms of algebraic numbers and
$\pi$. We use no hypothesis placing $e$ in that field.
The available [Subspace Theorem for exponential sums](../ExponentialSubspace/README.md)
has two restrictions. It is Archimedean, so the usual repetition argument
cannot cancel the powers of $b$ at the primes dividing $b$. And it only
gives a product estimate over the field $E$ generated over $\mathbf Q$
by exponential sums with rational Taylor moments. One cannot simply take
linear forms over $X$ in that estimate.

## How to use the restricted estimate

1. **Recover the frequencies.** For the Galois orbit $T$ of $\alpha$,
   the numbers $\sum_{z\in T}z^k e^z$ belong to $E$ because every Taylor
   moment is a rational power sum over the orbit. Multiplying the summands
   by the polynomial $\prod_{w\in T\setminus\{\alpha\}}(z-w)$ isolates
   $e^\alpha$ up to a nonzero algebraic factor. This puts $X$ in the
   [algebraic closure of $E$](ExponentialValues.lean).

2. **Descend the matrix pencil.** Suppose the numbers $y_i$ are linearly
   independent over $\overline{\mathbf Q}$ and multiplication by each of
   them sends a finite rational space $U$ into a finite rational space
   $V$ in a complex vector space. Write $A_i$ for the rational matrices
   in fixed bases. If $(\sum_i \lambda_i A_i)c=0$ for algebraic vectors
   $\lambda\ne0$ and $c\ne0$, normalize one coordinate of $c$ to one.
   Apply each Galois automorphism $\sigma$ to the matrix equation. Since
   $\sum_i\sigma(\lambda_i)y_i\ne0$, each $\sigma(c)$ gives a relation on
   the chosen basis of $U$. The sum over the finite orbit of $c$ gives
   a nonzero rational relation, a contradiction. This argument never
   assumes that a rational basis stays independent over the algebraic
   numbers. The [Nullstellensatz step](../MahlerPeriods/Pencil.lean)
   now preserves full column rank at every nonzero complex parameter.
   Hence a dependence of the $y_i$ over $E$ forces
   $$
   \dim_E\langle V\rangle_E+\dim_{\mathbf Q}U\le\dim_{\mathbf Q}V.
   $$
   See [RationalPencil](../MahlerPeriods/RationalPencil.lean).

3. **Pay for coefficients once.** Work with approximations over a fixed
   number field $F$, allowed to depend on the values but independent of
   the requested precision. The [rank iteration](../MahlerPeriods/Transfer.lean)
   uses rational dimensions $[F:\mathbf Q]\dim_F$ in the last inequality.
   Increase the number of multiplication steps by that fixed degree
   factor *before* selecting the precision and positions. The Archimedean
   product estimate retains at least half the rational rank of a box
   of approximants, so iteration contradicts the upper dimension bound.
   [FiniteCoefficients](../MahlerPeriods/FiniteCoefficients.lean)
   takes composita, clears denominators and applies this to monomials.

4. **Read the digits.** A linear bound at infinitely many lengths gives
   [rational tables](../MahlerPeriods/ReadSteps.lean) at a single sampling
   filter. For the distance assertion, use the
   [dyadic window argument](../MahlerPeriods/CommonWindows.lean) to pay
   for the differing digits by finitely many shifts at each precision.
   Either hypothesis puts $x$ in the approximation field over number
   fields. If $x$ were transcendental over $\overline{\mathbf Q}$,
   step 3 would keep it transcendental over $E$, contrary to step 1.
   Thus $x$ is algebraic over $\mathbf Q$. Only now do we use the
   [repetition](../MahlerPeriods/Repetitions.lean) and
   [error](../MahlerPeriods/BlockLoss.lean) estimates for periods,
   which apply to algebraic numbers.

## Lindemann–Weierstrass over Mahler values and sparse expansions

Let $M$ be the [field](../MahlerPeriods/Subseries.lean) generated over
$\overline{\mathbf Q}$ by the following numbers, with all choices of bases
and arguments allowed simultaneously.

* All [Mahler values](../MahlerPeriods/MahlerField.lean). These are values
  of scalar Mahler functions with algebraic Taylor coefficients at algebraic
  points in the open unit disk where the function is analytic. The defining
  equation may start at any iterate, and intermediate orbit points may be
  singular.
* The sums $\sum_{k\in A}a^{q^k}$ for **any** $A\subseteq\mathbf N$,
  $q\in\mathbf Z$, $q\ge 2$, and algebraic $a$ with $|a|<1$.
* Real numbers whose first $N$ fractional digits in some integer base
  differ from a word of linear complexity in $O(\log N)$ positions
  [for every sufficiently large $N$](../MahlerPeriods/LogErrorsField.lean).
  Both implied constants are fixed. The word can depend on $N$.

Write $M^{\rm alg}$ and $X^{\rm alg}$ for the relative algebraic closures
inside $\mathbf C$. Then **$M^{\rm alg}$ and $X^{\rm alg}$ are linearly
disjoint over $\overline{\mathbf Q}$**. In particular for every
$\mathbf Q$-linearly independent family $(\alpha_i)$ of algebraic numbers,
the family $(e^{\alpha_i})$ is algebraically independent over $M^{\rm alg}$.
See [combined_disjoint and lindemann_weierstrass_over_combined](Joint.lean).

[Adamczewski and Faverjon, Theorem 1.1 and Corollary 1.3](https://arxiv.org/pdf/2611.12396#page=3)
decompose relations *among* Mahler values by classes of bases and arguments.
Their [2024 lifting theorems](https://doi.org/10.5802/crmath.634) treat
relations within the $E$-function class and within the Mahler class
separately. Here the coefficient field on the exponential side is generated
by exponentials of algebraic numbers and then algebraically closed.
The [earlier disjointness theorem](../MahlerPeriods/Subseries.lean) for $M$
has curve periods on the other side. The two disjointness statements
do not by themselves imply disjointness from the compositum.

### The fixed field in the Mahler argument

The [definition of a system](../MahlerPeriods/Systems.lean) requires each
Taylor coefficient to be algebraic. To use the rational rank argument, we
need a single number field containing **all** the coefficients. Clear the
denominators separately in each row, writing

$$
D_i(z)f_i(z)=\sum_j R_{ij}(z) f_j(z^q),\qquad d_i=\operatorname{ord}_0 D_i.
$$

Adjoin the coefficients of $D_i,R_{ij}$ and the jets of all the $f_i$
through order $\max_i d_i$. For $n>\max_i d_i$ compare terms of degree
$n+d_i$. On the right every index of an $f_j$ is at most
$\lfloor(n+d_i)/q\rfloor<n$. On the left the coefficient of order $n$
in $f_i$ occurs with a nonzero multiplier and all other indices are smaller.
This [recurrence](../MahlerPeriods/TaylorRecurrence.lean) proves the
[common number field assertion](../MahlerPeriods/FiniteTaylor.lean) even
when entries of the transition matrix have poles at zero.

The [orbit construction](../MahlerPeriods/AnalyticValues.lean) adds one
finite extension for the coordinates of the weights and the argument.
Differentiation preserves the Taylor field. Using quotients of analytic
germs transports the result back across
[singular points](../MahlerPeriods/SingularValues.lean). For arbitrary
[subseries](../MahlerPeriods/SparseApproximation.lean) only the coordinates
of the partial sums and the powers of the argument are needed. All these
arguments work at every sampling filter. For the digit generators we
[choose a common filter](../MahlerPeriods/LogErrorsField.lean) for just
the finitely many generators entering a proposed relation. Finally
[algebraic disjointness](Disjoint.lean) passes to both algebraic closures
and implies linear disjointness over the algebraically closed base.
