# Distinct integral twists of a separable polynomial

Let $F \in \mathbb Z[X]$ be separable over $\mathbb Q$ of degree $n$.
For $k\ge 2$ let $N_{F,k}(D)$ count the **signed** $k$-free integers
$d$ with $|d|\le D$ admitting at least one solution of

$$
d y^k = F(x), \qquad x,y\in\mathbb Z,\quad y\ne 0.
$$

There is no bound on either solution coordinate. Each $d$ counts once.

## Results

[§1, Conjecture 1(i) of Granville's preprint](https://dms.umontreal.ca/~andrew/PDF/hyperelliptics.pdf#page=3)
asks for a positive-constant asymptotic when $k=2$ and $n\ge 3$.
Theorem 2 there proves it under abc for polynomials of degree at least
seven split into distinct linear factors over $\mathbb Q$.
[`quadratic_twists`](Results.lean) gives, for **every** $n\ge 3$
and every $\varepsilon>0$,

$$
N_{F,2}(D)=\kappa_{F,2}D^{1/n}
  +O_{F,\varepsilon}\left(D^{2/(3n-2)+\varepsilon}\right),
\qquad \kappa_{F,2}>0 .
$$

This includes irreducible cubics, with error exponent $2/7+\varepsilon$.
The Lean statement uses Mathlib's `Squarefree` on $\mathbb Z$ directly.

[`power_twists`](Results.lean) proves the integral-point prediction of
[§11](https://dms.umontreal.ca/~andrew/PDF/hyperelliptics.pdf#page=18)
in the separable setting, including every $k\ge3$ and $n\ge2$.
For $n(k-1)>k$, put $r=k/n$ and $a=1+\max(1,r)$. Then

$$
N_{F,k}(D)=\kappa_{F,k}D^{1/n}
  +O_{F,k,\varepsilon}\left(D^{\eta+\varepsilon}\right),
\qquad \eta=\frac{a}{n(a+k-1)-k}<\frac1n .
$$

The formal results include the limit of $N_{F,k}(D)/D^{1/n}$ and
hold without any unproved number-theoretic hypothesis. The [twist
definition](Twists.lean) uses [`Free`](../../Core/NumberTheory/PowerFree/EulerSieve.lean)
on $|d|$, excluding zero and all multiples of a prime $k$th power.

## The constant

Write $L$ for the leading coefficient and $\rho(q)$ for the number
of roots of $F$ modulo $q$. For $y\ge1$ put

$$
m_y = \sum_{j\ge1}\mu(j)\frac{\rho((yj)^k)}{(yj)^k}.
$$

[`mass`](../../Core/NumberTheory/PowerFree/ExactExtractionDefs.lean) indexes this inclusion-exclusion series by
finite sets of primes. It gives the density of $x$ for which $y^k$
is the largest $k$th power dividing the nonzero integer $F(x)$.
[`leading`](Estimate.lean) is the positive number

$$
\kappa_{F,k}=s b |L|^{-1/n} \sum_{y\ge1} y^r m_y .
$$

* $s=2$ for odd $k$ and $s=1$ for even $k$. When $k$ is odd, either
  sign of $d$ occurs by changing the sign of the solution coordinate $y$.
* $b=1$ if some integer $c$ satisfies $F(c-X)=F(X)$, or if $k$ is
  odd and some integer $c$ satisfies $F(c-X)=-F(X)$. Otherwise $b=2$.
  In the first case a single ray suffices to represent the twists.

[Mass](Mass.lean) proves nonnegativity, the existence of a positive
term, and summability with any weight $y^t$ for $t<k-1$. Positivity
allows fixed power divisors, even when $m_1=0$.

## How the count works

Let $X=D^{1/n}$. First take $y>0$ and identify the two twist signs
when $k$ is odd. If there is a reflection as above, restrict the inputs
to $2x\ge c$.

1. **Small extractions.** An input with extraction $y$ has size at most
   $|L|^{-1/n}X y^r+O_F(1)$. [Windows](Windows.lean) replaces the
   height condition on each ray by an interval with bounded endpoint
   error. [Distribution](Distribution.lean) sums the absolute errors
   of exact extraction counts even with a different endpoint for every
   $y$. For endpoints at most $M$ the sum is $O(M^{1/k+\delta})$
   for each $\delta>0$. This uses the repository's existing
   [power-divisor estimate](../../Core/NumberTheory/PowerFree/BelyiDivisors.lean)
   and the fact that a modulus $m=yj$ occurs for at most $\tau(m)$
   different extractions.
2. **Passing to distinct twists.** Fix two extractions $y,v$ and a
   dyadic range for $H=|d|^{1/n}$. The integral coordinate
   $U(x)=nLx+[X^{n-1}]F$ satisfies
   $|U(x)|=A H y^r+O_F(1/(H y^r))$ for some $A>0$.
   For two pairs $(x,z)$ and $(x_0,z_0)$ in this range, each pair
   representing a common twist label, the [integer determinant](Determinant.lean)
   $|U(x)||U(z_0)|-|U(z)||U(x_0)|$ is
   $O_F((y/v)^r+(v/y)^r)$. Fixing the anchor pair and the determinant
   leaves finitely many lines. A line with too many points forces
   $F(\alpha X+\beta)=w F(X)$ for rational $\alpha,\beta,w$, $w\ne0$.
   If $w\ne1$, the fixed point is a simple root, so differentiation gives
   $\alpha=w$. Comparing leading terms gives $\alpha^n=w$. [Rigidity](Rigidity.lean)
   and [Lines](Lines.lean) exclude all such off-diagonal families on
   the chosen side. Summation gives a [collision bound](PairSum.lean)
   $O(X^\delta T^{a+\delta})$ for $y,v\le T$.
3. **Unbounded extractions.** The power-divisor moment weights each input
   with $Y<y\le 2Y$ by at least $Y^{k-1}$. On both rays the interval
   has size $O(XY^r)$. [Tail](Tail.lean) sums these estimates for
   $y>T$ to get $O(X^{1+\delta} T^{r(1+\delta)-(k-1)})$ when $\delta$
   is sufficiently small. This is uniform over all finite subsets of the
   tail, enough for a [choice of witnesses](Twists.lean) for every twist.
   The [tail of the constant](Constant.lean) costs $O(XT^{r-(k-1)+\delta})$.
4. **Balance.** Take $X=T^{a+k-1-r}$. The collisions and tails balance
   up to arbitrarily small losses. The remaining [sieve and endpoint
   errors](MainTerm.lean) cost $O(T+(XT^r)^{1/k+\delta})$, within the same
   bound since $(a+k-1)/k\le a$. [Estimate](Estimate.lean) restores
   the signs and converts back to $D$.
