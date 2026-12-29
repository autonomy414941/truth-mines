# Squarefree values in rectangles

Let $F\in\mathbb Z[X_1,\ldots,X_n]$ with $n\ge1$ be squarefree over
$\mathbb Q$. For an integer $q>0$ let $\rho(q)$ count **all** the zeros
of $F$ in $(\mathbb Z/q)^n$. Put

$$
\beta_m=\rho(m^2)/m^{2n},\qquad \delta_F=\prod_p(1-\beta_p).
$$

For positive integer sides $A=(A_1,\ldots,A_n)$ write $B(A)=\prod_i[0,A_i)$
and $V=\prod_i A_i$. For every $\epsilon>0$ and $1\le S\le\min_i A_i$,
[`SquarefreeBoxes.rectangles`](Results.lean) proves

$$
\left|\frac{\#\{x\in B(A)\cap\mathbb Z^n:F(x)\ \text{squarefree}\}}{V}
-\delta_F\right|\ll_{F,\epsilon} S^{-1/2+\epsilon}.
$$

There is no bound on $\max_i A_i$. [`strong_density`](Results.lean)
gives the limit along the product order as all sides tend to infinity.
The test uses Mathlib's `Squarefree` on $\mathbb Z$, so negative values
are included and zeros are excluded. [`results`](Results.lean) proves
$\sum_p\beta_p<\infty$, convergence of the product and positivity
exactly when no prime square divides every value.

## A stronger conclusion in cubes

Let $D_m(N)$ count integer points $x\in[0,N)^n$ with $F(x)\ne0$ and
$m^2\mid F(x)$. [`results`](Results.lean) also proves

$$
\sum_{m\ \text{squarefree}}
\left|D_m(N)-N^n\beta_m\right|
\ll_{F,\epsilon} N^{n-1/2+\epsilon}.
$$

The distinction between the two conclusions matters. For $F(t,x)=t+x^2$
the line $t=0$ contributes every squarefree divisor of $x$ to the sum
of actual counts. When the $x$ side is very long, throwing away such
a line in a divisor sum can cost far more than its number of points.
For general rectangles we compare squarefree proportions directly.

## Context

[Poonen, Theorem 3.2 and Section 2](https://math.mit.edu/~poonen/papers/sqfree.pdf#page=3)
obtained a density assuming abc and allowing a prescribed order of
limits. The [remark following Lemma 6.2](https://math.mit.edu/~poonen/papers/sqfree.pdf#page=10)
points out the difficulty with uniformity in the coefficients when
varying the sides together. Even for cubes, an estimate for each
fixed polynomial in one variable leaves this issue open. In particular
the [one-variable power-free theorem](../PolynomialPowerFree/README.md)
uses a Belyi polynomial that depends on the input.

The proof here constructs a spacing estimate simultaneously on all
fibres off a fixed exceptional equation. Its arithmetic input is the
rational Jacobian inequality of
[OpenAI, Family 383](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026).
[`generic_estimate`](Inequality.lean) applies
[`rationalJacobianBound_of_jointRadical`](../../Core/NumberTheory/Vojta/Unbounded/Switch/RationalJacobianBound.lean)
to a finite family of triangular maps. See [Core/NOTICE](../../Core/NOTICE)
for provenance and the scope of the extraction.

## Uniformity on a varying fibre

Write $f(x)=F(t,x)$ for a specialization in the last variable.
For this part the variables are positive and bounded by $H$.
Fix a small $\eta>0$. Choose $k$ with $k\eta\ge n+2$.
Use $n$ common coordinates $u=(t,c)$, including a centre $c$, and
$k$ further coordinates $x_j$. A chart fixes $u$ and sends each $x_j$
to a polynomial $q_j(u,x_j)$. Its [logarithmic Jacobian](Charts.lean)
relative to the ordinary coordinate differentials is

$$
\left(\prod_i u_i^{-1}\right)\prod_j\frac{\partial_{x_j}q_j}{q_j}.
$$

Use the chart of differences $q_j=x_j-c$ and every selection of
$q_j=f(x_j)$ or $q_j=x_j$. These choices are made **before**
specifying any primes, moduli, residue classes or thresholds.
[Generic](Generic.lean) and [Lift](Lift.lean) turn failure away from
every proper hypersurface into a generic sequence with algebraically
independent coordinates in an ultraproduct. Its generated field has
the height control needed by the rational inequality. The resulting
exceptional equation and lower bound on $H$ work for every selection
of one of the charts at each place.

Suppose $x_j$ and $c$ are in the same class modulo $b$, with
$0<|x_j-c|\le R$. Suppose $g_j^2\mid f(x_j)\ne0$ and
$\gcd(g_j,bf'(x_j))=1$, with $g_j>1$.
At infinity use the differences. At a prime dividing $b$ they supply
at least $k$ contributions of the valuation of $b$, with one unit of
truncated penalty for the entire chart. Elsewhere select $f$ precisely
on coordinates with that prime dividing $g_j$. The derivative is a
unit there. The square supplies enough to pay for the penalty and
retain a contribution from $g_j$. [Global](Global.lean),
[Differences](Differences.lean) and [Slopes](Slopes.lean) give

$$
(k-1)\log b+\sum_j\log g_j\le(n+1)\log H+k\log R.
$$

If $b\le Z\le H$ and $b g_j>Z$ for every $j$, the displayed
inequality forces $R>Z/H^\eta$. [Grid](Grid.lean) and
[Cluster](Cluster.lean) first specialize the exceptional equation,
multiplied by the differences, at a fixed choice of vertical
coordinates which keeps it nonzero as a polynomial of $t$. Outside
that base equation, every sufficiently large finite grid of candidate
points contains an admissible configuration. Thus a short interval
holds only boundedly many points in one class.
[`class_bound`](Uniform.lean) gives $O(H^{1+\eta}/Z)$ points in
that class. For $b>Z$ ordinary congruence spacing suffices.

### Primes of bad reduction

[Clearing](Clearing.lean) descends a Bézout identity for $F$ and
$\partial_x F$ to a nonzero polynomial $G(t)$ in the base.
For squarefree $m>Z$ with $m^2\mid f(x)\ne0$, put
$b=\gcd(m,|G(t)|)$ and $g=m/b$. Away from $G(t)=0$, the primes of
$g$ satisfy the derivative condition. The possible $b$ and classes
modulo $b$ cost $O(H^\eta)$ in total, after adjusting $\eta$.
This uses [Roots](Roots.lean), [Choices](Choices.lean) and
[Classes](Classes.lean) in two different settings.

* In a cube an [integral shear](Preparation.lean) gives a nonzero
  constant leading coefficient. Only a fixed finite set of primes
  can kill the entire reduction.
* On an original coordinate line we keep its direction. If the
  content has a repeated prime, every value fails the squarefree
  test. Otherwise $b^2\mid f(x)$ implies $b\mid f_{\rm prim}(x)$,
  and the primitive part has nonzero reduction at every prime.

[FibreBound](FibreBound.lean) and [Exceptional](Exceptional.lean)
absorb the origin and bounded heights. All exceptional loci are fixed
before $Z$ is chosen.

## Passing to the sieve

In a cube, the shear costs only a bounded factor in side length.
[Projected](Projected.lean) charges at most $O(N^{n-1})$ points
to exceptional fibres using Schwartz–Zippel. [Tail](Tail.lean)
then bounds the number of nonzero values with a squarefree $m>Z$
as above by $O(N^{n+\eta}/Z)$ for $0<Z\le N$. Counting incidences
costs a divisor bound for each nonzero value.
[Incidences](Incidences.lean) and [Weighted](Weighted.lean) give

$$
\sum_{m\ \text{squarefree}} \min(m,N)D_m(N)\ll N^{n+\eta}
$$

for any $\eta>0$. For $m\le M$ use complete blocks of side $m^2$
in a cube of side $M^2$. The [block counts](Periods.lean) include
the zeros of $F$ while $D_m$ omits them. Their difference is at
most $\deg(F)(M^2)^{n-1}$ for each $m$. Charging this error in the
moment above gives [an average bound](Average.lean)
$\sum_{m\le M,\ m\ \text{squarefree}} m^2\beta_m\ll M^{1+\eta}$.

For $m^2\le N$, [Comparison](Comparison.lean) bounds the discrepancy
by $O(N^{n-1}(\deg F+m^2\beta_m))$, including the deleted zeros.
For $m^2>N$ bound the counts by the moment and the expected terms
by the tail from the average bound. [Scaling](Scaling.lean) and
[Distribution](Distribution.lean) sum these two ranges.
[CRT](CRT.lean), [Density](Density.lean) and [Sieve](Sieve.lean)
then compare the finite inclusion-exclusion sums and pass to the limit.

## Removing the aspect-ratio restriction

The shear and the estimate for entire exceptional fibres used in
the cube argument can both lose uniformity in a long thin box.
Instead compare prefixes on the original coordinate lines.

On each good line of height at most $H$, let $d_m(L)$ count the
nonzero values divisible by $m^2$ in $[0,L)$. For squarefree content
[Slice](Slice.lean) gives the uniform bound
$\sum_{m\ \text{squarefree}}\min(m,H)d_m(H)\ll H^{1+\eta}$.
For $H/2\le L\le H$ the periodic main terms cancel in
$d_m(L)-(L/H)d_m(H)$. For $m\le\sqrt H$, a complete period is
visible at length $H$. Its root count is at most
$2m^2(d_m(H)+\deg f)/H$, including zeros. Larger moduli need only
monotonicity. [Interval](Exceptional.lean) and [Prefix](../../Core/NumberTheory/PowerFree/EulerSieve.lean)
sum the resulting errors and pass through the finite sieve.
Thus the [squarefree means](Axis.lean) differ by
$O(H^{-1/2+\eta})$, including the case of nonsquarefree content.

[Lines](Lines.lean) pulls the exceptional equation for each direction
back to the ambient space and takes their product $P$. Use the
squarefree indicator with $P=0$ removed throughout. On any line
either this function vanishes identically or the line is good and
the removal costs at most a fixed number of points by [Mask](Mask.lean).
This single choice prevents the cost of exceptional lines from
accumulating over arbitrarily many changes of side lengths.

[Rectangles](Rectangles.lean) averages the line estimate by exchanging
one coordinate with a fresh interval variable. [Shortening](Shortening.lean)
caps all sides at $H$ if they are at most $2H$. Iterating from
$2^k S\ge\max A_i$ down to $S$ costs a geometric sum
$O(S^{-1/2+\eta})$ for $0<\eta<1/2$, uniformly in $k$
([Dyadic](Dyadic.lean)). [RectZeros](RectZeros.lean) applies
Schwartz–Zippel with the actual side lengths in the two endpoint
boxes. Restoring $P=0$ costs $O(1/S)$ in each. Finally
[Passage](Passage.lean) compares with the cube theorem at side $S$.
