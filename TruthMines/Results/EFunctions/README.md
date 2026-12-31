# The Archimedean Subspace Theorem for E-values

The Results entry points in `TruthMines.Results.EFunctions` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

Write
$$
 f(z)=\sum_{n\ge0}a_n\frac{z^n}{n!}.
$$
A **strict E-function** satisfies a nonzero homogeneous linear differential
equation over a number field with polynomial coefficients. The $a_n$ lie
in that field. For some $H\ge 1$ all conjugates of $a_n$ have modulus at
most $H^{n+1}$, and for each $n$ a positive integer at most $H^{n+1}$
clears the algebraic denominators of $a_0,\dots,a_n$ simultaneously.
See [IsStrict](NumberFields.lean), [DFinite](Projection.lean) and, for
the rational case, [IsEFunction](Holonomic.lean) and [Height](Jets.lean).

Let $E_0$ be the field generated over $\mathbf Q$ by **all** $f(1)$ with
$a_n\in\mathbf Q$. Let $E$ be the field obtained by adjoining these
numbers to $\overline{\mathbf Q}$. In particular $E$ contains the
values of strict E-functions with algebraic coefficients at algebraic
arguments, taking a common number field of definition. We impose no
condition on the singularities of the given equations.

## Results

[**Subspace Theorem**](Main.lean). If $d\ge 2$ and $L_1,\ldots,L_d$
are independent linear forms in $d$ variables with coefficients in
$E_0$, then for each $\varepsilon>0$ the nonzero integer solutions of
$$
  \prod_{i=1}^{d}|L_i(x)|\le \|x\|_\infty^{-\varepsilon}
$$
lie in finitely many proper rational linear subspaces. This is a
one-place theorem. The field includes quotients and the forms may
involve unrelated systems.

[**Mixed algebraic independence**](Applications.lean). Let $M$ be the
[combined field](../MahlerPeriods/Subseries.lean) generated over
$\overline{\mathbf Q}$ by the following numbers.

* All [scalar Mahler values](../MahlerPeriods/MahlerField.lean) at
  algebraic points in the open unit disk where the function is analytic.
  The equation need not be regular there or along the orbit.
* All sums $\sum_{k\in A}a^{q^k}$ for algebraic $|a|<1$, integers $q\ge2$
  and arbitrary $A\subseteq\mathbf N$.
* Real numbers whose [prefixes](../MahlerPeriods/LogErrorsField.lean) in
  some integer base differ in $O(\log N)$ positions from length-$N$
  words of uniformly linear factor complexity for all large $N$.

The relative algebraic closures of $M$ and $E$ in $\mathbf C$ are
**linearly disjoint over $\overline{\mathbf Q}$**. Thus any family in
one closure algebraically independent over the algebraic numbers stays
algebraically independent over the other closure.

[**Digit complexity**](Applications.lean). For every irrational real $x$
algebraic over $E$, in every integer base $b\ge 2$, the number of
distinct blocks of length $n$ in the fractional digits of $x$ divided
by $n$ tends to infinity. Moreover, fix $K\in\mathbf N$ and $C\in\mathbf R$.
For all sufficiently large $N$, the first $N$ digits differ in more than
$C\log N$ positions from **every** length-$N$ word with at most $Km$
distinct factors of length $m$ for each $1\le m\le N$.

For a concrete example [BesselDigits](BesselDigits.lean) proves the
block growth assertion for
$$
 I_0(2)=\sum_{n\ge0}\frac{1}{(n!)^2}.
$$
[Bessel](Bessel.lean) checks the Taylor conditions and the equation
$zy''+y'=4zy$ of $I_0(2z)$. The even Taylor derivatives are central
binomial coefficients. Multiplication by $(n!)^2$ clears the partial
sum through $n$ and leaves a positive tail tending to zero, proving
irrationality.

## Comparison

[Chudnovsky, Fischler and Rivoal, Theorem 1](https://hexagonmath.org/pdf/2612.00136v1#page=3)
give the sharp exponent for **one** linear form in selected rational
Taylor E-values. See also the
[effective one-form result](https://hexagonmath.org/2612.00250v2).
Here different factors can contribute different amounts to the saving.
For instance in the three forms $x_0,x_1-\alpha x_0,x_2-\beta x_0$,
two simultaneous errors of orders $H^{-0.4}$ and $H^{-0.7}$ give a
power saving at height $H$ even when $|x_0|$ is comparable to $H$.
Neither error by itself is small enough for a contradiction from
the one-form estimate.

The earlier [exponential-sum theorem](../ExponentialSubspace/README.md)
uses constant-coefficient systems. Its finite frequency construction
does not supply the new lift or the zero estimate for polynomial
connections. The [curve-period theorem](../../Core/NumberTheory/Transcendence/Proofs/CurvePeriodSubspace.lean)
has another coefficient field. We use no inclusion of E-values in it.

[Adamczewski and Faverjon](https://doi.org/10.5802/crmath.634) describe
relations within the E and Mahler classes separately.
The mixed result extends the [exponential case](../ExponentialDigits/README.md)
to arbitrary strict E-functions. In particular it allows all bases and
arguments in $M$ simultaneously. The extension to algebraic coefficients
in these applications is made **after** applying the product theorem
over $E_0$.

## Proof

### Uniform vanishing bounds

Use a polynomial connection $D=g\,d/dz+A$ and polynomial-linear
tests $f_j$ with values in $\mathbf Q[[z]]$. A test has weight $b_j$.
[Compatibility](Compatibility.lean) ensures that applying $D$ lowers
the guaranteed orders of vanishing by at most one. Coordinate tests
of weight zero can be added to ensure full rank.

1. Choose a maximal independent family of [invariant lines](InvariantLines.lean)
   over $\mathbf Q(z)$. In these coordinates the ratios of two nonzero
   coordinates of an invariant vector satisfy fixed logarithmic
   derivative equations. Each ratio is therefore determined up to a
   constant. After scaling, every invariant vector lies in a fixed
   finite-dimensional rational space. For any fixed power-series test
   its nonzero values on this space have [bounded order](Orders.lean).
2. The maximal [minors](Minors.lean) of any stable frame span an
   invariant line in an exterior power. Consequently a nonzero
   [test determinant](Tests.lean) has order at zero at most the order
   of any nonzero coordinate minor plus a uniform constant.
3. On a stable space of rank $r$ let $c$ be the maximum total weight
   of a basis of restricted tests. Choose a [minimal rank](Minimal.lean)
   among those with $c<Br$. On this space take $Rc<rN$ with $N<RB$.
   The [auxiliary polynomial](Auxiliary.lean) $P$ of degree at most $Nt$
   has integral divided-power coefficients of size $\exp(O(t))$.
   It achieves order $Rtb_j-O(1)$ on every test, by maximality of the
   chosen basis and Cramer's rule.
4. In the [cyclic module](CyclicFrame.lean) of $P$ the first $s$ rows
   $D^iP$ have rank $s$ if that module has rank $s$. This uses the
   [dual annihilator argument](../../Core/LinearAlgebra/Determinant/Cyclic.lean).
   The determinant comparison forces order at least $Rt c_s-O(1)$
   for a nonzero coordinate minor of degree at most $sNt+O(1)$.
   A proper rank $s<r$ would give $c_s\ge Bs$ by minimality, impossible.
   In full rank the [order left at one](ZeroEstimate.lean) is at most
   $(rN-Rc)t+O(1)$.

### Removing singularities

This step has no ordinary-point assumption. Take a polynomially
independent basis $F$ of rank $d$ with $1$ in the polynomial span.
Suppose its derivative values at one have rational rank $s<d$.
Project their Taylor series at one onto each of the $s$ rational
coordinates. A scalar [Euler equation](Euler.lean) gives a recurrence
with a nonzero indicial polynomial. For the first $3t$ derivatives
a common denominator and the cleared sizes are
[bounded by](Simultaneous.lean) $t^{Ct}$, with $C$ independent of $N$.

For the single test $P\mapsto P\cdot F$, every nonzero stable space has
cost one. Set $R=dN-1$. The [scalar construction](ScalarAuxiliary.lean)
gives order at least $Rt-O(1)$ at zero and a Wronskian of order less
than $2t$ at one. If a rational functional kills the first $3t$
derivatives of $P\cdot F$ at one, the [adjugate identity](JetRank.lean)
forces it to kill increasingly many initial derivative values of $F$.
So one can choose $s$ derivatives giving a nonsingular coordinate matrix.
After multiplying by $(Nt)!$ and the common denominator, replace one
column by the actual linear combination, whose size is bounded using
the tail at zero. The [determinant inequality](Independence.lean) gives
$$
 t^{Rt}\ \ll\ t^{(N+C+6)ts},
$$
impossible for sufficiently large fixed $N$.

Select $d$ derivatives with independent values. These functions are
polynomially independent by stripping common factors $z-1$ from any
relation. The same argument makes every rational representation of an
arithmetic member regular at one. Thus [regularization](Regularize.lean)
gives one common system $gF'=AF$ with $g(1)\ne0$.
This proof assumes neither of the external inputs in the
[formal statement of the one-form result](https://hexagonmath.org/pdf/2612.00136v1#page=4).
For another approach to the classical singularity and lifting theorems
see [Adamczewski and Faverjon](https://arxiv.org/abs/2611.02907).

### Keeping the weights separate

Clear the inverse matrix to obtain
$a(L^{-1})_{i\ell}=c_{\ell i} F(1)$ for rational rows $c_{\ell i}$.
Solve $gH'=-HA$, $H(1)=I$, in formal series at one using the
[formal initial-value theorem](../../Core/Algebra/PowerSeries/LinearSystem.lean).
Let $W_m$ be the polynomial span of monomials of degree at most $m$
in its entries. Rank $r_m$ grows at most polynomially. For a box with
$\sum b_\ell<Bd$ we can therefore choose $m$ with
$r_{m+1}\sum b_\ell<Bdr_m$.

Use $W_m^d$ as source. In the coordinates of $W_{m+1}$ form the
[tests](LiftedRows.lean) given by
$\sum_i c_{\ell i} H P_i F$. Here only the coefficients of $F$ are
expanded in the basis at one. The resulting tests are polynomial
combinations of the original series at zero. The differential terms
of $H$ and $F$ cancel. For each $\ell$, every coordinate has weight
$b_\ell$ and its multiplier is a fixed constant times $L_\ell(x)$.
[Evaluation at one](LiftedValues.lean) recovers the rational
observation $\sum_i x_i P_i(1)$.

At an [ordinary point](OrdinaryPoint.lean) the order bound on the
Wronskian gives spanning after $O((rN-Rc)t+1)$ derivatives.
Choosing $rN-Rc$ small relative to $RB-N$ leaves room for their
height cost. In the box $|L_\ell(x)|\le t^{Rt(b_\ell-B)}$ the
[cleared observations](Vanish.lean) are integers of absolute value
less than one. Detection on the chosen stable space forces a fixed
proper rational equation on $x$. Finally [rounding](../../Core/NumberTheory/Transcendence/Shared/DiscreteLinearForms.lean)
uses finitely many boxes.

### Passing to the two applications

[Projection](Projection.lean) restricts the scalar equation to rational
coordinates. A nonzero rational polynomial multiple of its leading
coefficient clears the denominator. The integral basis and its trace
dual give the arithmetic bounds, including after [rescaling](Rescale.lean).
Thus [IsStrict.mem](Values.lean) puts each value in $E$.

The [transfer argument](../MahlerPeriods/ProductField.lean) uses the product
estimate over $E_0$ on rational coordinates of approximations in a fixed
number field, then passes to relative algebraic closures. Its two inputs
are the [matrix pencil](../MahlerPeriods/RationalPencil.lean) and the
[rank iteration](../MahlerPeriods/Transfer.lean) from the exponential
case. The same argument at a sampling filter from low-complexity prefixes
first forces $x$ into the algebraic numbers. The [repetition and distance
bounds](../MahlerPeriods/ProductDigits.lean) for algebraic numbers finish
the digit assertions.
