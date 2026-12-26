# How many primitive triples have small radicals?

## Mazur's question

For a nonzero integer $x$, let $P(x)=\log|x|/\log\operatorname{rad}(|x|)$,
with $P(\pm1)=\infty$. [Mazur, pp. 197–198](https://wstein.org/people/mazur/papers/questions_about_numbers.pdf#page=3)
asks how many ordered triples of nonzero integers with

$$
A+B+C=0,\quad \gcd(A,B)=1,\quad \max(|A|,|B|,|C|)<X
$$

satisfy $P(A)\ge a$, $P(B)\ge b$ and $P(C)\ge c$.
[`TruthMines.Results.AbcCounting.powered_count`](Results.lean) gives

$$
X^{D-\epsilon}<\#S(a,b,c;X)<X^{D+\epsilon},
\qquad D=1/a+1/b+1/c-1,
$$

for every fixed $a,b,c\ge1$ with $D>0$, every $\epsilon>0$ and all
sufficiently large real $X$. [`Powered`](Powered.lean) uses the equivalent
logarithmic inequality, including at the units.

[`mazur_count`](Results.lean) proves [Kane's Conjecture 2](https://cseweb.ucsd.edu/~dakane/ABC2.pdf#page=1)
with its own conventions. The cutoff is weak, the three conditions are
$\operatorname{rad}(|A|)\le |A|^a$ and its analogues,
$0<a,b,c\le1$, and $D=a+b+c-1$. Kane's Theorems 1 and 2 give a lower
bound $\gg X^D/\log^2 X$ and an upper bound
$\ll_\epsilon X^{D+\epsilon}+X^{1+\epsilon}$. The new range for the
exponent is $0<D<1$. The argument below proves both sides within Lean.

## A uniform estimate

Write $R=\operatorname{rad}(abc)$ for a positive primitive $a+b=c$.
[`ratio_count`](../../Core/NumberTheory/AbcCounting/RatioCount.lean) proves, **uniformly** in $T>0$ and $X\ge1$,

$$
\#\{(a,b,c):c\le X,\ R\le Tc\}\ll_\epsilon T X^\epsilon.
$$

Both orders of the addends count. There is also a local version.
For $a\le b$, $T\ge1$ and any closed interval $I$ in the
$-\log(a/c)$ coordinate, [`local_count`](../../Core/NumberTheory/AbcCounting/RatioCount.lean) gives a bound
$\ll_\epsilon X^\epsilon(1+T|I|)$ independent of the position of $I$.
Its formal parameters are $\log X$, $\log T$, the left endpoint and
the length. The signed version ([`signed_count`](../../Core/NumberTheory/AbcCounting/SignedTriples.lean)) follows by recording the global sign
and the position of a term of largest modulus.

For the product condition, let $N_\lambda(X)$ count positive primitive
$a+b=c\le X$ with $R<c^\lambda$.
[Bernert, Browning, Lichtman and Teräväinen, Theorem 1.2](https://arxiv.org/abs/2410.12234)
give the exponent $(23\lambda+3)/40+\epsilon$ for $0<\lambda\le2$.
The [results here](Results.lean) include

* `power_count` proves $N_\lambda(X)=X^{\min(\lambda,3)-1+o(1)}$
  for every fixed $\lambda>1$.
* `abc_hits` proves for every $\epsilon>0$ and all sufficiently large $X$
  $$
  \exp\left(6.78078\frac{\sqrt{\log X}}{\log\log X}\right)
    <N_1(X)<X^\epsilon .
  $$
  The lower bound comes from the [simultaneous construction](../AbcSpectrum/README.md).

These are exponent estimates. They give neither a leading asymptotic
constant nor an effective value for the implied constant in the upper bound.

## How concentration forces a contradiction

The principal arithmetic input is the [uniform linear forms theorem](../../Core/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean)
from [OpenAI, *Math*, commit 0a7d702b](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms).
We use it over $\mathbb Q$. Its exceptional equation need not be known explicitly.

1. In a short interval take a centre $x_0$ and $n$ satellites
   $x_i=a_i/c_i\le1/2$. Add to $1,x_i,1-x_i$ the differences $x_0-x_i$
   for $i>0$. At each place the [frames](../../Core/NumberTheory/AbcCounting/PlaceFrames.lean) allow either an
   independent choice of endpoints or the single basis
   $1,x_0,x_0-x_1,\ldots,x_0-x_n$. All changes of basis are unimodular.
2. At infinity, if all log coordinates are within $e^{-L}/2$ of the
   centre, the differences improve the sum of local losses by at least
   $nL$ over the better endpoint for each coordinate. A new prime in
   a difference might increase the radical term in the linear forms
   theorem. At a prime not dividing any $R_i$, all endpoints are units.
   If a difference is small, selecting the difference basis pays for
   this prime in full. At primes dividing some $R_i$ we can pay from
   the individual radicals and choose endpoints. See [PlaceFrames](../../Core/NumberTheory/AbcCounting/PlaceFrames.lean).
3. Averaging the endpoint scores recovers at least
   $\sum_i(\log c_i-\log 2)$. The projective height term cancels up
   to an arbitrarily small coefficient. Thus [`cluster_loss`](../../Core/NumberTheory/AbcCounting/RatioCount.lean)
   and the linear forms theorem give, away from one equation,
   $$
   nL\le\sum_{i=0}^n\log(R_i/c_i)+(n+1)\log 2+2\log X+O_n(1).
   $$
   The extra centre costs at most $2\log X$. First take $n\epsilon\ge4$,
   then $L=\log T+\epsilon\log X+O_n(1)$ with a sufficiently large
   constant. This is impossible.
4. A sufficiently large cluster permits a [sample](../../Core/NumberTheory/AbcCounting/LinearFormsCluster.lean)
   outside the exceptional equation. Dehomogenization preserves
   nonvanishing, and grid interpolation gives a sample while keeping
   the centre distinct from each satellite. Consequently the number
   of triples in each short interval is bounded. [Triples](../../Core/NumberTheory/AbcCounting/Triples.lean)
   and [RatioCount](../../Core/NumberTheory/AbcCounting/RatioCount.lean) sum over intervals, and for $T<1$ use the [qualitative abc bound](../../Core/NumberTheory/ABC/Main.lean)
   (adapted from [OpenAI, *Math*, commit 0a7d702b](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC))
   to absorb the remaining power of $X$.

For the lower bound in `mazur_count`, prescribe divisibilities by
powers of $2,3,5$ in the three coordinates. A [lattice count](Lattice.lean)
supplies enough points before division by the gcd. For fixed gcd $g$
and product $V$ of the moduli, [DivisorSum](DivisorSum.lean) and [SignedTriples](../../Core/NumberTheory/AbcCounting/SignedTriples.lean) show that the
reduced radical divided by the reduced height is at most
$30X^2\gcd(g,V)/(g^2 V)$. Apply the **new upper bound** to the reduced
triples, then [sum over large gcds](LargeDivisors.lean).
Small gcds cost a controlled multiplicity, paid for in the initial
choice of [parameters](Parameters.lean).
