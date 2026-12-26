# Packing cross-polytopes by translation

[TruthMines.Results.CrossPolytopePacking.cross_polytope_density](Density.lean) gives a dimension
threshold $N$ such that for every $n\ge N$, every set $C\subset\mathbb R^n$
with $\|p-q\|_1\ge2$ for all distinct $p,q\in C$, and every translated
axis-parallel cube $Q$ of side $L\ge70000$,

$$
\operatorname{vol}\left(Q\cap\bigcup_{p\in C}(p+B_1)\right)
\le 0.696^n\operatorname{vol}(Q),
\qquad B_1=\{x:\|x\|_1\le1\}.
$$

This bounds the translative packing density of the cross-polytope.
Centers are arbitrary and the orientation is common to all copies.
The inequality holds for all large cubes at once, so it also bounds
the upper limit of the covered fraction as $L\to\infty$ at fixed $n$.

[TruthMines.Results.CrossPolytopePacking.cross_polytope_packing](Packing.lean) gives the finite
estimate for a constant $D>0$, all sufficiently large $n$, $nL\ge D$
and every finite family of such centers in $[0,L]^n$,

$$
|C|\,\frac{2^n}{n!} \le (0.69598 L)^n.
$$

## Comparison

[Sah, Sawhney, Stoner and Zhao, §3.2, equation (3.1)](https://arxiv.org/pdf/1904.11462#page=5)
give Rankin's upper bound for $p=1$. Its exponential base is approximately
$0.74284$, equivalently the base-two exponent is about $-0.42888$.
See also [Bright, Lemma 2.3 and Corollary 2.4](https://arxiv.org/pdf/2301.11056#page=4)
for the corresponding lattice calculation with $\delta\approx 3.65931$
and $e/\delta\approx0.74284$. The new exponent is at most
$\log_2(0.696)=-0.52284\ldots$.

The proof uses the classical spherical-code bound of Kabatiansky and
Levenshtein in a form that controls a positive semidefinite remainder.
The improvement here concerns the $\ell_1$ metric. A projection of a
separated family need not be separated, so a spherical cardinality
bound applied to the projected points alone would not justify the argument.

## The projection tests

For a symmetric kernel $K$, write $G\succeq0$ for a positive semidefinite
matrix and $\circ$ for entrywise product. A [test](Test.lean) at level $a$
of cost $D$ is a matrix $G\succeq0$ of rank at most $D$, with constant
positive diagonal, such that $(K-a)\circ G\succeq0$. The scalar $a$ is
subtracted from every entry. The formalization uses a factorization
through $D$ coordinates for the rank bound.

* Tests for two kernels combine into a test for their sum, with levels
  added and costs multiplied. Take the Schur product of their matrices.
* A positive semidefinite kernel may be added at no cost.
* If $K_{xy}\le a-\delta$ off the diagonal and $K_{xx}\le B+a-\delta$,
  then the family size is at most $BD/\delta$. Indeed the sum of all
  entries of $(K-a)\circ G\circ G$ is nonnegative. Now use
  $(\mathrm{tr}\,G)^2\le D\sum_{x,y}G_{xy}^2$.

[Features](Features.lean), [Recursion](Recursion.lean) and
[Gegenbauer](Gegenbauer.lean) construct Gram representations of
monic Gegenbauer kernels in every degree using coordinate derivatives.
On the unit sphere the recurrence is

$$
uP_k=P_{k+1}+\beta_kP_{k-1},\qquad
\beta_k=\frac{k(n+k-3)}{(n+2k-4)(n+2k-2)}.
$$

[Polynomial](Polynomial.lean) and [Spherical](Spherical.lean) take consecutive
degrees $m+1,\ldots,m+L+1$ with coefficients
$r^{-i}i(L+2-i)$ in degree $m+i$. When the relevant $\beta_k$ are at
least $r^2$, multiplication by $u-2rL/(L+1)$ leaves nonnegative
Gegenbauer coefficients. [Rank](Rank.lean) counts ordinary monomials,
and [Rate](Rate.lean) proves the following choices for all large $n$
using $L=20000$ and the binomial theorem.

| Test level | Lower degree parameter $m$ | Cost at most |
| --- | --- | --- |
| $0.272$ | $\lceil0.019594n\rceil+3$ | $\exp(0.096852 n)$ |
| $0.052$ | $\lceil0.000678n\rceil+3$ | $\exp(0.005634 n)$ |

## A finite alphabet

Take a large fixed number $d$ of blocks. Write $A_l=l(d-l)$,
$u_l=0.86+0.84A_l/d^2$ and $b_j=du_j/((j+1)(d-j))$.
Block $j$ has $\lfloor s b_j\rfloor$ consecutive integer letters.
For $0\le j,l<d$, use the [cut embedding](Cuts.lean)

$$
V(j)_l=\sqrt{W_l}\,(\mathbf1_{j<l}-l/d),\qquad
W_l=du_l/A_l\ (l>0),\quad W_0=0.
$$

For two letters from blocks $j,k$, the absolute difference is at most
$s(\|V(j)-V(k)\|^2+b_j+b_k)$. In the uniform distribution on blocks,
the mean squared norm is at most one. The mean of $b_j$ tends to zero.
[Widths](Widths.lean) controls the entropy using
$\log(1+z)\ge z-0.6z^2$ for $z\ge-0.14$ and a factorial bound.

Put $h_1(j)=d-1-2j$, $h_2(j)=h_1(j)^2-(d^2-1)/3$.
[Moments](Moments.lean) and [Projections](Projections.lean) show that
$e_i=\sum_j h_i(j)V(j)$ are orthogonal. Cauchy–Schwarz bounds the
mean squared length of the projection onto $e_i$ from below by
$\|e_i\|^2/(d\sum_j h_i(j)^2)$. The two ratios are exactly
$0.514+21/(250d^2)$ and $49/300+1/(10d^2)$.

[Balanced](Balanced.lean) divides the positions into $d$ blocks of
length $\lfloor n/d\rfloor$ with a bounded remainder. Fill each from
a most numerous histogram class, shifting the alphabet cyclically by
the block index. Every symbol then occurs equally often outside the
remainder. The loss is only polynomial in $n$ at fixed $d$.

## From integer words to arbitrary centers

[Joint](Joint.lean) applies the two tests to the vectors of projected
coordinates of these words, normalized to length one. Their squared
lengths before normalization are at least $0.51399n$ and $0.16332n$.
The unused directions have a positive semidefinite Gram matrix.
The combined level exceeds $0.148291n$, so a family larger than
$\exp(0.10250n)$ has two distinct entries with total inner product
above $0.14829n$. This leaves room for the end blocks and the remainder.

[Codes](Codes.lean) obtains, independently for all large $s,n$, a set
of at least $\exp(n(\log s+1.99762))$ distinct words in $[0,s^2]^n$
with integer coordinates. Every subfamily larger than $\exp(0.10250n)$
has a pair at $\ell_1$ distance at most $2\cdot0.85172sn$.

[Translate](Translate.lean) counts the images of pairs consisting of a
center $p$ and a word $x$ under $(p,x)\mapsto\lfloor ap\rfloor+x$,
where $a=(0.85172s+1)n$. The short-pair result bounds every fiber by
$\exp(0.10250n)$ even after rounding. Taking $s\ge200000$ and $nL\ge s^2+1$,
the number of possible outputs is at most $(0.85173snL)^n$.
Finally $n!\ge(n/e)^n$ and $2\cdot0.85173\exp(1+0.10250-1.99762)<0.69598$.

Only centers in the cube with side increased by two contribute to the
covered volume. Applying the estimate to all finite subsets of these
centers proves finiteness. Mathlib gives the volume $2^n/n!$ of each closed
unit ball. Subadditivity and $0.69598(L+2)\le 0.696L$ for $L\ge70000$
give the stated volume theorem directly.

## Application to exceptional abc triples

[TruthMines.Results.CrossPolytopePacking.infinitely_many_exceptional](Abc.lean) gives infinitely many
distinct positive integers $c$ with coprime positive $a,b$ satisfying

$$
a+b=c,\qquad
c>\operatorname{rad}(abc)\exp\left(\kappa\frac{\sqrt{\log c}}{\log\log c}\right)
$$

for every $0<\kappa<4\sqrt{\exp(0.89510)/0.85172}=6.7807864\ldots$.
The theorem `infinitely_many_exceptional_67807` specializes this to
$6.7807$. Compare [Bright, Theorem 3.1](https://arxiv.org/pdf/2301.11056#page=8)
with $6.56338$ and the [earlier logistic construction](../ExceptionalAbc/README.md)
with $4\sqrt{e}=6.594885\ldots$.

Use the [shared odd-prime supply lemma](../../Core/NumberTheory/AbcCounting/OddPrimeSupply.lean) (`exists_oddPrimes`) at arbitrarily
large $X$, with $n$ odd primes $p\le X$ and
$G=\sum_p\log(X/p)>(1-\epsilon)X/\log X$. Put $s=X\exp(-0.89510)$.
In [PrimeCodes](PrimeCodes.lean) color each word $x$ by its coordinate
sum and $\prod_p p^{x_p}\bmod 2^m$, where
$2\exp(n(\log X+1))\le 2^m\le4\exp(n(\log X+1))$.
The code size divided by $\exp(0.10250 n)$ is at least
$\exp(n(\log X+1.00002))$. The extra $0.00002 n$ covers the polynomial
cost of recording the coordinate sum since $n\ge(1-\epsilon)X/(\log X)^2$.

Thus a close pair has the same color. Its two one-sided distances are equal,
each at most $0.85172sn$. Cancel the common factor of the two products
and subtract the smaller from the larger. The difference is divisible by
$2^m$, and [Core/NumberTheory/AbcCounting/PrimeWordCollisions.lean](../../Core/NumberTheory/AbcCounting/PrimeWordCollisions.lean) (`triple_of_collision`) gives a primitive
triple of logarithmic height $H=\log c$ with

$$
m\log2\le H\le B=0.85172\exp(-0.89510)Xn\log X,\qquad
H-\log\operatorname{rad}(abc)\ge G+n.
$$

Now $\log B\ge (2-\epsilon)\log X$ for large $X$ and
$(G+n)^2\ge4Gn$. Apply the monotonicity of $\sqrt H/\log H$ for
$H\ge\exp 2$ via `compare_saving_with_factor` in [Core/NumberTheory/AbcCounting/PrimeWordCollisions.lean](../../Core/NumberTheory/AbcCounting/PrimeWordCollisions.lean).
The small slack $\epsilon$ can be chosen for each $\kappa$ in the stated range.
