# How many exceptional abc triples are there?

Count ordered triples of positive integers with $a+b=c$ and $(a,b)=1$.
Write $R=\operatorname{rad}(abc)$ and take natural logarithms. Put

$$
C=0.85172\exp(-0.89510),\qquad
K=4/\sqrt C=6.7807864\ldots
$$

## Counts at a prescribed height

[TruthMines.Results.AbcSpectrum.height_count](Height.lean) proves that for each $0<r<K$
and all sufficiently large $Y$, **simultaneously** for every $L,U\ge0$
with $L+U\le r\sqrt{\log Y}/\log\log Y$,

$$
\#\{(a,b,c):\sqrt Y<c\le Y,\ c>e^L R\}>e^U.
$$

The formal parameter is $H=\log Y$. In particular the entire budget can
be spent on the logarithm of the number of abc-hits. One can also require
exponentially large gains and still get exponentially many examples.
The count concerns triples and allows repeated $c$.

[Dahmen, Theorem 3 and final paragraph](https://pub.math.leidenuniv.nl/~smitbde/doc/abchits.pdf#page=8)
proves a lower bound of $\exp((\log Y)^{1/2-\epsilon})$ for each fixed
$\epsilon>0$ and asks about replacing the $(\log Y)^\epsilon$ loss by
a power of $\log\log Y$. Here one power suffices, with a constant,
a lower height restriction and a simultaneous gain parameter.
For the size of the gain alone compare
[Bright, Theorem 3.1](https://arxiv.org/pdf/2301.11056#page=8)
and the [existing packing theorem](../CrossPolytopePacking/README.md).
The latter supplies the same $K$ for infinitely many exceptional heights.
An infinite sequence of hits does not control how many occur in a
specified height range.

## Proof

1. Use the [spherical test](../CrossPolytopePacking/Translate.lean) (`Good.collide`) and
   [prime-word collision reduction](../../Core/NumberTheory/AbcCounting/PrimeWordCollisions.lean) with
   one coordinate for each odd prime up to $X$. Write $n$ for their
   number, $P$ for the sum of their logarithms and
   $s=X\exp(-0.89510)$. Color exponent vectors by their exponent sum
   and their product modulo $2^m$, with $m\log 2$ just above
   $P+L+\log 2$.
2. [Multiplicity](Multiplicity.lean) adds one more color coordinate.
   Given a list of $D$ forbidden triples, color positive integers in
   order, avoiding for each integer $y$ the color of $yb/c$ whenever
   that is an integer and $(a,b,c)$ is forbidden. This costs $D+1$
   colors. A close monochromatic pair therefore gives a new primitive
   triple even if many pairs have the same reduced ratio.
3. [Window](Window.lean) bounds the number of colors using the
   packing test. At log height at most $CXn\log X$ we get more than
   $e^U$ hits whenever $L+U\le n+n\log X-P$, for all large $X$.
   [Core/NumberTheory/AbcCounting/OddPrimeSupply.lean](../../Core/NumberTheory/AbcCounting/OddPrimeSupply.lean) and [Uniform](Uniform.lean) show that
   the height bound is asymptotic to $CX^2$ and both $n$ and
   $n\log X-P$ contribute $(1+o(1))X/\log X$. The latter estimate
   follows by partial summation. The needed prime number theorem is
   proved in [Core/NumberTheory/Arith/Prime/PrimeCounting.lean](../../Core/NumberTheory/Arith/Prime/PrimeCounting.lean)
   using the Fourier-testing Tauberian criterion in
   [Core/NumberTheory/Arith/Prime/Tauberian.lean](../../Core/NumberTheory/Arith/Prime/Tauberian.lean)
   and Mathlib's zeta function on the line of real part one.
4. [Lift](Lift.lean) sends a triple to $(c^k-b^k,b^k,c^k)$ with
   $k=\lfloor H/\log c\rfloor$. This puts the new log height in
   $(H/2,H]$. Since $(c^k-b^k)/(c-b)\le k c^{k-1}$, the lost log gain
   is at most $\log k$. For fixed $k$ the map is injective, so another
   $\log H$ covers all possible collisions. These losses are negligible
   compared to $\sqrt H/\log H$.
