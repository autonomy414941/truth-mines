# Rational points off the lines on smooth cubic surfaces

For a fixed smooth cubic surface $F=0$ in projective three-space over
$\mathbb Q$, let $N_F(B)$ count rational points of height at most $B$
lying on no rational line contained in the surface. Then for every
$\varepsilon>0$,

$$
N_F(B) \ll_{F,\varepsilon} B^{1+\varepsilon}.
$$

[`manin_upper`](Solution.lean) (claims in [Statement.lean](Statement.lean)) gives this bound for **every** finite set
of nonzero integral representatives of sup norm at most $B$, subject only
to the surface and line conditions and no two distinct representatives
being proportional over $\mathbb Q$. In particular one may take primitive
representatives, one per projective point. Clear the coefficients of $F$
to integers. [`Smooth`](Statement.lean) tests the four partial derivatives
over an algebraic closure. Euler's identity gives the usual projective
criterion for a homogeneous cubic in characteristic zero.
[`OffLines`](OffLines.lean) says that any rational vector $v$ for which
$F(x+t v)=0$ for every rational $t$ is a multiple of $x$.

For the Fermat cubic, [`equal_sums_of_cubes`](Solution.lean) gives

$$
\#\{1\le a,b,c,d\le B : a^3+b^3=c^3+d^3,\ a\ne c,\ a\ne d\}
\ll_\varepsilon B^{1+\varepsilon}.
$$

This counts ordered positive integer quadruples including all common
factors. [`Taxicab.off`](TaxicabLines.lean) rules out line directions by
comparing moments through degree three on the two sides. After grouping
by the common divisor $g$, the projective estimate costs a convergent
sum of $g^{-1-\varepsilon}$.

## Comparison

The power of $B$ is the one in Manin's prediction, up to $B^\varepsilon$.
See [Frei and Sofos, (1.1) and the discussion on p. 1](https://arxiv.org/pdf/1409.6224#page=1).
The theorem leaves the logarithmic order and asymptotic constant open.
The bound is ineffective and the implied constant may depend on the surface.

* [Heath-Brown, Theorem 1 and corollary](https://ora.ox.ac.uk/objects/uuid%3A04b73804-727f-43e4-bb2d-b99e175903e6/files/m9ec4d87761c586cdadad7b977f9b3bb8#page=2)
  gives $4/3+\varepsilon$ when there are three coplanar rational lines,
  including the sum-of-cubes case. His corollary counts *integers* up to
  a bound on the sum. Our second statement bounds the ordered solutions
  with a bound on the entries.
* [Glas and Hochfilzer, Theorem 1.2](https://arxiv.org/pdf/2401.04759#page=2)
  gives $1+1/d+\varepsilon$ for del Pezzo surfaces of degree $d\le 5$
  under a rank hypothesis in characteristic zero. Here $d=3$. The
  present argument requires neither a rational line nor a rank bound.

## How the proof gets down to exponent one

Write $B=X^K$. Permute coordinates so that $w\ne0$ and $F_z\ne0$.
Put $(a,b,c)=(x/w,y/w,z/w)$. At most three points can have a given
$(a,b)$, since the vertical line would otherwise lie in the surface.
Keep one lift per pair. The goal is to force many independent pairs
into a common congruence class for **one** coordinate $a+Tb$ modulo
an integer larger than $B$. Here $T=X^{2K+1}$ separates the pairs
over $\mathbb Q$. The main difficulty is that repeated restrictions
could put all remaining points on a curve.

1. [`curve_bound`](CurveBound.lean) bounds the number on any irreducible
   plane curve of bounded degree by $X^{K+3}$ for large $X$, uniformly
   in its coefficients. Linear elimination
   ([`ProjectiveTangent.lean`](../../Core/NumberTheory/SurfaceSieve/ProjectiveTangent.lean))
   supplies a bounded-height auxiliary equation and
   [plane intersection](../../Core/NumberTheory/SurfaceSieve/PlaneCurveSieve.lean)
   bounds the exceptions. At a good prime $X^{K+1}<q\le X^{K+2}$ there are
   $O_d(q)$ residue classes. In one class the two tangent equations
   force each three-row minor of the integral points to be divisible
   by $q^3$. Its size is at most $6B^3$. Thus the points are collinear
   and there are at most three. A bounded list of primes suffices to
   cover the points since the relevant nonzero integers have size
   $X^{O(1)}$.
2. [`select_class`](../../Core/NumberTheory/SurfaceSieve/PlaneCurveSieve.lean) controls concentration **during**
   the sieve. With $N$ remaining points, suppose no irreducible curve
   of degree at most $d$ contains more than $N/k$. We seek a residue
   class of size at least $N/L$ in which each such curve contains at
   most a fraction $1/A$. A witness to failure must contain at least
   $N/(LA)$ points before restriction. Distinct such traces intersect
   in $O_d(1)$ points, so their total size is at most $2N$ when
   $N\gg_d (LA)^2$ ([`rich_mass`](../../Core/NumberTheory/SurfaceSieve/PlaneCurveSieve.lean)). Their total squared
   size is then at most $2N^2/k$. Each pair of distinct points agrees
   at only boundedly many candidate primes by the height of its
   nonzero difference. This bounds the sum of squared intersection
   sizes across curves and residue classes. On the other hand
   [Cauchy–Schwarz](../../Core/NumberTheory/SurfaceSieve/PlaneCurveSieve.lean) gives a large sum of squared class
   sizes. Comparing them forces a class with no such witness.
3. [`iterate_sieve`](../../Core/NumberTheory/SurfaceSieve/PlaneCurveSieve.lean) uses $n$ distinct primes between
   $X^\ell$ and $X^{\ell+1}$, with $L=X^{\ell+2}$. The allowed
   concentration changes from $k=X^{2u+4}$ to $A=X^u$ in a round.
   Take $b_0=1$, $b_{i+1}=2b_i+4$. Starting with
   $X^{(n+4)(\ell+2)}$ pairs allows all rounds and leaves a set
   avoiding any fixed finite list of proper algebraic conditions as
   $X$ grows. [`few_of_batch_limits`](../../Core/NumberTheory/SurfaceSieve/ShearedJacobian.lean) turns failure of the
   bound into a sequence indexed by height and finite polynomial tests.
   At its ultrafilter limit, $T$ and the $m$ pairs $(a_i,b_i)$ are
   algebraically independent. The $c_i$ are algebraic over them.
4. [`supply_batch`](../../Core/NumberTheory/SurfaceSieve/ShearedJacobian.lean) applies the
   [relative Jacobian theorem](../../Core/NumberTheory/Vojta/Unbounded/RelativeJacobian.lean)
   from [OpenAI's formalization](../../Core/NOTICE) to this field.
   The [differential calculation](../../Core/NumberTheory/SurfaceSieve/ShearedJacobian.lean) and transfer give
   an upper bound $\log X$ for the sum of local logarithmic Jacobians
   after the local penalties, with a choice of coordinates at each place.
   At ordinary places we can omit a coordinate with large partial
   derivative. Smoothness and the Nullstellensatz
   ([`AdelicPlaceCharges.lean`](../../Core/NumberTheory/AdelicPlaceCharges.lean)) bound the resulting
   losses by a summable function of the place. At each selected prime,
   keep $a_0$ and all $b_i$ and replace $a_i$ for $i>0$ by
   $(a_i+Tb_i)-(a_0+Tb_0)$. Each difference earns at least $\log p$,
   and the prime penalty costs at most $\log p$ **once**.
5. For $M$ the product of the selected primes, the product formula
   in [`balance_bound_batch`](../../Core/NumberTheory/SurfaceSieve/ShearedJacobian.lean) now forces

   $$
   (m-2)\log M - \log T - m(K\log X+C_F)\le\log X.
   $$

   [`scales`](ChartBound.lean) takes $n=r+1$, $\ell=b_n+r+8$, $K=r\ell$
   and $m=6(r+1)$. Since $\log M\ge n\ell\log X$, this is impossible
   for large $X$. Finally $(n+4)(\ell+2)/K$ tends to one.
   [`chart_bound`](ChartBound.lean) passes to general heights, and
   [`manin_upper`](Solution.lean) (claims in [Statement.lean](Statement.lean)) sums over the coordinate charts.

The target `lake build TruthMines.Results.CubicSurfaces.Solution` includes
both statements and their proofs.
