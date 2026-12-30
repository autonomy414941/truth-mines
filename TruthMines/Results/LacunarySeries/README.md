# Algebraic independence of Hadamard gap series and their derivatives

The Results entry points in `TruthMines.Results.LacunarySeries` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

The proof uses the shared [marked-place height estimates](../../Core/NumberTheory/Transcendence/CurvePeriods/Geometry/MarkedHeights.lean), [single-place linear-form estimates](../../Core/NumberTheory/Transcendence/CurvePeriods/Projective/SinglePlaceForms.lean), and [escaping germ coordinates](../../Core/NumberTheory/Transcendence/CurvePeriods/Geometry/GermCoordinates.lean).

A complementary [relation ideal theorem](RELATIONS.md) treats finite-alphabet
values with arbitrary overlaps and common powers of the points.
A [realization theorem](Realization/README.md) prescribes nonlinear
ideals for the derivatives of zero-one series at one reciprocal integer.
A [spacing theorem](Resonance/README.md) gives a necessary logarithmic
displacement for nonlinear derivative ideals and determines the ideal
in the absence of such displacements.

Let $P$ be the [field of iterated integrals on algebraic curves](../../Core/NumberTheory/Transcendence/Curves/PeriodDefs.lean)
(`CurvePeriods.PeriodComplex`). Fix a number field $K$ with an embedding
$\sigma:K\to\mathbb C$. For each $i$ in an arbitrary index set $I$, let

$$
f_i(z)=\sum_{n\ge 0}\sigma(c_{i,n}) z^{u_{i,n}}.
$$

Assume the following.

* $\alpha_i\in K^\times$ and $|\sigma(\alpha_i)|<1$.
  For $i\ne j$ and **all** positive integers $a,b$,
  $\alpha_i^a\ne\alpha_j^b$ ([`Separate`](Rays.lean)).
* The $u_{i,n}$ are positive integers with $u_{i,n+1}\ge\rho_i u_{i,n}$
  for some real $\rho_i>1$ ([`Hadamard`](Profile.lean)).
* $c_{i,n}\in K^\times$ and $h(c_{i,n})/u_{i,n}\to0$ for the
  absolute logarithmic Weil height ([`Small`](Growth.lean)).

**Theorem.** The entire family

$$
\left(f_i^{(j)}(\sigma(\alpha_i))\right)_{(i,j)\in I\times\mathbb N}
$$

is algebraically independent over $P$. Order zero includes the values.
The statement in Lean is
[`algebraicIndependent_derivatives`](Derivatives.lean) in the namespace
`TruthMines.LacunarySeries`. [`Small.analytic`](Analytic.lean) proves
analyticity on the open unit disk. The proof first establishes
[`algebraicIndependent_moments`](Independence.lean) for the Euler
derivatives $(z\,d/dz)^j f_i$.

For example, index by the primes $p$, take $\alpha_p=1/p$ and use
$u_{p,n}=2^{n+1}+\epsilon_{p,n}$ with independently chosen bits
$\epsilon_{p,n}$ and arbitrary signs $c_{p,n}\in\{-1,1\}$. Unique
factorization separates the points, every exponent ratio is at least
$4/3$, and every coefficient has height zero. No recurrence, shared
support or compatibility between the choices at different primes is needed.
The base hypothesis is only pairwise. It also permits $1/2,1/3,1/6$
together. Dropping it altogether would fail even for
$f(z)=\sum_{n\ge0}z^{2^n}$, since $f(z^2)=f(z)-z$.

## Comparison

* [Corvaja and Zannier, Corollary 5](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2F6BB76838F610EB90B204764335ABCA/S0010437X02000258a.pdf#page=6)
  obtain transcendence of an individual value at an algebraic point under
  Hadamard gaps and a small-height condition. Individual transcendence
  leaves polynomial relations among values and derivatives open.
* [Nishioka, Theorem 1](https://www.numdam.org/item/CM_1987__62_1_53_0.pdf)
  treats joint independence including derivatives for a gap series at
  algebraic points. Condition (1) forces $u_n/u_{n+1}\to0$. The theorem
  here allows bounded successive ratios, unrelated series and coefficients
  in $P$ in the putative relation. The point hypotheses differ. Nishioka
  can, for instance, handle both $\alpha$ and $\alpha^2$ for the factorial
  series, a pair excluded here.
* [Krisman, Theorem 1.1](https://hexagonmath.org/pdf/2612.01588v1)
  gives transcendence over the curve-period field for a single series
  with digits $1,\ldots,b-1$ at $1/b$, conditional on a subspace theorem.
  His paper also treats some gaps with lower ratio limit one. Here we use
  the [formalized projective subspace theorem](../../Core/NumberTheory/Transcendence/CurvePeriods/Projective)
  and require a uniform gap for each series.
* [`MahlerPeriods.Subseries`](../MahlerPeriods/Subseries.lean) treats
  disjoint subsequences of one geometric exponent sequence at a common
  base. Here the supports can overlap arbitrarily across separate points.
  Multiple series at the same point fall outside the statement.

## Proof

1. **Separate logarithmic vectors.** Work with finitely many indices and
   orders. Choose a finite set of places containing all archimedean places
   and supporting all the bases as units. For each base take its vector of
   weighted logarithms of absolute values. All are negative at the chosen
   embedding. Northcott finiteness turns proportionality into equality of
   positive powers. Normalizing at this embedding and exposing a vertex
   gives a linear form vanishing on just one ray and strictly positive on
   the others ([Rays](Rays.lean)). We prove independence for that point
   over the algebra generated by all the other values and then induct.
2. **Control cancellation.** [`separation`](Separation.lean) applies the
   subspace theorem to a sum of period multiples of algebraic terms. Each
   term consists of a unit and a coefficient of height at most $ht$ on
   a growing scale $t$. If the sum is sufficiently small, there is an
   exactly vanishing subsum containing every term at a prescribed limiting
   logarithmic vector and only terms within $O_S((q+1)^3h)$ of it, where
   $q$ bounds the number of terms.
3. **Choose the two scales.** Let $t$ run through the distinguished
   exponents along a nonprincipal ultrafilter. Each support gives a
   [profile](Profile.lean) of positive finite limits of exponents divided
   by $t$. For fixed large $k$, compress the prefix up to scale
   $\asymp e^{-k}t$ into one coefficient. Retain the individual terms
   up to scale $\asymp e^kt$. There are $O(1+k)$ of them by the gaps.
   The prefix costs $O(e^{-k})$ in normalized height and, for this fixed
   $k$, every retained coefficient costs $o(1)$ as $t$ grows.
   The discarded tail can meet any prescribed exponential accuracy by
   choosing $k$ large enough ([Window](Window.lean), [Series](Series.lean)).
   For a fixed polynomial, the term count remains subexponential in $k$,
   so the cubic loss in step 2 times $e^{-k}$ tends to zero
   ([`Mild.shrink`](Expansion.lean)).
4. **Read isolated coefficients.** A sum of at most $d$ distinguished
   profile entries can have collisions, even $r+r=2r$. We use only
   multisets whose sum is isolated from every other such representation.
   Near the corresponding vector on the exposed ray, the linear form
   bounds the total contribution from all other rays. Thus all terms in
   the subsum of step 2 carry exactly the desired multiset. Divide out
   their common nonzero factors, including the original coefficients.
   In a [residue field](Residue.lean) of subexponential sequences killing
   exponentially small sequences, the remaining off-ray contributions
   vanish. Each distinguished label $r$ contributes a direction
   $(M_r^j)_j$ where $M_r$ is the residue of its moving integer exponent
   ([Piece](Piece.lean), [Directions](Directions.lean)).
5. **Recover the polynomial.** Distinct labels give distinct $M_r$,
   each transcendental over the constants $\mathbb C$. If the profile
   has a least entry, its singleton is isolated in every positive degree.
   Its coefficient forces every partial derivative of a relation to
   vanish at the given values. Otherwise the profile accumulates at zero.
   Each isolated squarefree multiset in degree $d-1$ then admits infinitely
   many one-entry extensions isolated in degree $d$
   ([`Isolated.infinite_extensions`](Isolation.lean)). Interpolation in
   $M_r$ transfers the vanishing to each partial derivative in degree
   $d-1$. Either case contradicts a nonzero relation by induction on
   degree ([Interpolation](Interpolation.lean), [Transfer](Transfer.lean)).
6. **Pass to ordinary derivatives.** Within each finite block up to order
   $N$, the Euler derivatives belong to the field generated by the
   ordinary derivatives over $P$. The known transcendence degree equals
   the number of these generators ([Derivatives](Derivatives.lean)).
