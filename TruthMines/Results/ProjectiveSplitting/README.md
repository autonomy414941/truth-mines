# Small totally p-adic numbers at every prime

For a prime $p$, let $n_p$ denote the infimum of the absolute logarithmic
Weil height $h(x)$ over nonzero, nontorsion algebraic numbers all of
whose conjugates lie in $\mathbb Q_p$.

[**projective_height_bound**](Bound.lean) proves

$$
n_p<\frac{\log p}{p}\quad\text{for every prime }p,
\qquad n_p\le\frac{\log p}{p+1}\quad\text{for every odd prime }p.
$$

For every $p\ge5$ there are **infinitely many distinct points** meeting
the stronger bound. In particular it holds for the liminf as well.
The [Lean statement](Bound.lean) gives actual witnesses in the
[full totally p-adic field](../../Core/NumberTheory/TotallyPadic/Orbit.lean) with the
[normalized Mathlib height](../../Core/NumberTheory/Arith/AlgHeight/Defs.lean).

[Pottmeyer, §5, Corollary 5.4](https://arxiv.org/abs/1802.05923)
obtained the strict inequality for eleven primes and the stronger
bound for $3,5,7$. His polynomial over $\mathbb Z$ has a double
residue at $-1$, a cyclotomic factor for $p\equiv1\bmod 12$ and a
Mahler measure requiring separate control. We allow the coefficients
to vary in the totally p-adic field. The construction below meets all
three constraints uniformly and also yields disjoint fibers.

For $p=2$, [Pottmeyer, Theorem 1.5 and the following paragraph](https://arxiv.org/abs/2611.40795)
gives $i_2=(\log 2)/2$ for the corresponding infimum on algebraic
integers and asks whether $n_2=i_2$. Our strict inequality answers
this in the negative. The comparison uses his theorem. The Lean proof
of the upper bound is independent of it. The exact $n_p$ remain open.

## A twisted equation

Suppose $p\ge5$. Take a primitive $(p-1)$st root of unity $e$ and a
totally positive algebraic integer $b$ with all conjugates in $(0,p^2)$
and all p-adic conjugates in $\mathbb Z_p$ reducing to nonsquares.
Choose either solution of $c^2=e b$. Consider

$$
p(X^{p+1}-e)+c(X^p-X)=0.
$$

* At $p$, $e$ splits and satisfies $e^{(p-1)/2}=-1$.
  Thus $e b$ has nonzero square reduction and
  [both square roots lift](Quadratic.lean). The reduced projective
  equation has all $p+1$ residue classes as simple roots. Lift the
  $p$ finite roots and lift zero in the [reciprocal chart](Polynomial.lean)
  for the remaining one. [Counting](Split.lean) gives every root in
  $\mathbb Q_p$ and exactly one outside the unit disk.
* At infinity, $|c|^2=b<p^2$ and $\overline c=c\overline e$.
  The equation is $(p x+c)x^p=c x+p e$. The [identity](Circle.lean)

  $$
  |p x+c|^2-|c x+p e|^2=(p^2-|c|^2)(|x|^2-1)
  $$

  forces $|x|=1$.
* A Frobenius fixed point $x^p=x$ in the fiber would satisfy
  $x^2=e$ and then $e^{(p-1)/2}=1$. This excludes [fixed points](Fiber.lean).
  The [relative Frobenius estimate](../../Core/NumberTheory/TotallyPadic/Local.lean) gives
  positive height for each root, excluding torsion.

At every finite place where $|x|>1$, the equation implies $|p||x|\le1$.
The product formula therefore bounds the [sum of heights](Height.lean)
of the $p+1$ distinct roots by $\log p$. One root meets the desired
upper bound, without any irreducibility condition. It
[determines](Small.lean) $c$ and hence $b$.

## Infinitely many parameters

Take a nonsquare residue $r$ and use the distinct nonsquares $r,4r$.
Represent each by $p\lfloor p/2\rfloor$ plus its least nonnegative
representative, giving integers $m,n$. These [centers](Centers.lean)
have squared distance at least $p^3$ from each endpoint of $(0,p^2)$.
For $p=5$ they are $12,13$ in some order.

Start at $b=m$ and repeatedly take preimages $z$ under

$$
(z-m)(z-n)=p b.
$$

Both roots are real and in $(0,p^2)$ since $0<p b<p^3$ at every
complex embedding. At $p$ they lift the original two classes. They are
[again valid parameters](Inverse.lean). Selecting one preimage per input
gives an injection missing $m$, since $m$ maps to zero. This proves
[infinitude](Tree.lean). Recovering $b$ from the final point transfers
infinitude to the height bound.

## Small primes and comparison

At $2$ the same projective equation with $e=-1$, $c=1$ gives
$2X^3+X^2-X+2$. [Direct computation](BinaryCircle.lean) shows that
there is no root on the unit circle and at most one outside it, of
modulus less than $7/5$. Hence [some root](Binary.lean) has height
at most $\log(14/5)/3<(\log 2)/2$. At $3$ the
[quartic argument](../ThreeAdic/Quartic.lean) gives $(\log 3)/4$.

* Compare [Petsche and Stacy](https://arxiv.org/abs/1901.07661)
  on the backward orbit of $(X^p-X)/p$, and the
  [integral construction](../Fili/README.md) giving the upper bound
  $(\log p)/p$ for the liminf at $p\ge7$. Here the extra projective
  residue and the cyclotomic twist permit a full fiber on the complex
  unit circle.
* The proof uses the [characteristic-p argument](../../Core/NumberTheory/TotallyPadic/Frobenius.lean)
  adapted from [Alpöge–Anonymous–Claude, project 11, M41683](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M41683.lean#L12-L26)
  and the repository's [adelic estimates](../../Core/NumberTheory/Arith/AlgHeight/Budget.lean).
  All steps are proved with existing dependencies.
