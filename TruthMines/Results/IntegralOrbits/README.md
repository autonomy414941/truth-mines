# Two integral orbits in every genus at least two

[Granville's Conjecture 2(i)](https://dms.umontreal.ca/~andrew/PDF/hyperelliptics.pdf#page=3)
predicts that, in sufficiently high genus, only finitely many squarefree
twists of a fixed hyperelliptic curve have more than one automorphism
class of nontrivial integral points.

For every $g\ge2$ put

$$
F_g(X)=\prod_{j=0}^{2g}(X-2^j).
$$

The theorem [`integral_orbits`](Results.lean) gives infinitely many
**positive squarefree** $d$ for which $dy^2=F_g(x)$ has at least two such
classes. For all sufficiently large $D$ there are $\gg_g\log D$ distinct
such $d\le D$. Both coordinates of both points are integers.

## The two unmatched factors

[Granville, §7, second example on page 13](https://dms.umontreal.ca/~andrew/PDF/hyperelliptics.pdf#page=13)
already considers roots in geometric progression and the pair $x,2x$.
He gives a rational parametrization and studies rational points when the
degree is divisible by four. In **odd** degree the common scalar $2^{2g}$
is a square. The unmatched factors lead to a Pell equation with infinitely
many integral solutions.

Specifically, set $N=2^{2g}$, $A=2N-1$ and write
$v+u\sqrt2=(3+2\sqrt2)^{k+1}$ for $k\ge0$. Put $x=N+Au^2$.
Then $2x-1=Av^2$. The [product identities](Chain.lean) give

$$
F_g(x)=ABu^2,\qquad F_g(2x)=AB(2^gv)^2,\qquad
B=\prod_{j<2g}(x-2^j).
$$

Write $AB=dr^2$ with $d$ squarefree. The [points](Points.lean) are
$(x,ru)$ and $(2x,r2^gv)$. [Pell.lean](Pell.lean) proves strict
increase of $x$ and $2N\le x\le(36N)^{k+1}$ using Mathlib's
Pell sequence for $3^2-1=8$. In particular $0<d\le x^{2g+1}$.

## Orbit separation

The [substitution test](../ThreeOrbits/Statement.lean) includes all
projective transformations defining automorphisms in Granville's
formulation. It allows arbitrary scalar and exponent in the polynomial
transformation identity, even over $\overline{\mathbb Q}$. Each such map
sends every finite root to a root or a pole. Its action there
[determines it by interpolation](../ThreeOrbits/Symmetry.lean).

A map sending $x$ to $2x$ for infinitely many $x$ would have to be
doubling itself. Doubling takes $N$ to a nonroot. In the reverse direction
halving takes $1$ to a nonroot. [Separation.lean](Separation.lean)
therefore excludes only finitely many $x$ to ensure inequivalence
in both directions.

## Counting distinct twists

A Pell progression by itself counts arguments. To control repeated $d$,
[Multiplicity.lean](Multiplicity.lean) uses the [algebraic dependence
theorem](../RationalTwists/Dependence.lean) for two primitive points of
the same squareclass. Away from a fixed bounded set and the exceptional
fibres of the cover, **every** pair of cover values lies in the zero
locus of a fixed nonzero polynomial. If $S$ is a finite set of such
values on one twist, Schwartz–Zippel on $S\times S$ bounds $|S|$ by
the total degree of that polynomial. Each cover value comes from at
most the degree of the cover many primitive points.

Consequently any one twist accounts for boundedly many of our distinct
arguments, uniformly in $d$. Take the first
$\lfloor\log D/\log((36N)^{2g+1})\rfloor$ arguments and remove the
finite exceptional set. [Results.lean](Results.lean) turns the resulting
bound into the stated logarithmic lower bound.
