# An inverse-cubic Mahler gap for sparse irreducible polynomials

For every monic irreducible $P\in\mathbb Z[X]$ with $k$ nonzero coefficients and $M(P)>1$,
[**sparse_mahler_gap**](Solution.lean) proves

$$
M(P)\ \ge\ 1+\frac{1}{10^{17} k^3}.
$$

Here $M$ is Mathlib's Mahler measure of the complex polynomial obtained by mapping
the coefficients of $P$. The bound is uniform in the degree and coefficient heights.
The condition $M(P)>1$ excludes the cyclotomic polynomials and $X$.

[Dobrowolski, Acta Arithmetica 123 (2006), Proposition 1, p. 203](https://www.impan.pl/shop/publication/transaction/download/product/83526)
gives the gap $0.17/(2^r r!)$ on this class, with $r=\lceil k/2\rceil$.
The new gap exceeds that one for every $k\ge35$. The factorial bound is larger
for smaller $k$. The result concerns the dependence on the number of terms in
Lehmer's problem. The absolute gap and the case of arbitrary reducible sparse
polynomials remain outside the scope of this theorem.

## Proof

Write $d=\deg P$ and $H=\log M(P)$. If the constant coefficient is a nonunit,
irreducibility and $M(P)>1$ force its absolute value to be at least two, giving
$M(P)\ge2$. Otherwise the roots form a transitive [orbit](Orbit.lean) of units.
Set $m=10^5 k$ and retain this parameter throughout the reduction.

### Keeping distinct conjugates distinct

Whenever $P=Q(X^p)$ with $p>k$ prime, pass to $Q$. This preserves irreducibility,
$M$ and the number of terms, and decreases the degree. For the resulting $P$,
[prime_injOn](PrimePowers.lean) shows that **every** prime $p>k$ acts injectively
on the roots by powering.

For each fiber $B$ of the power map label its members by
$z(x)=x^{|B|}/\prod_{y\in B}y$. These labels are Galois-equivariant $p$-th
roots of unity. If all are one, two distinct members of a fiber force $p\mid |B|$.
Such a fiber is a full regular $p$-gon, and by transitivity so is every fiber.
This forces the excluded form $Q(X^p)$.

Otherwise the labels run through the primitive $p$-th roots. The monic factor
for each label has algebraic integer coefficients fixed by its stabilizer.
[Reduction in the cyclotomic field](GaloisReduction.lean) makes these $p-1$
factors identical modulo a prime over $p$. Their common reduction has a
nonzero root since all roots were units. A positive root multiplicity divisible
by $p-1$ at a nonzero point [requires at least $p$ terms](SparseReduction.lean)
in characteristic $p$, which is impossible here.

### Two smoothing scales

For the roots $x_j$ put $\xi_j=x_j/|x_j|$ and $A_n=\sum_j\xi_j^n$.
Except in finitely many directions $\theta$, the sum of principal arguments of
$-x_j e^{i\theta}$ has absolute value at most $(k+1)\pi$.
[Arguments](../../Core/NumberTheory/MahlerMeasure/AngularBessel.lean) follows the factors along the segments from $1$ to
$-x_j e^{i\theta}$. Each crossing of an odd multiple of $\pi/2$ by the sum yields
a positive zero of the real part of a rotated polynomial. Descartes' rule bounds
the number of such zeros. [Fourier coefficients](../../Core/NumberTheory/MahlerMeasure/AngularBessel.lean) and
[Bessel's inequality](../../Core/NumberTheory/MahlerMeasure/AngularBessel.lean) now give $\sum_{n\ge1}|A_n|^2/n^2\le((k+1)\pi)^2$.

Put $\varepsilon=1/(100m^3)$, $t=\varepsilon/d$, $b=k/d$, and

$$
C(u)=\sum_{n\ge1}\frac{e^{-2nu}}n |A_n|^2.
$$

Bessel gives $C(b)\le64kd$. To pass to $t$, use
$|1-e^{-2u}z|^2=e^{-2u}(|1-z|^2+(e^u-e^{-u})^2)$ for $|z|=1$.
[Transfer](Transfer.lean) compares the logarithms at $t,b,2b$ for each pair
$z=\xi_i\overline{\xi_j}$. Summing and using $C(2b)\ge0$ yields

$$
C(t)\le C(b)+32\log m\,(C(b)+d^2 b)\le2200kd\log m.
$$

This [change of scale](Angular.lean) keeps the diagonal estimate uniform in
the degree after division by $d$.

### A positive quadratic form on the prime powers and the original roots

Set $u_j=e^{-t}x_j/\max(1,|x_j|)^2$ and let
$E_{a,c}=-\sum_{i,j}\log |1-u_i^a\overline{u_j^c}|$.
The [logarithm series](Energy.lean) expresses the quadratic form as a sum
of squares. [Chordal comparison](../../Core/NumberTheory/MahlerMeasure/LogarithmicKernel.lean) and [integral products](Products.lean)
give the following [entry estimates](OrbitEnergy.lean).

* For $a\ne c$, the two powered orbits are disjoint by transitivity and $H>0$.
  Hence $E_{a,c}\le d(a+c)(H+dt/2)$. When $a=p$ is prime and $c=1$,
  subtract $d\log p$ from this upper bound, since $p$ divides $P(x_i^p)$ for every $i$.
* For an injective power $a$, we have
  $E_{a,a}\le C(t)+d((2a+2)H+(a-1)dt)$.
  Factor the kernel over the $a$-th roots of unity and retain the trivial
  twist once. [The other twists](Twists.lean) are bounded jointly using the
  nonzero integral product of divided differences of $X^a$, including the
  diagonal values $a x_i^{a-1}$. This avoids paying $a$ times the angular energy.

Take the [primes](Primes.lean) in $(m,m^2\log m]$, numbering $N\ge m^2/16$.
Assume $H\le\varepsilon$. All entries have common upper bound
$U=d\log m/(20m)$, with an additional allowance $D=md\log m/40$ on the
diagonal and a saving $L=d\log m$ between each prime and $1$. Give $1$
weight $w=N/m$ and the primes weight one. [Positivity](PrimeStar.lean) implies

$$
2wNL\le(w+N)^2 U+(w^2+N)D,
$$

which contradicts $N\ge m^2/16$. This proves the [orbit bound](OrbitBound.lean).
Finally $\log M(P)\le M(P)-1$ gives the statement above.

## Sources and adaptations

The multiplicity argument is a special case of
[Mattarei, Theorem 2](https://arxiv.org/abs/math/0512239).
See also [Dimitrov's discussion](https://mathoverflow.net/questions/219517/).
The proof adapts the derivative and exponent contraction in the
[Alpöge–Anonymous–Claude release](https://math.mit.edu/~drew/alpoge-anon-claude/),
specifically [M41683](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M41683.lean#L95-L119)
and [M82888](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M82888.lean#L39-L46).
Compare the reading edition's [Frobenius descent](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/main/RationalAbc/LocalEstimate/FrobeniusDescent.lean)
and [derivative obstruction](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/main/RationalAbc/Elimination/FrobeniusObstruction.lean).
Here one descends the multiplicity at a single root. An Euler operator removes
a term when $p\nmid m'$ for the current multiplicity $m'$. Otherwise one
contracts a suitable residue class of exponents to get multiplicity $m'/p$.

The separation of a Gram calculation from the local estimates was inspired by
[the release's Gram identities](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M43550.lean#L42-L54).
The logarithmic kernel here uses explicit Fourier modes. Related work on the
[discriminant](https://github.com/sashakolpakov/lehmer/blob/main/notes/2026-12-15/a-discriminant-test-at-every-slow-prime-multiplier.md)
and [sliding arc counts](https://github.com/sashakolpakov/lehmer/blob/main/notes/2026-12-15/what-the-variance-of-sliding-arc-counts-forces-in-a-prime-cycle.md)
motivated looking at angular variance. The argument here controls the smoothed
energy directly on the original angles, allowing coincident directions.
All proof ingredients are established in these files or supplied by Mathlib.
