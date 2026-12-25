# Large solution-free sets at every large coefficient sum

Fix a positive integer $S$ and consider all $(S-1)^2$ ordered pairs
$1\le a,c<S$. For each pair let $r_{S,a,c}(N)$ be the largest size of a
subset of $[1,N]$ in which

$$a x+(S-a)y=c z+(S-c)w$$

forces $x=y=z=w$. The theorem
[`typical_beats_two_thirds`](Solution.lean) gives an absolute $\eta>0$ such
that, for every sufficiently large $S$, at most $S^2/(\log S)^\eta$ pairs
fail the following property.

> There exists $\delta>2/3$ such that $r_{S,a,c}(N)\ge N^\delta$ for all
> sufficiently large $N$.

Both the exponent and the threshold for $N$ may depend on the pair and
on $S$. The proof gives no fixed positive lower bound on $\delta-2/3$
as $S$ varies. The exceptional set includes symmetric forms, and there is no
primitivity requirement. The explicit saving $\eta=1/1048576$ is small and
the estimate is asymptotic.

## Context

[Ruzsa, §§7 and 9](https://matwbn.icm.edu.pl/ksiazki/aa/aa65/aa6537.pdf)
studied whether the exponent is the reciprocal of the genus. The asymmetric
forms here have genus one. His Theorem 7.5 uses
$(d+1)x+y=(d-1)u+3v$ for large $d$ to reach exponents arbitrarily close
to one. At fixed $S=d+2$ this construction gives a single choice of the
two coefficient pairs up to reordering. The question for a fixed equation remains difficult,
including the example $3x+y=2z+2w$ in
[Green's Problem 16](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf).

[Hametner and Solymosi, Theorems 1, 2 and 5](https://arxiv.org/abs/2609.13972)
give an exponent exceeding $0.5608687$ for Green's example, break the
square-root barrier for nonsquare coefficient product, and prove a modular
transfer principle. [Cao and Xiao, Theorem 1 and Part VII §1](https://zenodo.org/records/25297877)
report a uniform exponent $1/2+8\cdot10^{-12}$ for all asymmetric forms and
also use convex modular lifts. Here the gain to $2/3$ comes from counting
enough such lifts to sieve the two coefficients at each fixed sum.

## Proof

1. **Count modular witnesses.** For a prime $p\ge32768$ with $p\nmid S$
   set $T=2^{\lfloor\log_8 p\rfloor-4}$ and $D=1280T^2$. Thus
   $4096T^3\le p<32768T^3$, so $3TD<p$ and $D^3>p^2$.
   Use triples $1\le u,v,t\le T$ with $\gcd(u,v)=1$ to prescribe
   $(a,c)\equiv S(u,-t)/(u+v)\pmod p$. Equality of two residues implies
   equality of the fractions $u/v$ since the cross products are smaller
   than $p$. Coprimality then recovers $u,v$, and the second residue recovers
   $t$. A union bound over common divisors leaves at least $T^3/4$ triples.
   The density $\mu_p$ of these residue pairs lies between $1/(131072p)$
   and $1/p$. See [Primitive](Primitive.lean) and [Local](Local.lean).

2. **Transfer a witness to the integers.** On digits in $[0,D)$ the
   congruence implies $u x+v y+t z=(u+v+t)w$ over the integers. A common
   sum-of-squares class of words of length $m$ has size at least
   $D^m/(mD^2)$. The weighted sum of squared distances from $w$ is zero
   for any coordinatewise solution in this class. Hence it is constant.
   Choose $2/3<\delta<\log_p D$, then fix $m$ large enough that the
   class size $B$ exceeds $p^{m\delta}$. Stacking $k$ such words in
   base $p$ gives $B^k$ vectors. In an integer solution their lowest
   layer agrees and cancels, so induction gives equality. Packing the
   coordinates in base $S p^k$ separates them without carries. The strict
   inequality for $B$ absorbs the factor $S^m$ and the gaps between
   consecutive lengths. See [Convex](Convex.lean), [Layers](Layers.lean)
   and [Basic](Basic.lean).

3. **Sieve the pairs.** Write $Y=2^{\lfloor\log_{2^{32}} S\rfloor}$ and
   $Z=Y^8$. For a subset $U$ of the usable primes up to $Y$ with
   $d_U=\prod_{p\in U}p\le Z$, take the product of $\mu_p-1_{G_p}$,
   where $G_p$ is the local class set. Sum these products over $U$.
   On each exceptional pair the sum equals
   $W=\sum_{d_U\le Z}\prod_{p\in U}\mu_p$. By the Chinese remainder
   theorem distinct products are orthogonal on a complete square of
   their joint period. A diagonal term has mean at most
   $\prod_{p\in U}\mu_p$. Each boundary costs at most $2SZ^2$ and there
   are at most $Z^2$ terms, so the second moment is at most
   $S^2 W+2SZ^4\le S^2(W+2)$. The empty support contributes one,
   so $W\ge1$. The lemma [`sifted_bound`](Sieve.lean) gives an exceptional
   set of size at most $3S^2/W$. See [Squares](Squares.lean),
   [Correlations](Correlations.lean) and [Sieve](Sieve.lean).

4. **Lower-bound the mass.** The weighted average of $\log d_U$ over the
   unrestricted expansion is at most $\sum_{p\le Y}(\log p)/p\le2\log Y$,
   by counting multiples of primes. Thus $2W\ge\prod_p(1+\mu_p)$ over
   the usable primes. Bernoulli's inequality gives
   $(1+\mu_p)^{262144}\ge(1-1/p)^{-1}$. The full reciprocal Euler product
   is at least $\log Y$. Deleting $k$ primes costs at most $2\sqrt{2k+1}$
   because the odd primes are at least two apart. This applies even when
   $S$ is divisible by all the smallest primes, since $k=O(\log S)$.
   The proof obtains $\log S\le114688(2W)^{524288}$ and absorbs constants
   by taking $\eta=1/1048576$. See [Truncation](Truncation.lean),
   [Euler](Euler.lean) and [Mass](Mass.lean).
