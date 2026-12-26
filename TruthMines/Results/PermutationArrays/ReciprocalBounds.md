# Superquadratic permutation arrays with at most two agreements

Let $M(n,d)$ be the largest size of a permutation array of length $n$ and
minimum Hamming distance at least $d$. For every prime power
$q\equiv 5\pmod 6$ and integer $k\ge 0$,
[`reciprocal_logarithmic_bound`](Solution.lean) (proved in [ReciprocalBounds.lean](ReciprocalBounds.lean)) gives

$$
q\ge 2^{6k+15}\quad\Longrightarrow\quad M(q,q-2)\ge (k+2)q^2.
$$

In this congruence class, for $q\ge 2^{15}$, [`reciprocal_floor_bound`](Solution.lean) (proved in [ReciprocalBounds.lean](ReciprocalBounds.lean))
gives $2+\lfloor(\lfloor\log_2 q\rfloor-15)/6\rfloor$ blocks of $q^2$
rows each. This gives an $\Omega(q^2\log q)$ lower bound throughout the
congruence class of prime powers, including primes.

For $q=5^{2n+1}$ with $n\ge 0$, [`reciprocal_power_of_5_bound`](Solution.lean) (proved in [ReciprocalBounds.lean](ReciprocalBounds.lean))
improves the threshold to

$$
q\ge (4\cdot 2^k+2)^2\quad\Longrightarrow\quad M(q,q-2)\ge (k+2)q^2.
$$

Each conclusion uses [`HasTwoAgreementArray`](Statement.lean), which
asserts the existence of a finite set of the stated size of permutations
of `Fin q`. Distance counts the positions of disagreement.

## Comparison with previous bounds

The classical sharply transitive groups give $q(q-1)$ affine rows at
distance $q-1$ and $(q+1)q(q-1)$ projective rows at length $q+1$ and
distance $q-1$. See [Bereg, Miller, Mojica, Morales and Sudborough,
Theorem 1 and the examples following it](https://arxiv.org/pdf/1804.03768#page=3).
In particular, when $q-1$ is itself a prime power, the projective construction
at that order already attains $q(q-1)(q-2)$ at length $q$. The advance here
is the uniform logarithmic factor over the quadratic bound without a
prime-power condition on $q-1$.

At length $q$, [Bereg, Levy and Sudborough, Theorem 4](https://arxiv.org/pdf/1511.04494#page=9)
contract the full projective group and obtain $q^3-q$ rows at distance
$q-3$ for $q\equiv 2\pmod 3$. For odd $q\equiv 1\pmod 3$, $q\ge13$,
[Bereg et al., Corollary 16](https://arxiv.org/pdf/1804.03768#page=16)
obtain $Kq^2\log q$ rows, also at distance $q-3$. Both distance guarantees
allow three agreements. Here the selection of multipliers excludes a third
agreement while keeping all input and output translates for each multiplier.

## The discriminant test

Work over $F=\mathbb F_q$ with $0^{-1}=0$. A block consists of the rows

$$
f_{a,u,c}(x)=a/(x-u)+c,\qquad (u,c)\in F^2,
$$

for a fixed nonzero $a$. These are the non-affine projective maps with the
pole filled by the value at infinity. For a set $T$ of multipliers impose

$$
a(a-4b)\text{ is a nonsquare for every ordered pair }(a,b)\in T^2.
$$

[Reciprocal.lean](Reciprocal.lean) proves that three agreements force
equality of all three parameters. Away from the poles, subtracting two
agreement equations eliminates the translations. Given three such
agreements, the resulting two identities force the poles to coincide.
For distinct poles $u,v$, agreement at $u$ and at any $x$ off both poles
would imply

$$
\left(2b\frac{x-u}{u-v}+a\right)^2=a(a-4b).
$$

The reversed test handles $v$. This accounts for the values at the poles,
which require care in a degree argument. For comparison, the general
fractional polynomial construction of [Yang, Chen and Yuan, Definition 3
and Theorem 3](https://arxiv.org/pdf/0801.3987#page=4) charges missing
values against degree slack. A linear denominator with one missing value
has no such slack at denominator budget one.

## Finding a logarithmic number of blocks

Write $\chi$ for the quadratic character, extended by zero. Start with the
$(q-1)/2$ nonzero squares. The diagonal passes because $-3$ is a nonsquare
when $q\equiv 5\pmod 6$. A square root would give a nontrivial cube root
of unity. Thus a single multiplier already gives $q^2$ rows. The aim
is to select a growing set of compatible multipliers. For distinct candidates $a,x$, the two conditions reduce to
$\chi(x-4a)=\chi(a-4x)=-1$. Call such candidates neighbours.

The difficulty is to find neighbours inside the remaining set after
successive restrictions. [CharacterMoments.lean](CharacterMoments.lean)
uses the symmetric matrix $K(a,x)=\chi((x-4a)(4x-a))$ and proves that
for $15a\ne0$,

$$
\sum_{b\in F}\left(\sum_{x\in F}K(a,x)K(b,x)\right)^2\le 8q^2.
$$

For $b\ne a$ and $16b\ne a$, change coordinates to

$$
z=\frac{(a-16b)(x-4a)}{4(a-b)(4x-a)},\qquad
t=\frac{(16a-b)(a-16b)}{16(a-b)^2}.
$$

The summand becomes $\chi(-1)\chi(z(z-1)(t-z))$. The excluded $x=a/4$
contributes zero and the substitution misses one $z$. Each $t$ occurs at
most twice, since distinct parameters $b,c$ producing the same $t$ satisfy
$bc=a^2$. Expanding the second moment in $t$ now only needs the inner
product $-1$ of two distinct translates of $\chi$.

For a set $S$ of $s$ nonzero candidates in characteristic other than
$2,3,5$, [MultiplierDensity.lean](MultiplierDensity.lean) applies
Cauchy–Schwarz to deduce

$$
\left(\sum_{a,x\in S} K(a,x)\right)^4\le 8s^5q^2,\qquad
\left(\sum_{a,x\in S}\chi(x-4a)\right)^2\le qs^2.
$$

Sum $(1-\chi(x-4a))(1-\chi(a-4x))$ over $S^2$, allowing for the
exceptions $x=a,4a,a/4$. For an integer $m\ge1$, if $s^3\ge512m^4q^2$,
some $a$ has at least $(2m-1)s/(8m)$ neighbours in $S$. In characteristic
five the product of the two characters is nonnegative, so the same lower
bound holds.

[MultiplierSelection.lean](MultiplierSelection.lean) takes $m=2^k$ and
$A(m)=2m^2-m$. The sufficient condition for $k+2$ multipliers is
$s^3\ge512q^2 A(m)^3$. At $m=1$ the density bound gives a pair. To pass
from $2m$ to $m$, choose one multiplier and restrict to its neighbours.
The inequality $16m A(m)\le(4m-1)A(2m)$ preserves the sufficient condition.

In characteristic five the two tests both read $\chi(x+a)=-1$. For any
positive integer $u$ with $u^2\le q$, the single character estimate gives
a candidate with at least $(s-q/u-3)/2$ neighbours in any nonempty $S$.
Iterating with $u=4\cdot 2^k+2$ yields the stronger threshold above.

## Explicit examples below the uniform threshold

[`reciprocal_prime_examples`](Solution.lean) (proved in [ReciprocalBounds.lean](ReciprocalBounds.lean)) checks the ordered pairs in each
set by Euler's criterion in the Lean kernel. Here the multipliers can have
either square class. These are lower bounds with no claim of optimality.

| Length | Distance | Rows | Multipliers |
| ---: | ---: | ---: | --- |
| 53 | 51 | 11,236 | 1, 21, 32, 52 |
| 89 | 87 | 39,605 | 1, 11, 48, 54, 79 |
| 167 | 165 | 167,334 | 1, 49, 63, 104, 118, 166 |
| 491 | 489 | 1,687,567 | 1, 89, 204, 257, 331, 367, 444 |
