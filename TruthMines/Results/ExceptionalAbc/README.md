# Exceptional abc triples

For every $0<\kappa<4\sqrt e$ there are infinitely many **distinct** positive integers $c$ with a representation $a+b=c$ by coprime positive integers satisfying

$$
c > \operatorname{rad}(abc)\,
  \exp\left(\kappa \frac{\sqrt{\log c}}{\log\log c}\right).
$$

All logarithms are natural. [Statement.lean](Statement.lean) declares `Claim.exceptional_log`, `Claim.infinitely_many_exceptional`, and `Claim.infinitely_many_exceptional_65948`, proved in [Solution.lean](Solution.lean).
The radical is Mathlib's radical in $\mathbb N$, the product of the distinct prime divisors.

The benchmark is Curtis Bright, [*A new lower bound in the abc conjecture*, Theorem 3.1](https://arxiv.org/pdf/2301.11056#page=8)
([journal version](https://doi.org/10.4153/S0008439523000784)).
Bright obtains $4\sqrt{2\delta/e}$ using an upper bound $n/\delta$ for the shortest
nonzero $\ell_1$ vector in a unimodular lattice of sufficiently large dimension.
Rankin's estimate gives approximately $6.56338$ in that theorem.
Here the limiting constant is $4\sqrt e=6.594885\ldots$.
The denominator $\log\log c$ is outside the square root in both results.
This improves the lower bound along exceptional triples. The question of upper bounds
for *all* triples remains separate.

## Proof

**1. A discrete logistic profile.** [Blocks.lean](Blocks.lean) and [Logistic.lean](Logistic.lean)
construct an alphabet of distinct consecutive integer exponents. Each letter $x$ has
a nonnegative cost $A(x)$. For every family of $M$ letters, repetitions allowed,

$$
\sum_{i,j}(x_i-x_j)_+\le M\sum_i A(x_i).
$$

For any $\varepsilon>0$ and all sufficiently large $s$, the alphabet fits in
$[0,s^2]$ and has partition sum $\sum_x \exp(-A(x)/s)\ge s\exp(1-\varepsilon)$.

To see why these two bounds fit together, partition the alphabet into blocks.
Let $u_i$ be the length of the prefix of a block of width $w$ covered up to $x_i$.
Then $w(u_i-u_j)_+\le u_i(w-u_j)$. Writing $S=\sum_i u_i$, the gap in

$$
S(Mw-S)\le Mw\sum_i\big((w-u_i)(1-t)^2+u_i t^2\big)
$$

is exactly $(S-Mw(1-t))^2$. Charge each of the two terms at its maximum whenever
it can be nonzero. Thus on block $j$ the total cost is

$$
A_j=\sum_{k\ge j}w_k(1-t_k)^2+\sum_{k\le j}w_k t_k^2.
$$

For $0\le j<d$ take $D=d+2b+1$, $z_j=b+j+1$, $t_j=z_j/D$, and

$$
w_j=\left\lceil s\left(\frac1{z_j}+\frac1{D-z_j}\right)\right\rceil .
$$

This samples the derivative of the inverse logistic distribution function.
Before rounding, $w_j(1-t_j)^2/s=1/z_j-1/D$, with a reflected formula for
$t_j^2$. Summing the harmonic tails gives
$A_j/s\le\log(d w_j/s)-1+\varepsilon$ by taking $b$, then $d$, then $s$
sufficiently large. Each block therefore contributes at least
$s\exp(1-\varepsilon)/d$ to the partition sum.

**2. A collision of products.** Take a large real $X$, a set of $n$ odd primes
$p\le X$, and $s=X\exp(4\varepsilon-1)$. In [Words.lean](Words.lean) the partition
sum factors over the $n$ coordinates. Sorting words by
$k=\lfloor\sum_i A(x_i)/s\rfloor$ gives a level with more than
$\exp(n\log X+2\varepsilon n+k)$ words once the polynomial number of levels
is absorbed. Put $K=k+\varepsilon n$ and
$m=1+\lceil(n\log X+K)/\log 2\rceil$.

[Collision.lean](Collision.lean) colors this level by the total exponent
and the residue of $\prod p_i^{x_i}$ modulo $2^m$. A fiber has size
$M>1+1/\varepsilon$. The cost inequality, summed by coordinate and restricted
to distinct pairs, gives two different words with
$\sum_i(x_i-y_i)_+\le(1+\varepsilon)sK$. Equal totals give the same estimate
in reverse.

**3. The radical and the height.** [Core/NumberTheory/AbcCounting/PrimeWordCollisions.lean](../../Core/NumberTheory/AbcCounting/PrimeWordCollisions.lean)
cancels the common odd factor. The resulting products $u,v$ are distinct,
coprime and still congruent modulo $2^m$. Set $c=\max(u,v)$, $b=\min(u,v)$,
$a=c-b$, $H=\log c$ and $G=\sum_p\log(X/p)$. Since $2^m$ divides $a$,

$$
2^m\operatorname{rad}(abc)\le 2c\prod p,\qquad
H-\log\operatorname{rad}(abc)\ge G+K,\qquad
H\le B=(1+\varepsilon)sK\log X.
$$

**4. Prime mass and the constant.** [Core/NumberTheory/AbcCounting/OddPrimeSupply.lean](../../Core/NumberTheory/AbcCounting/OddPrimeSupply.lean) supplies
arbitrarily large $X$ for which $G\log X>(1-\varepsilon)X$ (`exists_oddPrimes`),
derived by partial summation (`oddPrime_saving`) from the prime number theorem in
[Core/NumberTheory/Arith/Prime/PrimeCounting.lean](../../Core/NumberTheory/Arith/Prime/PrimeCounting.lean).

[Scale.lean](Scale.lean) and [Comparison.lean](Comparison.lean) absorb the
polynomial factors using $n\ge (1-\varepsilon)X/\log^2 X$.
Also $K\ge\varepsilon n$, so $\log B\ge(2-\varepsilon)\log X$ for large $X$.
Now $G+K\ge2\sqrt{GK}$ beats $\kappa\sqrt B/\log B$ provided

$$
\kappa^2(1+\varepsilon)\exp(4\varepsilon-1)
   <4(2-\varepsilon)^2(1-\varepsilon).
$$

This is possible for every $0<\kappa<4\sqrt e$. Finally $H$ grows without bound
by the congruence, and $\sqrt H/\log H$ is increasing for $H\ge e^2$.

## Reproduction

```sh
lake build TruthMines.Results.ExceptionalAbc.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled --allow-no-theorems TruthMines/Results/ExceptionalAbc/*.lean
python3 -E -B -O tools/check_submission.py TruthMines/Results/ExceptionalAbc --run-verifiers
```
