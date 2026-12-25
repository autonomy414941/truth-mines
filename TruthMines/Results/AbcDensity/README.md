# Secondary terms in counts of abc triples

Write $U=\sqrt{\log X/\log\log X}$. The results concern fixed exponents as $X$ tends to infinity. All logarithms are natural.

## Results

Let $S_{a,b,c}(X)$ count ordered nonzero signed triples $A+B+C=0$ with $\gcd(A,B)=1$, maximum absolute value at most $X$, and

$$
\operatorname{rad}(|A|)\le |A|^a,\qquad
\operatorname{rad}(|B|)\le |B|^b,\qquad
\operatorname{rad}(|C|)\le |C|^c.
$$

Suppose $0<a,b,c\le1$. Put $D=a+b+c-1$ and

$$
R=2\sqrt{2}\big(\sqrt{1-a}+\sqrt{1-b}+\sqrt{1-c}\big).
$$

For **every $D>0$**, [`mazur_lower`](Solution.lean) (`Claim.mazur_lower` in [Statement.lean](Statement.lean)) gives $S_{a,b,c}(X)>X^D\exp(rU)$ for every $r<R$ and all sufficiently large $X$. For **$D\ge1$**, [`mazur_limit`](Solution.lean) (`Claim.mazur_limit` in [Statement.lean](Statement.lean)) proves

$$
\lim_{X\to\infty}\frac{\log(S_{a,b,c}(X)/X^D)}{U}=R.
$$

Let $N_t(X)$ count ordered positive primitive triples $A+B=C\le X$ with $\operatorname{rad}(ABC)<C^t$. For **$1<t\le3$**, [`product_lower`](Solution.lean) (`Claim.product_lower` in [Statement.lean](Statement.lean)) gives $N_t(X)>X^{t-1}\exp(rU)$ for every $r<2\sqrt{6(3-t)}$ and all sufficiently large $X$. For **$2\le t\le3$**, [`product_limit`](Solution.lean) (`Claim.product_limit` in [Statement.lean](Statement.lean)) gives the matching limit

$$
\lim_{X\to\infty}\frac{\log(N_t(X)/X^{t-1})}{U}
=2\sqrt{6(3-t)}.
$$

In particular $N_t(X)/X^{t-1}$ grows faster than any power of $\log X$ for $1<t<3$. Thus a two-sided estimate up to constant factors by $X^{t-1}$ alone would be false.

## Comparison

[Mazur, pp. 197–198](https://wstein.org/people/mazur/papers/questions_about_numbers.pdf#page=3) uses comparison up to arbitrary small powers, with reciprocal exponents. [Kane, Conjecture 2 and Theorems 1–2](https://cseweb.ucsd.edu/~dakane/ABC2.pdf) gives a lower bound of order $X^D/\log^2 X$ and an upper bound $O_\epsilon(X^{D+\epsilon}+X^{1+\epsilon})$. [Bernert, Browning, Lichtman and Teräväinen](https://arxiv.org/abs/2410.12234) study the strict product count $N_t$. The [primary exponent results](../../AbcCounting/README.md) leave a factor $X^{o(1)}$ undetermined.

The coefficient $2\sqrt2$ occurs in the one-variable radical sum of [Robert, Stewart and Tenenbaum, (2.3)](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/refinement-abc-conjecture.pdf#page=3). Here all three variables must satisfy an additive relation and primitivity. As $t$ decreases to 1, our lower coefficient tends to $4\sqrt3$. The dependence on $t$ is essential. The results give no estimate of this strength at $t=1$ and do not resolve the refined abc conjecture.

## Proof

* **Prescribe repetitions.** Choose an integer $w$ supported on a pool of primes for each coordinate. Use disjoint supports. Require divisibility by $w\operatorname{rad}(w)$ times a power of one fixed auxiliary prime, chosen to make the non-radical part exceed the required threshold. A sieve excludes extra copies of chosen primes and square factors from the rest of the pool. Reading the valuations back recovers $w$, so the contributions are disjoint.
* **Count primitive solutions.** For pairwise coprime moduli of product $M$ the lattice of solutions has determinant $M$. A short basis and the abc bound keep both dimensions of a coefficient rectangle large. In that rectangle we sieve for primitive coefficient pairs and the valuation conditions. This gives a contribution at least a constant times $X^D/\prod_i\operatorname{rad}(w_i)$ for each choice.
* **Sum the weights.** Let $x=\log X$ and use primes from $x^\ell$ to $x^B$, with $\ell>1/2$ and $B$ large. Partial summation gives a supply $\sum_p 1/(p\log p)$ approaching $2/\log x$ in leading coefficient, even after deleting the primes used earlier. For $n$ primes, summing over positive exponents gives a simplex volume with one factorial. Forgetting the ordering of the primes gives the other. Optimizing $n$ yields the three square roots in $R$.
* **Upper bound.** For each integer $m$ set $u=m/\operatorname{rad}(m)$. Then $u\operatorname{rad}(u)$ divides $m$. Holding the three $u$ fixed forces all nonzero determinants of pairs of triples to be multiples of the product of those moduli. Partitioning by the logarithm of the ratio of the two addends gives an area bound and an additive error per possible vector of repetitions. For $D>1$ the uniform radical-to-height bound from [Core/NumberTheory/AbcCounting](../../Core/NumberTheory/AbcCounting/RatioCount.lean) controls vectors with product greater than $X$. The remaining additive errors cost $O(X\log^4 X)$.
* **The linear boundary.** At $D=1$ discard products of the $u$ above $X^{1+\delta}$ for a sufficiently small fixed $\delta>0$. When the product of their radicals is at most $X$, applying a second tilt to $u/\operatorname{rad}(u)$ makes the additive cost arbitrarily small in the secondary coefficient. Larger products of radicals give ternary diagonal conics with squarefree coefficients of product $T\le X$. Within each congruence class the determinant of three points is divisible by $T$. Normalizing to the unit circle shows that each interval of width $T/(2X)$ in the difference of the normalized coordinates contains at most two points of a class. Averaging the divisor costs of the classes gives $O(X\log^6 X)$.
* **Optimize.** Interpolate the area restriction with the height restriction. For tilt $\sigma=zU/x$ the resulting sum of $1/(\operatorname{rad}(u)u^\sigma)$ is at most $\exp((2/z+o(1))U)$ by a finite Euler product and partial summation. The optimal cost of $(1-a)z+2/z$ is $2\sqrt{2(1-a)}$. The product restriction uses a common tilt, with cost $(3-t)z+6/z$.
