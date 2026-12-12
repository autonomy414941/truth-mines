---
status: active
summary: Prior work on Goldbach exceptional sets and an asymptotic obstruction to counting reflected composite candidates by a union bound.
---

# Binary Goldbach

Pintz and Althöfer give the conditional exceptional-set exponent, its threshold for beating $11/20$, and the $7/10$ Guth–Maynard crossover in §§4.5–5. Grimmelt and Teräväinen explain the sign obstruction to convolving two lower sieves in §1.2 and give the character factors that remove the bad sign pattern. A presieve that removes every prime factor of the character conductor from both shifted arguments suffices to ensure character values in $\{-1,1\}$. This condition depends on the prime divisors of the conductor. [Pintz and Althöfer](https://arxiv.org/html/2610.15559v1) · [Grimmelt and Teräväinen](https://arxiv.org/html/2508.16400v2)

## Range of the reflection sieve

For an even target $x$, the reflection criterion counts primes $p\in[3,x-3]$ with $p\nmid x$. It certifies a representation when this count exceeds the sum of $\lfloor(x-3-q)/(2q)\rfloor$ over odd primes $q\le\sqrt{x-3}$ with $q\nmid x$. The sum counts odd proper multiples of each possible divisor, including overlaps and multiples whose reflections are composite. [Audited criterion](https://github.com/tomato414941/truth-mines/blob/25b81237eb1c865e9046b972223ca4ac3e3d941d/TruthMines/GoldbachExceptionalAndChenBarriers/CoprimeSieveAndSingularSeries.lean)

The criterion fails for all sufficiently large even $x$. Restrict the sum to $x^{1/8}<q\le\sqrt{x-3}$. By Mertens' second theorem the sum of reciprocals of primes in this interval tends to $\log 4$. At most seven distinct primes in the interval can divide $x$, since the product of eight exceeds $x$. Omitting them changes the reciprocal sum by at most $7x^{-1/8}$. Each floor differs from $x/(2q)$ by at most two, and the interval has at most $\sqrt{x}$ terms. The restricted sum divided by $x$ therefore tends to $(\log 4)/2>1/2$, while there are at most $x/2$ odd candidates. This obstruction concerns the union bound. The reflection argument remains available for bounds that exploit overlaps or primality of the reflected candidates. [Mertens' second theorem](https://arxiv.org/abs/math/0504289)
