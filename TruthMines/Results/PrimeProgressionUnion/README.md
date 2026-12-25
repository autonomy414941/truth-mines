# A power improvement for Green's problem 43

Let $U=N^{0.51}$. Choose any integer $a(p)$ for each prime $U\le p<2U$.
Write $X$ for the integers $1\le x\le N$ satisfying at least one of the
congruences $x\equiv a(p)\pmod p$.

[Green43.lean](Green43.lean) proves
$|X|\gg N^{2549/2600}/\log N$ uniformly over all the choices, for all
sufficiently large $N$. The theorem is
`TruthMines.Results.PrimeProgressionUnion.green43_lower_bound` (declared as `Claim.green43_lower_bound` in [Statement.lean](Statement.lean) and proved in [Solution.lean](Solution.lean)).

[Green's Problem 43](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.43)
asks for $N^{1-o(1)}$, which remains open. Since distinct progressions
intersect at most once, retaining about $N^{0.49}$ of them and applying
inclusion-exclusion gives exponent $0.98$. The gain here is $1/2600$.
The [sub-square-root result](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000059)
concerns primes below the transition. Yu obtains the sharp order $N/\log N$
[under an affine concentration hypothesis](https://doi.org/10.5281/zenodo.24802105)
and [for most values of a common perturbation](https://doi.org/10.5281/zenodo.24702268).
Our estimate applies to the original assignment with no structural assumptions.

## Proof

Use the $t$ primes $U<p\le 1.5U$, set $Y=N^{0.49}$,
$K=\lceil Y/20\rceil$, $R=N^{51/2600}$ and $m=\lceil 2000 R\rceil$.
The prime number theorem gives $t\log N\ge U/4$ for large $N$.
We show that $|X|m\ge tK$.

Suppose otherwise. Call a point rich if it lies on more than $m$
progressions, and a progression good if it has at least $3K$ rich points.
Each progression has at least $5K$ points. The points of multiplicity at
most $m$ account for fewer than $tK$ incidences, so more than half the
progressions are good. Some point $y$ lies on at least $m$ good progressions.
Choose $m$ of them, with prime steps forming a set $B$.

For each prime $p$ in our range let $T_p$ consist of $q\in B$ with
$q\ne p$ for which the two progressions intersect away from $y$.
On each chosen progression there are at least $2K$ rich points other than $y$,
and each contributes at least $m$ other primes, without repetition.
Thus $\sum_p |T_p|\ge 2Km^2$.
[Incidences.lean](Incidences.lean) also shows that the intersection for
$q\in T_p$ is $y+j_q q$ where
$$
 |j_q|\le 20K,\qquad j_q q\equiv a(p)-y\not\equiv 0\pmod p .
$$
Here $j_q$ depends on $p$. A second intersection at $y$ would make the
nonzero difference of the two points divisible by $pq>N$, proving
the required nonvanishing.

Let $E_p$ count ordered pairs $S,T$ of 26-element subsets of $T_p$ having
equal sums of the $j_q$. For $S\ne T$ such a collision forces $p$ to divide

$$
\left(\prod_{q\in S\cup T}q\right)
\left(\sum_{q\in S}\frac1q-\sum_{q\in T}\frac1q\right).
$$

This integer is nonzero by reduction modulo any prime in the symmetric
difference. With $P=\lceil U\rceil$ its absolute value is at most
$52(P^2)^{52}\le P^{105}$. Thus at most 105 primes contribute for each
off-diagonal pair. [Reciprocals.lean](Reciprocals.lean) proves this
divisor bound. Diagonal pairs contribute at most $t m^{26}\le m^{52}$,
giving $\sum_p E_p\le 106m^{52}$.

There are at most $1041K$ possible sums for each prime. Cauchy–Schwarz
gives $\binom{|T_p|}{26}^2\le 1041K E_p$.
Since $26t\le Km^2$, the positive parts $(|T_p|-26)_+$ sum to at least
$Km^2$. The power mean inequality in [Moment.lean](Moment.lean) now gives

$$
 (Km^2)^{52}\le t^{51}(26!)^2\,1041K\cdot106m^{52}.
$$

After cancellation this contradicts the choice of $m$, using $t\le 2U$
and $R^{52}Y^{51}=U^{51}$. Finally $UY=N$ and $m\le 2001R$, giving
the asserted bound.
