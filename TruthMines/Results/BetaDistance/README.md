# Digit changes and Hamming distance in algebraic bases

The Results entry points in `TruthMines.Results.BetaDistance` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

Let $\beta>1$ be real algebraic. Start with $x\in[0,1]$ and write
$d_i=\lfloor\beta T^i(x)\rfloor$ with $T(y)=\{\beta y\}$, starting
at $i=0$. Suppose this greedy expansion has no ultimately periodic
tail. For algebraic $x$, [changes_growth](Main.lean) gives

$$
\frac{\#\{0\le i<N-1 : d_i\ne d_{i+1}\}}{\log N}\longrightarrow+\infty .
$$

This includes $x=1$ in every noninteger rational base, for example
$\beta=3/2$. Indeed, an ultimately periodic expansion of one would
force the base to be an algebraic integer by
[integral_of_periodic](../BetaExpansions/Nonintegral.lean).

## Uniform theorem

Both results allow $x$ algebraic over either the
[curve-period field](../../Core/NumberTheory/Transcendence/Curves/PeriodDefs.lean)
or the [strict E-value field](../EFunctions/Values.lean).
Fix a nonzero integer polynomial $Q(X)=\sum_{k\in S} q_k X^k$ and
put $e_i=\sum_{k\in S}q_k d_{i+k}$.
For every fixed integer $B\ge1$ and real $C$, eventually in $N$,

$$
\#\{0\le i<N:e_i\ne w_i\}>C\log N
$$

for **every** integer word $w$ of length $N$ having at most $Bm$
distinct contiguous factors of length $m$ for each $m\ge1$.
See [distance_growth](Main.lean). The finite word may change
arbitrarily with $N$. The definition of
[PrefixBound](../MahlerPeriods/FiniteWords.lean) never looks past
its endpoint. The choices $Q=1$ and $Q=1-X$ give raw digits and
adjacent differences respectively. For the latter the distance to
zero counts changes, up to one boundary comparison.

## Comparison

[Bugeaud, *On the β-expansion of an algebraic number*, Theorems 1 and 2](https://math.colgate.edu/~integers/j20/j20.pdf#page=3)
bounds the liminf of the change count divided by $\log N$ from below
by $1/\log(\log M(\beta)/\log\beta)$ for algebraic inputs when
$M(\beta)>\beta$, where $M$ is Mahler measure. His convention includes
one additional comparison. We work throughout on non-ultimately-periodic
expansions. Here the ratio diverges even in that general case, including
$x\in\mathbb Q(\beta)$. For Pisot and Salem bases his quantitative
bound for algebraic inputs is stronger than our qualitative divergence.

[Nguyen, *Transcendence and measures via the refined Diophantine
exponent*, Theorem A](https://arxiv.org/pdf/2605.30606#page=4)
uses repetitions with sparse mismatches and a height threshold. Its
dichotomy allows values in the field of definition. Our comparison
is to arbitrary finite words of linear complexity and excludes close
approximations even within that field.

The [block-complexity theorem](../BetaExpansions/README.md) by
itself gives no such estimate. For example, enumerate the nonempty
binary words and place word $j$ in zeros at position $2^{T_j}$, where
$T_j$ is the sum of the lengths through word $j$. Every factor occurs
but there are only $O(\log N)$ ones before $N$. The earlier
[finite-word distance theorem](../MahlerPeriods/PrefixErrors.lean)
and its [E-value version](../EFunctions/Applications.lean) treat
unfiltered integer-base digits.

## Proof

1. [Sampling](Sampling.lean) pads each finite competitor and recodes
   its alphabet. A dyadic maximum selects scales $n$ on which the
   interval $[n,2^j n)$ has $O(j)$ discrepancies for each fixed $j$.
   [Matching](Matching.lean) finds repeated unspoiled blocks of
   length $4n$ with any prescribed finite labels equal at their starts.
2. [Correction](Correction.lean) uses a common finite table for the
   changing low-complexity words. On $[An,(A+L)n)$ for fixed $A\ge1$
   and $L$, each discrepancy costs one shifted constant column.
   The table stays fixed as $L$ increases. [Descent](Descent.lean)
   uses the action theorem to get algebraicity and then the block-field
   dichotomy to put the value in the field of the base.
3. At every place where $1/\beta$ contracts, the same corrected
   prefixes approximate that field element. Thus the relevant
   remainders have logarithmic height. Two different remainders
   preceding identical long blocks would instead incur a linear
   height cost. This gives a [return with matching labels](Orbit.lean).
4. When $Q(\beta)\ne0$, the label records the raw digits up to the
   degree of $Q$. For fixed label the [filtered state](Signal.lean)
   is affine in the original state with nonzero slope $\beta Q(\beta)$.
   A return therefore gives an ultimately periodic greedy expansion.
5. For **any** nonzero $Q$, [Recurrence](Recurrence.lean) recovers
   $d_{i+M}-d_{i+M+P}$ for fixed $M\ge0,P>0$ from a fixed-length
   output block. Indeed, differences between possible inputs satisfy
   a homogeneous recurrence with finitely many states. After a repeat
   their future differences are periodic, and a factorial supplies a
   common period. The new polynomial $X^M(1-X^P)$ is nonzero at
   $\beta$. [Coding](Coding.lean) transfers the distance bound since a
   sliding block code multiplies errors and complexity by at most
   constants, with a bounded loss at the endpoint.
