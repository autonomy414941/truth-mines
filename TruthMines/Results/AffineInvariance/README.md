# The sharp order of almost affine invariance

For a prime $p$, an integer $K\ge 2$ and $A\subseteq\mathbf F_p$, put

$$
D_K(A)=\max_{0<|a|\le K,\ p\nmid a,\ |b|\le K}
\frac{|A\mathbin{\triangle}(aA+b)|}{p}.
$$

The maximum uses integer representatives for $a,b$. The result is

$$
\min_{|A|=\lfloor p/2\rfloor} D_K(A)
\asymp \min\left(1,\frac{K}{\log p}\right)
$$

with absolute constants, uniformly in both parameters. The lower bound holds
throughout $p/4\le |A|\le 3p/4$. The Lean theorem
[`sharp_affine_invariance`](Solution.lean) (statement in [Statement.lean](Statement.lean)) gives factors $1/10000$ and $10000$.
It counts changed points before dividing by $p$. For a permutation the count
is the size of the symmetric difference with the image, since applying the
permutation to the pair of sets preserves their symmetric difference size.

[Green's Problem 90](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=42)
asks when this error can tend to zero.
[Ma, Tang and Xu, Theorem 1.2 and Remark 1.3](https://arxiv.org/pdf/2605.13454#page=2)
proved the threshold $K=o(\log p)$ and asked for the sharp dependence of the
two rates. The bounds above answer the rate question up to absolute factors.
For example, $K$ of order $\sqrt{\log p}$ gives optimal error of order
$1/\sqrt{\log p}$. The case $K=1$ has no expanding multiplier and is excluded.

## Lower bound

Use the prime valuation approach of Ma, Tang and Xu. Write $D=pD_K(A)$
and let $S$ be the nonconstant Fourier mass of the indicator, with
unnormalized Fourier sums. Then $S=|A|(p-|A|)\ge p^2/16$.
If $K\ge p$, averaging over translations already forces constant relative error.
Assume $K<p$.

1. For $2\le q\le K$, a translation by $qv+d$ is obtained by applying the
   inverse dilation by $q$, translating by $v$, and applying $x\mapsto qx+d$.
   Writing a shift in base $q$ therefore costs at most $2D$ per digit.
   Dilation by $q^t$ costs at most $tD$ for any positive integer $t$.
2. Put $B=q^t$. Each translation by $0\le j<2B$ costs at most $2(t+1)D$.
   At a centered frequency $r$ with $2B|r|\ge p$, the geometric sum of the
   $2B$ phases has modulus at most $B$, by the chord bound
   $|e^{2\pi i r/p}-1|\ge 4|r|/p$. Hence the mean squared phase displacement
   is at least one. Parseval bounds the mass of these frequencies by $2(t+1)pD$.
3. Dilation sends each remaining frequency to an integer multiple of $B$
   without wrapping. Compare the original coefficients with the coefficients
   transported by this one dilation. Parseval and the squared triangle
   inequality bound the mass on nonmultiples by $2tpD+4(t+1)pD\le 10tpD$.
4. Suppose $320tD\le p$. For every prime $\ell\le K$ take
   $q=\ell^{\lfloor\log_\ell K\rfloor}$. At least half the mass $S$ lies on
   nonzero multiples of $q^t$. Thus the weighted mean of
   $v_\ell(|r|)\log\ell$ is at least $t\log q/2$. Summing gives
   $t\log\operatorname{lcm}(1,\ldots,K)\le 2\log p$ by unique factorization.
   The contributing frequencies may differ for each prime.

The Chebyshev bound $\log\operatorname{lcm}(1,\ldots,K)\ge K/6$ now
contradicts the choice $t=\lfloor 12\log p/K\rfloor+1$.
See [Moves](Moves.lean), [Fourier](Fourier.lean), [Interval](Interval.lean),
[Transport](Transport.lean), [Valuations](Valuations.lean) and [Lower](Lower.lean).

## Upper bound

Take $t=\lfloor\log p/(100K)\rfloor$, using the trivial bound if $t=0$.
Put $Q=\operatorname{lcm}(1,\ldots,K)^t$. Then $Q^{12}\le p$ by the
upper Chebyshev estimate in [Weights](Weights.lean). Form the family $F$
of all maps $x\mapsto mx+j$ with $|m|$ a positive divisor of $Q$ and
$0\le j<Q^3$. These give distinct permutations modulo $p$.
Write $M=|F|$ so $M\le Q^5$, $4M^2\le p$ and $tM\le p$.

For an allowed map $s(x)=ax+b$, all but at most $4M/t$ members $f$ of $F$
are of the form $g\circ s$ with $g\in F$.

* For a prime $\ell\le K$, a divisor missing $\ell$ gives a whole column of
  divisors by multiplying by successive powers of $\ell$. Hence the fraction
  missing $\ell$ is at most $2\log\ell/(t\log K)$. This fraction is
  subadditive under multiplication of the required divisor, so at most
  $2/t$ of the slopes fail $a\mid m$.
* Otherwise take slope $m/a$ and offset $j-(m/a)b$ for $g$.
  Dropping a margin of $Q^2$ at each end of the offset interval costs
  at most a further $2/t$ fraction.

For each $z$ take the set $P_z=\{f^{-1}(z): f\in F\}$.
At most $4M/t$ points of $P_z$ can leave it under any allowed map. For a set
$A$ covering at most half the field, there exists a $z$ with
$|P_z\setminus A|\ge M/4$. Indeed at most $M^2$ inputs witness a collision
of two distinct maps. Every remaining input outside $A$ contributes to
$M$ distinct sets $P_z$. Average over $z$.

These facts let us add sets $P_z$ until reaching half size while keeping
the outgoing count of the union at most $16|A|/t$ for every map.
The formal proof maximizes the cardinality subject to this bound and a cap of
$\lfloor p/2\rfloor+M$. Trimming at most $M$ points leaves at most $17p/t$
outgoing points, hence at most $34p/t$ changed points.
See [DivisorBox](DivisorBox.lean), [Family](Family.lean),
[Retained](Retained.lean), [Boundary](Boundary.lean), [Patches](Patches.lean),
[Assemble](Assemble.lean) and [Upper](Upper.lean).
