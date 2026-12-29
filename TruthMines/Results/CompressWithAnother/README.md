# Compressing a prescribed state with another

Let `A` be a strongly connected synchronizing deterministic automaton on
$n \ge 2$ states, with an arbitrary alphabet. Fix a state $q$ and write

$$
\mu(q) = \min\{ |w| : p w = q w \text{ for some } p \ne q\}.
$$

The theorem `compress_with_another_quarter_priced` in [Solution.lean](Solution.lean) (specified in [Statement.lean](Statement.lean))
gives the uniform asymptotic bound

$$
\mu(q) \le (0.2051+o(1))n^2.
$$

For each positive $\varepsilon$ there is an $N$ such that
$\mu(q)\le (0.2051+\varepsilon)n^2$ whenever $n\ge N$. The same $N$
works for all choices of the state, automaton and alphabet. This
improves the earlier coefficient
$(\sqrt{1577}-19)^2/2048=0.209455345\ldots$ of
`compress_with_another_priced`. For every $n\ge 2$,
`compress_with_another_finite` still gives the explicit estimate
$\mu(q)\le n(n+1)/3$.

## External problem and comparison

[Szykuła, *Synchronizing Automata: Open Problems*, §2.3, Conjecture 6](https://doi.org/10.4204/EPTCS.451.3)
asks for a linear bound in this setting. [Wang and Dong, §1](https://arxiv.org/abs/2610.07044v2)
give the general upper bound $\binom n2$ by counting unordered pairs and
prove the value $4n/3$ for a particular infinite family. Even deleting the
other starting pairs containing $q$ from the count gives only
$1+\binom{n-1}{2}$. The
[previous bound](https://github.com/tomato414941/truth-mines/pull/477)
in this directory had coefficient $2-\sqrt 3\approx 0.26795$.
The intermediate priced estimate reduced that coefficient by about 22%;
the quarter-price estimate improves it further. [Su, A one-quarter bound
for merging a specified state](https://hexagonmath.org/2612.02740) gives
an independent general upper bound with leading coefficient $1/4$.
The conjectured linear order remains open.

The initial state $q$ can be prescribed arbitrarily. The partner $p$ and
word $w$ may depend on $q$. The estimate does not bound the time to merge a
given pair or reset all states.

## Quarter-price improvement

[FractionalPrice.lean](FractionalPrice.lean) controls the **number** of high
degree vertices, not just the maximum degree. At a price of $j/4$ per
letter, write $R$ for a minimizing image and $H$ for the vertices of $R$
with fast degree at least $d$. The union of their fibers has at least
$|H|$ states, so strong connectivity steers the prescribed state into it
in at most $n-|H|$ letters. Prepending that path omits at least $d$ outputs.
Optimality gives $4dn\le j(n-|H|)$. Every vertex has degree strictly less
than $j/4$; thus when $4d\le j\le 4(d+1)$ the maximum degree is at most $d$.

Greedily choose a low-degree vertex while one survives. Give each such
vertex weight $d+1$, and every other vertex weight $d$. A low-degree
choice deletes at most $d$ vertices, and a high-degree choice arises only
when every remaining vertex has weight $d$. In either case the removed
weight is at most $d(d+1)$. The independent set consequently has size at
least $|R|/d-|H|/(d(d+1))$, as well as at least $|R|/(d+1)$.
The first inequality can be stronger and is the estimate used at the
noninteger prices.

[QuarterBalance.lean](QuarterBalance.lean) tests the images at quarter-unit
prices $2,9/4,\ldots,15/4$ against the same word at price $2$. Writing
$U=T+1$ and $M=n|Qv|+4|v|$ for an arbitrary test word $v$, the weighted
comparisons and adjacent optimality constraints yield

$$
U\le \frac{31}{57}M+\frac{5496311}{581981400}n^2+2n.
$$

If a comparison runs out of time, price optimality orders the minimizing
lengths so that $U\le 2l_2+n$. The comparison at price $4$, or its own
short-time alternative, then gives $U\le M/2+2n$.

[Tradeoff.lean](Tradeoff.lean) exposes the short image underlying the
unchanged sparse reachable-pair bound. For the corank $c$ of this image
the asymptotic bounds are $2U\le c^2+o(n^2)$ and the new inequality above
with $M=n(n-c)+o(n^2)$. Splitting at $c=1601n/2500$ gives two rational
coefficients strictly below $2051/10000$. The proof is uniform in the
alphabet, and does not address the remaining gap to linear order.

## Independent sets and the finite bound

Write $T=\mu(q)-1$. In the graph $E_t$, distinct vertices are adjacent
when a word of length at most $t$ merges them. For all $t\le T$, the vertex
$q$ is isolated.

1. **Rank from independent sets.** Start with $q$ and one other state.
   Szykuła's avoidance lemma finds a word of length at most $n-1$ that
   avoids $q$ from this set or shrinks it. An independent set cannot
   shrink while that much time is left. Its image is independent at the
   reduced horizon and we can insert $q$ again. Consequently a word of
   length $L$ and rank $m$ forces $T<L+(m-1)(n-1)$. Otherwise we could
   grow an independent set of size $m+1$ at time $L$.
2. **All sizes.** Put $L=n-1$ and choose a minimum-rank word of length at
   most $L$, of corank $c=n-m$. If $T\ge L$,
   [Hong's degree transport](https://hexagonmath.org/abs/2611.00172v1)
   bounds every degree in $E_{T-L}$ by $c$, since $q$ has degree zero in
   $E_T$. The pair graph contributes at least $T-L$ undirected edges.
   Thus $2T\le (n-1)(c+2)$, which combines with step 1 to give the
   finite estimate.

## Comparing the ranks of three words

The key improvement is the following inequality for **every** word $v$.
Set $U=T+1$ and write $r(v)=|Qv|$ for the rank. Then

$$
32 U \le 19\big(n r(v)+4|v|\big) + 64n.
$$

Thus at linear word lengths the coefficient of $n r(v)$ drops from $1$
to $19/32$. The argument uses three auxiliary words, potentially much
longer than $v$.

### Obtaining large independent sets

For each $j\in\{2,3,4\}$ minimize $n r(w)+j|w|$ over all words $w$.
Write $v_j$ for a minimizer, $l_j=|v_j|$, and $R_j=n r(v_j)$.
Suppose $t=T-l_j-n\ge 0$. For any vertex of $Qv_j$, steer $q$ to one
of its preimages in fewer than $n$ steps, then apply $v_j$. This image
is contained in $Qv_j$ and omits every neighbor of the vertex in $E_t$.
Indeed, a surviving neighbor would give a collision involving $q$ by
time $T$. Since the extra letters cost strictly less than $jn$, optimality
implies that fewer than $j$ vertices were omitted. The induced graph has
maximum degree at most $j-1$. Greedily deleting closed neighborhoods
produces an independent set $S$ of size at least $r(v_j)/j$.

The growth argument in [Independent.lean](Independent.lean) works from
any independent $S$ at time $t\le T$. If $|w|\le t$, it gives

$$
t+1+n|S|\le |w|+n(r(w)+1).
$$

For $|S|\ge 2$, insert $q$ if necessary and grow the set until its size
would exceed $r(w)$. The time budget must run out before we can do this
and still read $w$. Smaller sets are covered by the original rank bound.

### Eliminating the lengths

[RankPrice.lean](RankPrice.lean) takes the same test word $w=v_2$ in
all three cases. For each $j$ this yields

$$
jU+R_j \le j(l_j+l_2+R_2+2n)
$$

unless $U\le l_j+l_2+n$, when the comparison runs out of time.
[PriceBalance.lean](PriceBalance.lean) handles these exceptions as well.
Write $M=n r(v)+4|v|$. Optimality gives

$$
R_2+2l_2\le R_3+2l_3,\qquad R_3+3l_3\le R_4+3l_4,\qquad R_4+4l_4\le M.
$$

Suppose $32U>19M+64n$. We have $U\le l_2+R_2$ by the original rank
bound, so $R_2\ge 2U-M>3M/16$. In an exceptional case we also have
$l_j\ge U-l_2-n\ge 2U-M-n>3M/16$. For $j\ge 3$ this gives
$R_j\le M-jl_j\le jR_2$, which recovers the comparison. For $j=2$
it holds immediately.

Add the three comparisons with weights $8,4,1$. Substituting the
optimality inequalities in order gives

$$
\begin{aligned}
32U-64n &\le 24(R_2+2l_2)+12l_3-4R_3+4l_4-R_4 \\
 &\le 20(R_3+3l_3)+4l_4-R_4 \\
 &\le 19R_4+64l_4\le 19M,
\end{aligned}
$$

a contradiction.

## Balancing against reachable pairs

The other half of the proof uses the earlier reachable-pair count.

1. **Sparsity in short images.** Choose a time scale $L$ at which short
   extensions and prepending a word of length at most $n-1$ cost very
   little additional rank. Let $v$ be a word of minimum rank $m=n-c$
   by this time, and put $R=Qv$. For any $y\in Ru$ with $u$ short, steer
   $q$ to a preimage of $y$ under $vu$ in at most $n-1$ steps, then
   apply $vu$. This image lies in $Ru$ and omits every neighbor of $y$
   at a time $t$ slightly below $T$. Since the image has nearly $m$
   states, the internal degrees on all these $Ru$ are small.
2. **Reachable pairs.** Adopt the closures of [Gu, §6](https://doi.org/10.5281/zenodo.25196201)
   with a time allowance for comparing any two short images. The packing
   bound from [the shared finite relation packing theorem](../../Core/Combinatorics/FiniteRelationPacking.lean) gives
   a bounded family of closures covering all $Rw$, even for long $w$.
   Each starts with a short image. New vertices have at least
   $d=m-o(n)$ earlier non-neighbors in $E_t$.
3. **A direct skew set-pairs count.** Exempt the few edges in the seeds
   of these closures. Mark any nonempty selection of remaining fast
   pairs appearing in a common $Rw$. Grow a closure until a first marked
   pair occurs. The two endpoints together with $d$ earlier non-neighbors
   of the new endpoint contain just this one marked pair. Their complement
   meets every other marked pair. Removing the pair and repeating gives
   the hypotheses of [Frankl's inequality](../CernyCubicResetBound/PinFranklAndAvoiding.lean).
   There are at most $\binom{n-d}{2}$ such unordered pairs when
   $n-d\ge 2$, and none otherwise.
4. **Balance.** The state $qv$ is still slow to merge with any other
   point of $R$. Every distance through $t$ therefore occurs on a pair
   in some $Rw$. We obtain $2U\le c^2+o(n^2)$. The new rank estimate
   gives $32U\le 19n(n-c)+o(n^2)$ for the same $c$. The first bound
   increases with $c$, the second decreases, and the main terms meet
   at $c/n=(\sqrt{1577}-19)/32$, giving the stated coefficient.

[Tradeoff.lean](Tradeoff.lean) expresses the two estimates at a common
corank using one integer precision parameter. The constants controlling
the lower-order losses can be very large. The improvement is asymptotic.
