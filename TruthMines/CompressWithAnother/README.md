# Compressing a prescribed state with another

Let `A` be a strongly connected synchronizing deterministic automaton on
$n \ge 2$ states, with an arbitrary alphabet. Fix a state $q$ and write

$$
\mu(q) = \min\{ |w| : p w = q w \text{ for some } p \ne q\}.
$$

[Bound.lean](Bound.lean) proves

$$
\mu(q) \le \frac{n(n+1)}{3}
\qquad\text{and}\qquad
\mu(q) \le (2-\sqrt 3 + o(1))n^2.
$$

The second estimate is uniform over the state, automaton and alphabet. It
means that for each positive $\varepsilon$ there is an $N$ such that
$\mu(q) \le (2-\sqrt 3+\varepsilon)n^2$ whenever $n\ge N$. The finite estimate
has no unspecified constants.

## External problem and comparison

[Szykuła, *Synchronizing Automata: Open Problems*, §2.3, Conjecture 6](https://doi.org/10.4204/EPTCS.451.3)
asks for a linear bound in this setting. [Wang and Dong, §1](https://arxiv.org/abs/2610.07044v2)
give the general upper bound $\binom n2$ by counting unordered pairs and
prove the value $4n/3$ for a particular infinite family. Even deleting the
other starting pairs containing $q$ from the count gives only
$1+\binom{n-1}{2}$. The asymptotic coefficient above is about $0.26795$.
The conjectured linear order remains open.

The initial state $q$ can be prescribed arbitrarily. The partner $p$ and
word $w$ may depend on $q$. The estimate does not bound the time to merge a
given pair or reset all states.

## Proof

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
3. **Sparsity in short images.** Choose a time scale $L$ at which short
   extensions and prepending a word of length at most $n-1$ cost very
   little additional rank. Let $v$ be a word of minimum rank $m=n-c$
   by this time, and put $R=Qv$. For any $y\in Ru$ with $u$ short, steer
   $q$ to a preimage of $y$ under $vu$ in at most $n-1$ steps, then
   apply $vu$. This image lies in $Ru$ and omits every neighbor of $y$
   at a time $t$ slightly below $T$. Since the image has nearly $m$
   states, the internal degrees on all these $Ru$ are small.
4. **Reachable pairs.** Adopt the closures of [Gu, §6](https://doi.org/10.5281/zenodo.25196201)
   with a time allowance for comparing any two short images. The packing
   bound from [TripleRendezvous](../TripleRendezvous/Packing.lean) gives
   a bounded family of closures covering all $Rw$, even for long $w$.
   Each starts with a short image. New vertices have at least
   $d=m-o(n)$ earlier non-neighbors in $E_t$.
5. **A direct skew set-pairs count.** Exempt the few edges in the seeds
   of these closures. Mark any nonempty selection of remaining fast
   pairs appearing in a common $Rw$. Grow a closure until a first marked
   pair occurs. The two endpoints together with $d$ earlier non-neighbors
   of the new endpoint contain just this one marked pair. Their complement
   meets every other marked pair. Removing the pair and repeating gives
   the hypotheses of [Frankl's inequality](../CernyCubicResetBound/PinFranklAndAvoiding.lean).
   There are at most $\binom{n-d}{2}$ such unordered pairs when
   $n-d\ge 2$, and none otherwise.
6. **Balance.** The state $qv$ is still slow to merge with any other
   point of $R$. Every distance through $t$ therefore occurs on a pair
   in some $Rw$. We obtain $2T\le c^2+o(n^2)$, while step 1 gives
   $T\le n(n-c)+o(n^2)$. The two main terms agree at
   $c=(\sqrt 3-1)n$, giving the claimed coefficient.

The finite counting lemmas use explicit losses throughout.
[Tradeoff.lean](Tradeoff.lean) makes both estimates at a common corank
using one integer precision parameter. The four newly accessible lemmas
in `TripleRendezvous` are used with their original statements and proofs.
