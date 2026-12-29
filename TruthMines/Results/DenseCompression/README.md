# Avoid-or-compress words for large sets of states

Let $S$ be a set of $n-m$ states of a strongly connected synchronizing
complete deterministic automaton on $n$ states. Fix a nonempty proper
subset $B$ of $S$. Write $a(S,B)$ for the shortest length of a word
$w$ such that $B\nsubseteq Sw$ or $|Sw|<|S|$.

**Theorem** ([Statement.lean](Statement.lean) / [Solution.lean](Solution.lean), `TruthMines.Results.DenseCompression.avoid_or_compress`).
For every $\varepsilon>0$ there is an $M$ such that, for every $m\ge M$,
uniformly in $n$, the alphabet, $S$ and $B$,

$$
a(S,B)\le \min\{n-|B|,\ (1/3+\varepsilon)m^2\}.
$$

The proof works for arbitrary $S$, including the reachable images
$S=Qv$ in the extremal problem. It also gives **pure compression** in
the range $m\ge C_\varepsilon$, $n\ge C_\varepsilon m$, $|S|\ge 2$.
There a word of length at most $(1/3+\varepsilon)m^2$ strictly reduces
$|S|$ (see `compress_dense`). The constants are large. These are
asymptotic bounds.

## Comparison

[Szykuła, Open Problem 4](https://arxiv.org/abs/2608.24245) asks for
tight bounds in terms of the two set sizes. The
[avoid-or-compress lemma](https://doi.org/10.4230/LIPIcs.STACS.2018.56)
and the Frankl–Pin bound give
$\min\{n-|B|,\binom{m+2}{2}\}$, as in
[Wang and Dong, equation (1)](https://arxiv.org/abs/2610.39833v2).
The theorem lowers the leading coefficient of the defect term from
$1/2$ to $1/3$. For example, when $n-|B|\ge m^2$ the improvement is
asymptotically a third of that upper bound.

Wang and Dong's Conjecture 13 predicts the sharp term $3m-1$ for
$m\ge 4$. Their binary examples attain the proposed lower bound, and
they prove equality for defects four and five. Their
[additional proof notes](https://github.com/dongxuelian2/cerny-direct-attack/blob/eb87dece1c6d36337d39ecfcf79f6c1b23e5aa4f/PROOF.md#L2913-L4460)
give a finite reduction and sufficient conditions for the linear bound,
including matching and rotation arguments. The gap between linear and
quadratic growth remains open.

The short-rank and closure strategy comes from
[Gu, §§5–7](https://doi.org/10.5281/zenodo.25217464). Those estimates
control errors on the scale $n^2$. Here $m$ can be much smaller than
$n$, precisely where the $n-|B|$ bound can be much larger than $m^2$.
We need the errors on the scale $m^2$.

## Proof

Write $E_t$ for the graph on the states whose edges are pairs mergeable
in at most $t$ letters. Suppose $S$ is independent in $E_T$. Fix a
precision parameter $p$. We can assume $n$ is at least a sufficiently
large multiple of $m$ depending on $p$. Otherwise $n-|B|=O_p(m)$.

**A rank budget.** If the independence number stays at $n-j$ through
an interval of $2j+1$ steps, take an independent set of that size at
the later time. Its short images are all maximum independent sets at
the earlier time. Hajnal's intersection inequality gives at least
$n-2j$ common states. Protecting just $n-2j-1$ of them contradicts the
avoid-or-compress lemma. Hence decreasing time by $2j+1$ allows an
increase of the independent set by one. Iterating down from defect
$m$ through $d$ produces a set larger than the rank of any word $v$
of defect $d\le m$, so [Growth.lean](Growth.lean) gives

$$
T+d^2 < |v|+(m+1)^2.
$$

**A common test word.** Set $P=O_p(m)$ and choose a large constant $K$
depending on $p$. Unless $T=O_p(m)$, every word of length at most
$2KP$ has defect at most $m$. Inspect the maximum defect attained
within successive length bounds spaced $2P$ apart. At some step the
increase is at most $m/K$. Take a maximizing word $v$ at the start of
that step and put $R=Qv$, $d=n-|R|$. All words of length at most
$|v|+2P$ have rank at least $|R|-m/K$.

**Degree transport.** Work at time $t=T-O_p(m)$, with room for short
prefixes. Every state belongs to some image of $S$ reached in at most
$m$ letters, by a shortest path from $S$. That image is independent
in $E_{T-m}$, so the global maximum degree is at most $m$.
Every edge touches the complement of $S$, giving at most $2m^2$
ordered edges. At most $2Km$ vertices have degree greater than $m/K$.

For $|u|\le P$, take any $x\in Ru$. Steer from outside the high-degree
vertices to a preimage of $x$ under $vu$ in at most $2Km\le P$ letters,
say by $z$. In $Qzvu$ every fast neighbor of $x$ lifts to a neighbor
of the chosen starting vertex. At most $m/K$ points of $Ru$ are
lost by prepending $z$. Thus the internal degree in $E_{t+P}[Ru]$
is at most $e=2\lfloor m/K\rfloor$ and there are at most $2me$ internal
ordered edges. See [Sparsity.lean](Sparsity.lean).

**Counting pairs.** The [closure argument](../../Core/Automata/ReachablePairs/Closure.lean)
separates distinct initial closures by at least $h^2$ ordered cross
edges for $h=\lfloor m/p\rfloor+1$. We make three changes to keep
its cost independent of $n$.

* Retain a set of $2Dm$ vertices containing all vertices of degree
  greater than $m/D$, where $D=16p^2$. A discarded cross edge either
  lies inside one of the two images or touches a discarded vertex in
  their symmetric difference. This costs at most $4me+2m^2/D$ edges.
  At least $h^2/2$ remain. [Packing.lean](Packing.lean) applies the
  [packing bound](../../Core/Combinatorics/FiniteRelationPacking.lean) to the traces
  on the retained set. There are at most $b^b$ representatives for a
  constant $b$ depending only on $p$.
* Every active closure contains at least $n-m$ states. Counting only
  activation and the last $m$ possible increases gives simultaneous
  stabilization once $P>b^b(m+1)$. The resulting sets cover all
  images of $R$, even under arbitrarily long words.
* Charge the actual internal edges of the seeds, at most $2me$ per
  representative, in the [skew set-pairs argument](../../Core/Automata/ReachablePairs/PairCount.lean).

A pair in $Sv$ is still unmerged through time $t$. A shortest merger
therefore supplies at least $2t$ distinct ordered edges of $E_t$
occurring together in images of $R$. By the count above,
[Tradeoff.lean](Tradeoff.lean) gives

$$
2t\le (d+h+3e+2)^2 + 2b^bme.
$$

**Optimization.** Choose $b=32D^2p^2$, then $K$ large enough to
make the terms involving $e$ negligible at precision $1/p$, and
finally $P$ a sufficiently large multiple of $m$. The two time
inequalities cancel $d^2$. [Parameters.lean](Parameters.lean)
proves $3p(T+1)\le(p+66)m^2$ for all sufficiently large $m$ and
$n/m$. Apply this to the last independent time and take $p>22/\varepsilon$.
