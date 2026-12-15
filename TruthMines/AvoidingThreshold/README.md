# A quadratic improvement for avoiding a state

In a complete deterministic automaton on $n$ states, let $q$ be any state
that some word omits from the image of the whole automaton. There is a
word omitting $q$ of length at most

$$
2(1-\log 2)n^2+3n+2.
$$

Here $\log$ denotes the natural logarithm. The leading coefficient is
about $0.613706$. The alphabet is arbitrary. In particular the bound
holds for every state of a strongly connected synchronizing automaton
on at least two states. A reset followed by a path to any other state
shows avoidability in this case. Without strong connectivity the
qualification about avoidability matters, since a sink fixed by every
letter is unavoidable.

The two statements are `avoiding_word` and `avoiding_threshold` in
[Bound.lean](Bound.lean), in the namespace `TruthMines.AvoidingThreshold`.

## External problem and comparison

[Szykuła, *Synchronizing Automata: Open Problems*](https://doi.org/10.4204/EPTCS.451.3)
§2.2, Conjecture 2 asks for $2n-2$ in the synchronizing setting. The
conjectured linear bound remains open even with strong connectivity.
The same section gives $(n-1)(n-2)+2$ by iterating the
[avoid-or-compress lemma](https://doi.org/10.4230/LIPIcs.STACS.2018.56).
The discussion following Corollary 20 on p. 45 improves this to
$n^2-n\log_2 n+O(n)$. The [MathDiscoveries formalization](https://github.com/mathdiscoveries/cerny-synchronizing-automata/blob/main/CernyAutomata/fidelity.json)
gives an explicit sum of this order in `strongly_connected_avoiding_threshold_le`
and `avoidingBound_eq_sum`. Our bound reduces the leading coefficient
by about 38.6%. The comparison is asymptotic. For small $n$ one can
keep the earlier bound.

## How comparing two images helps

Let $P$ consist of the states that can reach $q$, and put
$S(w)=Qw\cap P$ and $r(w)=|S(w)|$. A state outside $P$ cannot
enter it. Consequently $S(wu)\subseteq S(w)u$, while
$S(vw)\subseteq S(w)$ follows from prepending a word.

Suppose all words of length at most $T$ cover $q$.
[Images.lean](Images.lean) gives two rank reductions.

1. If $|v|+n\le T$, some suffix of length at most $n$ decreases $r(v)$.
   Otherwise all such suffixes act injectively on $S(v)$ and their images
   contain $q$. The differences of their indicators from that of $S(v)$
   vanish at $q$. Szykuła's linear span argument, implemented in
   `subspace_stabilization_obstruction`, forces the pushforward of the
   indicator to have coordinate 1 at $q$ for every word. An avoiding
   word has coordinate 0 there.
2. Suppose $r(v)<r(w)$ and $|v|+|w|+n\le T$. Take
   $X=S(w)\setminus S(vw)$, of size at least $r(w)-r(v)$. A shortest
   path from $X$ to $q$ has length at most $n-|X|$, since it can use
   only distinct points outside $X$ after its start. Write $u$ for
   this path. Since $vwu$ covers $q$, some point in $S(vw)$ also
   reaches $q$ under $u$. This collision in $S(w)$ decreases $r(w)$
   at cost at most $n-r(w)+r(v)$.

## Summing the savings

Set $T=2(L+n)+n$ and let $m$ be the minimum live rank through time
$L+n$. At a word $w$ of length $t<L$ and rank $k=r(w)$, start the first
reduction from a minimizer and apply it $j=\lfloor (L+n-t)/n\rfloor$
times. The resulting auxiliary word $v$ satisfies

$$
|v|\le 2(L+n)-t,\qquad r(v)\le m-j<k.
$$

The second reduction now gives a suffix of length $s\le n$, taking the
rank to $k'<k$, with $ns\le n(n-k+m)-L+t$. Put
$H=n^2+n(n-k+m)-L+t$. We have $H\ge n^2+ns$, hence

$$
n\log(H'/H)\le n\frac{n(k-k')+s}{H}\le k-k'.
$$

Stop when $L\le t\le L+n$. Here $m\le k\le n$, so $H\ge n^2$ and
$n\log(2n^2/H)\le k-m$. Induction therefore gives the latter
inequality at every step, in particular at $t=0$. There
$H=n^2+n(n-k+m)-L$. Substituting
$\log(H/n^2)\le H/n^2-1$ gives $L\le (1-\log 2)n^2$.
Taking the largest such integer horizon strictly below the shortest
avoiding length gives the stated finite bound.
