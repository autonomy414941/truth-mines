# Avoiding a state in at most $n^2/2+n$ letters

In a complete deterministic automaton on $n$ states, let $q$ be any state
that some word omits from the image of the whole automaton. There is a
word omitting $q$ of length at most

$$
\left\lfloor n^2/2\right\rfloor+n.
$$

The alphabet is arbitrary. In particular this holds for every state of a
strongly connected synchronizing automaton on at least two states. A
reset followed by a path to any other state shows avoidability in this
case. The qualification matters in general, since a sink fixed by every
letter is unavoidable.

The claims are declared in [Statement.lean](Statement.lean) and proved in
[Solution.lean](Solution.lean) (via [Half.lean](Half.lean), [Protected.lean](Protected.lean),
and [Bound.lean](Bound.lean)), in the namespace `TruthMines.Results.AvoidingThreshold`.

## External problem and comparison

[Szykuła, *Synchronizing Automata: Open Problems*](https://doi.org/10.4204/EPTCS.451.3)
§2.2, Conjecture 2 asks for $2n-2$ in the synchronizing setting.
[Ferens, Szykuła and Vorel, Conjecture 13](https://doi.org/10.4230/LIPIcs.MFCS.2021.46)
concerns the extremal one-state avoiding threshold for general automata.
The conjectured linear order remains open even with strong connectivity
and synchronization.

The survey gives $(n-1)(n-2)+2$ by iterating the
[avoid-or-compress lemma](https://doi.org/10.4230/LIPIcs.STACS.2018.56).
The discussion following Corollary 20 on p. 45 improves this to
$n^2-n\log_2 n+O(n)$. The [MathDiscoveries formalization](https://github.com/mathdiscoveries/cerny-synchronizing-automata/blob/main/CernyAutomata/fidelity.json)
gives an explicit sum of this order in `strongly_connected_avoiding_threshold_le`
and `avoidingBound_eq_sum`. The [earlier result in this directory](https://github.com/tomato414941/truth-mines/pull/480)
gives $2(1-\log 2)n^2+3n+2$. The new bound reduces the leading coefficient
from about $0.613706$ to $1/2$, an improvement of about $18.5\%$.

## Growing two counts together

First assume strong connectivity. Suppose every word of length at most
$T=\lfloor n^2/2\rfloor+n$ covers $q$. At time $t$ consider words of
length at most $t$. Write $d$ for the largest defect $n-|Qv|$.
For each word $w$, call an output **protected** if it belongs to
$Quw$ for every prefix $u$ of length at most $T-t$. Write $p$ for the
largest number of protected outputs. The two maxima may use different
words. Protection persists as $t$ increases.

[Protected.lean](Protected.lean) proves that if $d+p\ge k$ and $k+2\le n$,
then the sum reaches at least $k+2$ at time $t+k+1$. Here is the argument
when $d+p=k$.

1. Choose $w$ with $p$ protected outputs. At most $d+p$ states map into
   those outputs under $w$, since the other $|Qw|-p$ outputs each use at
   least one input. Steer $q$ outside this preimage by a shortest path $a$,
   of length at most $d+p$. The word $aw$ retains the old protected outputs
   and also protects $qaw$, since every allowed prefix still covers $q$.
2. Choose $v$ with defect $d$. If any suffix of length at most $k+1$
   decreases its rank, the two gains suffice. Otherwise all these suffixes
   are injective on $Qv$. At least $k+2$ states can reach $q$ in at most
   $k+1$ letters, by strong connectivity. At least $k+2-d=p+2$ of them
   belong to $Qv$. Each such $x$ is protected at the new time. Indeed,
   choose a short suffix taking $x$ to $q$. After any allowed prefix the
   resulting word still covers $q$, and $x$ is its unique possible source
   within $Qv$.

If the starting sum is $k+1$, just the first step suffices. The formal
proof works directly with witnesses to the lower bound on the sum.

At time zero we can start with $k=0$ or $1$, since $q$ is protected.
The inequality $4t\le k^2$ is preserved by each step because
$(k+2)^2-k^2=4(k+1)$. Choose the starting parity to reach $k=n$.
Then $2t+n\le T$. By the affine span argument in [Images.lean](Images.lean),
an image of minimum rank $Qv$ through time $t$ can shrink in at most $n$
more letters. But every image through time $t+n$ has size at least
$p\ge n-d=|Qv|$, since appending the word witnessing $p$ must cover all
its protected outputs. This contradiction proves the bound.

For general automata let $C$ be the terminal strongly connected component
containing $q$, or the empty set if there is none. Clear all $m$ states
outside $C$ that can reach $q$. Once outside these $m$ states a trajectory
cannot return. With $r$ of them still occupied, a shortest exit from the
occupied set costs at most $m-r+1$ letters. Clearing them costs at most
$m(m+1)/2$. The remaining states that can reach $q$ lie in $C$. Apply
the first result there if needed. The two costs sum to at most
$n^2/2+n$ because $m+|C|\le n$.

## Earlier proof by comparing two images

The argument below gives the previous bound in `avoiding_word` and
`avoiding_threshold` in [Bound.lean](Bound.lean).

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
