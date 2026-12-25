# The exact number of swap objects for obstruction-free set agreement

For $n,k\ge 1$, the minimum number of swap-only objects for deterministic
one-shot $k$-set agreement among $n$ processes is

$$
\boxed{\left\lceil n/k\right\rceil-1=\left\lfloor (n-1)/k\right\rfloor}
$$

The objects have unbounded domains. Equivalently, a bank of $m$
objects suffices exactly when $n\le k(m+1)$.

[`Claim.frontier` and `Claim.sharp`](Statement.lean) (proved in [Solution.lean](Solution.lean)) check
both directions. Build with `lake build TruthMines.Results.SwapFrontier.Solution`.

Sean Ovens posed the exact space question in
[DISC 2023, §5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol281-disc2023/LIPIcs.DISC.2023.46/LIPIcs.DISC.2023.46.pdf#page=5)
and [*The Space Complexity of Consensus from Swap*, §6](https://arxiv.org/pdf/2305.06507v2#page=23)
([JACM version](https://doi.org/10.1145/3631390)). The full paper gives
an $n-k$ upper bound and a $\lceil n/k\rceil-1$ lower bound when $n>k$.
The earlier [four-process construction](../OneSwap/README.md) refutes
the conjecture that $n-k$ is necessary. **The new result here is the
matching upper bound for every $n,k$.** For example, 17 processes can
solve 3-set agreement with five objects, and four cannot suffice.

## Model

In [Model.lean](Model.lean) a process may do local computation or swap
one natural number into one address and receive its old contents.
All choices of address and posted symbol precede the response. There
are no reads. The shared initial state is independent of the inputs.
Private state is unrestricted.

Schedules are finite lists of names. A return is permanent. Across
all prefixes of a schedule there are at most $k$ different answers.
Every answer is the input of a process that has taken a step by
the time of that answer. Proposals range over the natural numbers.
From every prefix, each process returns if given enough solo steps.
The construction is anonymous and the converse allows distinct
process policies. The bound concerns object count. Ranks can require
unbounded precision and the proof gives no uniform solo step bound.

## Algorithm

If $m=0$ and $n\le k$, simply return the input on the first private
step, as in [Empty.lean](Empty.lean). For $m>0$ the algorithm in
[Algorithm.lean](Algorithm.lean) uses threshold $T=n+1$. Every slot
initially holds $(0,0)$. A rational rank and a natural number are
encoded together as a single natural number.

```text
r ← 0
v ← input
e ← 1
t ← 0
while r < T
    (s,w) ← Swap(t mod m, (r,v))
    t ← t+1
    if r < s
        (r,v) ← (s,w)
    else
        e ← e/2
        r ← min(T, r + (r−s+e)/m)
return v
```

All arithmetic is exact. Each iteration has one shared operation.
A higher rank is taken by exchanging tokens. In the other case the
process retains its estimate, leaves a copy at the old rank in the
slot and increases its private rank. Only a **strictly** higher rank
can introduce a different estimate, so the initial dummy can never
be adopted. [Safety.lean](Safety.lean) tracks the participating input
behind each estimate.

## Why at most k different values can return

Fix any finite set $V$ of values. Maintain an upper bound $b(v)$ on
the rank of every copy of $v$, private or shared. The bound starts at
zero. Let $R$ be the sum of all $n+m$ ranks, including those of processes
that have returned, and $E$ the sum of the remaining private allowances.
The invariant in [Budget.lean](Budget.lean) is

$$
(m+1)\sum_{v\in V} b(v) \le R+n-E.
$$

Exchanging two tokens preserves both sides. Otherwise write $r'$ for
the new private rank, $r$ for the old private rank and $s$ for the old
shared rank. The allowance spent is $a=e_{\rm old}/2$. Increase only
$b(v)$ by $r'-r$. By [Bounds.lean](Bounds.lean),

$$
m(r'-r)\le r-s+a,\qquad (m+1)(r'-r)\le (r'-s)+a.
$$

The quantity $r'-s$ is precisely the increase in $R$ because the old
private rank $r$ moves into the slot. This pays for the increase on
the left even if $v\in V$.

Choose $V$ to be the set of all distinct answers. Each requires rank
$T$. With $h=|V|$, [Count.lean](Count.lean) gives

$$
(m+1)hT\le(n+m)T+n < (n+m+1)T.
$$

Thus $(m+1)h\le n+m$ by integrality, so $h\le k$ if $n\le k(m+1)$.

## Why a solo process finishes

Suppose a process takes infinitely many solo steps without returning.
Let $r$ denote its private rank and let the shared ranks be $s_j$.
Consider the sum of signed gaps

$$
D=mr-\sum_j s_j.
$$

The private rank strictly increases. On exchanging with a higher rank
$s$, the gap sum increases by $(m+1)(s-r)$. Otherwise the threshold
has not been reached, so the increase in $D$ is exactly the positive
allowance spent on this step. See [Gap.lean](Gap.lean).

After one pass of $m$ steps every shared rank is at most the current
private rank. Hence $D\ge0$, and one step later $D$ is some $d>0$.
In any subsequent full pass from private rank $p$ to $q$, every
ending shared rank is at least $p$. Consequently $d\le D_{\rm end}
\le m(q-p)$. Each pass gains at least the fixed amount $d/m$, which
eventually contradicts $r<T$. [Sweep.lean](Sweep.lean) checks the
cyclic visits starting at an arbitrary offset, and
[Progress.lean](Progress.lean) applies the argument after any prefix.

## Converse

[Coupling.lean](Coupling.lean), [Erasure.lean](Erasure.lean) and
[Lower.lean](Lower.lean) formalize the deterministic case of
[Ovens, Lemma 9 and Theorem 10](https://arxiv.org/pdf/2305.06507v2#page=11).
One participant suffices for the first answer. To add a fresh answer
$d$, give $m+1$ unused processes proposal $d$ and compare with a
constant-$d$ execution. Run a fresh process in both histories up to
its first distinguishing access. That step erases a differing address
because both posts are identical. At most $m$ such losses are possible
before some process can copy a solo return of $d$. Hence
$1+k(m+1)$ processes would allow $k+1$ distinct answers, already on
inputs from $0$ through $k$.
