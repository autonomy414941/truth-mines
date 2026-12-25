# Anonymous binary consensus with 2n−2 readable binary swaps

[**`TruthMines.Results.BitConsensus.upper`**](Solution.lean) (proving [`Claim.upper`](Statement.lean)) gives an anonymous,
deterministic obstruction-free binary consensus algorithm using
$2n-2$ readable binary swap objects for every $n\ge 2$.

[Ovens, *The Space Complexity of Consensus from Swap*, Table 1](https://arxiv.org/pdf/2305.06507v2#page=4)
gives the bounds $n-2$ and $2n-1$ for readable binary swaps. The upper
bound comes from [Bowman's non-anonymous register algorithm](https://digitalcommons.dartmouth.edu/senior_theses/67/).
[Section 6, p. 23](https://arxiv.org/pdf/2305.06507v2#page=23) asks
whether binary swaps can beat the $2n-1$ threshold. This construction
does so in the readable model of Table 1 and improves the upper bound
for binary historyless objects as well. It uses both operations.
The exact optimum, the swap-only question and improvements for
ordinary binary registers are left open.

Build with `lake build TruthMines.Results.BitConsensus.Solution`.

## Model and algorithm

Write $k=n-1$. In [Statement.lean](Statement.lean), schedules use process names
but the local algorithm has no access to them. All processes run the
same code and start with only a proposal bit. Each nonterminal step
reads a single bit or swaps one bit and receives the old bit. A
returned process stays put. There is no other shared storage. All
returns, even at different prefixes, must agree. Each return must
have been proposed by a process that has taken a step by then.
Every worker must finish if scheduled alone after any finite prefix.

Initially the first $k$ shared bits are one and the other $k$ are
zero. Let $R=(4(k+1))^{2k}$. A pass reads all positions in increasing
order, one bit at a time. In [Algorithm.lean](Algorithm.lean) a dummy
read at the end of each pass accounts for the local comparison.

```text
z ← proposal
repeat
    w ← one pass
    repeat R−1 times
        if a new pass differs from w then restart the outer loop
    v ← majority of the 2k bits of w and the private bit z
    if all of w is v then return v
    x ← first position at which w differs from v
    z ← Swap(x, v)
```

The large repetition count trades time for space. The proof never
assumes a simultaneous read of two positions. [Evidence.lean](Evidence.lean)
and [Execution.lean](Execution.lean) derive the observation intervals,
vote origins and write rules in [Trace.lean](Trace.lean) from the
actual individual steps.

## How the old bit resolves a tie

Fix a reference bit $v$. Call a position bad if its value differs
from $v$, and call a swap opposing if it posts the other bit.
Suppose at the start of an interval only positions in $B$ can be bad.
Suppose also that only processes in $P$ may make their first swap
in the interval an opposing one. Allow an extra case for an interval
starting at time zero, where a process outside $P$ starts with input
$v$. Assume $|B|+|P|\le k$.

Every opposing swap is the first swap of a distinct process in $P$.
To see this, consider the first violation. If there were $q$ earlier
opposing swaps, then $q\le |P|$. Even across separate reads, at most
$|B|+q\le k$ distinct positions could have supplied the opposing bit.

* A process starting from input $v$ at time zero needs strictly more
  than $k$ such positions to oppose $v$ on its first swap.
* If the process already swapped in the interval, its new passes
  followed its last swap. To oppose with at most $k$ bad observations,
  that last swap must have returned a bad bit. Its address can be
  removed from the set of earlier possible bad positions. From the
  last swap onward, charge every opposing swap, including the last
  swap itself if opposing, to the second term. The new passes could
  therefore have seen at most $|B|+q-1$ bad positions, a contradiction.

See [Budget.lean](Budget.lean) and [Lock.lean](Lock.lean). This is
where the proof uses the return value of a swap.

## Why repeated observations yield a real unanimous point

A pass can mix values from different instants. We prove a stronger
claim allowing exceptions. If only processes in $P$ swap during an
interval, $|P|+|B|\le k$, and each of $R$ consecutive passes observes
$v$ at every position outside $B$, then at some instant in that
interval every position outside $B$ really holds $v$.

Induct on $|P|$. Inside this induction, suppose all but the lowest
$d$ positions are fixed throughout the interval. It suffices to have
$(4(k+1))^d$ passes. At $d=0$ a single pass works. Otherwise split
the passes into $4(k+1)$ equal blocks. If the highest remaining
position $x$ is fixed during one block, descend to $d-1$ on that block.

Otherwise $x$ varies within every block. Each pair of consecutive
blocks supplies a flip to either prescribed bit, by taking a time
with the other bit in the first block and a time with the prescribed
bit in the second. Use the first half for $k+1$ flips to $v$ and
the second half for $k+1$ flips away from $v$.

Two flips to $v$ in the first half have the same writer $p$. Its
$R$ passes for the later flip are entirely in this interval, after
its earlier flip. They saw $v$ at every lower position by the
first-disagreement rule. Every higher position outside $B$ is fixed
at $v$ by the original passes. These new passes have no swaps by $p$.
Apply the outer induction to $P\setminus\{p\}$ and $B\cup\{x\}$.
It supplies a real instant before the later flip with all bad positions
inside $B\cup\{x\}$.

From that instant, $p$'s first swap is the flip to $v$. The preceding
counting argument with $P\setminus\{p\}$ bounds all subsequent
opposing swaps by $k$, contradicting the second half. See
[Changes.lean](Changes.lean), [Pivot.lean](Pivot.lean) and
[Validate.lean](Validate.lean).

A decider makes no swaps from the start of its final passes onwards.
Take $P$ to be the other $k$ processes and $B$ empty. From the resulting
unanimous instant, at most $k$ opposing swaps can occur, too few for
an opposite unanimous instant. For validity, if all participants so
far proposed $v$, take $P$ empty and $B$ the $k$ initially bad positions.
There can be no opposing swap at all. See [Decision.lean](Decision.lean)
and [Safety.lean](Safety.lean).

## Solo progress

After any partial pass the process may discard the observations, start
another full pass, or act on an old plan. A swap always starts a fresh
attempt. In isolation, a fresh attempt obtains $R$ identical passes
on the true word. A repair makes the chosen majority strict, so it
survives any change of the private vote. Each further repair decreases
the minority count until the shared bits are unanimous. The proof in
[Solo.lean](Solo.lean) and [Progress.lean](Progress.lean) works from
arbitrary local states.
