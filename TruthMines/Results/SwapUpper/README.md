# The space required for consensus on swap-only bits

For $n\ge2$ processes and $q\ge2$ proposal values the optimal number
of binary swap-only objects is

$$
\Theta(n+\log q).
$$

[**`TruthMines.Results.SwapUpper.bounds`**](Order.lean) checks both directions
in the [same model](../SwapCodes/Model.lean). If $q\le 2^h$, there is
a deterministic obstruction-free algorithm using at most $25n+3h+1$
shared bits. Conversely, any such algorithm on $b$ bits has
$2b\ge 3(n-1)$ and $2^b\ge q+1$, even with private choices and
nondeterministic solo-termination. For the upper bound take
$h=\lceil\log_2 q\rceil$. For the lower bound the maximum of the two
requirements is at least half their sum.

[Ovens, *The Space Complexity of Consensus from Swap*, Table 1 and §3](https://arxiv.org/pdf/2305.06507v2#page=4)
gives an $n-1$ object swap-only algorithm with unbounded lap counters.
The binary-domain upper bound in that table uses **readable** objects.
[Section 6](https://arxiv.org/pdf/2305.06507v2#page=23) asks about
binary swaps and about the space for $n$-valued consensus with binary
historyless objects. Here the optimum order holds with **no read
operation** and arbitrary finite proposal alphabets. The result
leaves the optimal constants open, including whether swap-only bits
can beat $2n-1$ for binary proposals.

The [register construction](../CodedConsensus/README.md) for $q=n$
uses read operations and one permanent announcement bit per proposal.
Here every probe changes or rewrites the addressed bit. A shared
bank of confirmation marks replaces the per-proposal announcements,
which would cost exponentially many bits for long proposals.

Build with `lake build TruthMines.Results.SwapUpper.Order`.

## Model and storage

In [Model.lean](Model.lean) a process knows its name and proposal.
Each nonterminal step chooses a bit and a value, atomically replaces
the bit, and privately receives the old bit. This applies to flags
as well. All storage starts at zero.

[Upper.lean](Upper.lean) proves agreement between any two returns
in one execution, including at different prefixes. At the time of a
return a process with that input has already taken a step. Each
process can finish alone after any finite prefix. [Transfer.lean](Transfer.lean)
puts every bit into a single address range and replays the algorithm
one step at a time in the lower-bound model. There are zero ternary
objects and the only choice is the unique element of `Unit`.

| Bits | Count | Purpose |
| --- | ---: | --- |
| Data | $3(h+6n)$ | One binary word |
| Confirmation marks | $6n+1$ | Evidence that the word belongs to a participant |
| Notification flags | $n$ | One per reader, for detecting interference |

Choose words $W_d$ for all proposals with pairwise Hamming distances
greater than $6n$. For length $L=3(h+6n)$, weight a candidate by
$2^{L-\operatorname{dist}}$ relative to a fixed word. The sum over
all candidates is $3^L$, by factoring over coordinates. A candidate
within distance $6n$ contributes at least $2^{L-6n}$. With fewer than
$2^h$ words selected the total weight over all selected centres is
strictly less than $2^L 2^{L-6n}$, since $3^3\le2^5$. Thus a new word
can be chosen greedily. [Packing.lean](Packing.lean) proves existence.
This is a space bound. The finite codebook and local search can be
expensive.

## Algorithm

Here is the code of worker $i$ with input $d$. A collection reads the
data and marks by individual destructive probes. Every deliberate
write and every probe, including one that finds zero, is followed by
notifications. The flag test itself swaps in zero.

```text
notify()
    for each j different from i
        Swap(flag[j], 1)
    if Swap(flag[i], 0) = 1 then restart the outer loop

repeat
    for each position x of the data and marks
        u[x] ← Swap(x, 0)
        if u[x] = 1 then Swap(x, 1)
        notify()
    if Swap(flag[i], 0) = 1 then continue

    g ← number of marks set in u
    if g > 3n or the data in u equals W[d] then
        if g = 6n+1 then
            return the proposal within distance 3n of the data in u
        Swap(a missing mark, 1)
    else if g > 0 then
        Swap(a set mark, 0)
    else
        x ← a data position differing from W[d]
        Swap(x, W[d][x])
    notify()
```

All selections are fixed functions in [Program.lean](Program.lean).
The decoder has a default for arbitrary local states. The proof
shows that on a reachable return a unique word is in range.

## Why a clean collection is accurate

Call a position logically one if it is physically one or some process
is about to restore a one there. [Shadow.lean](Shadow.lean) proves
that even interrupted probes preserve the logical word. A deliberate
write either updates its logical target or has no effect. In
particular, clearing a bit while another process owes a restoration
need not clear the logical bit.

If the reader's flag is clear, charge each error among its collected
positions to a process that still owes it a notification about that
position. A zero observed while a logical one is hidden can be
charged to a process about to restore that one. A subsequent change
can be charged to the process that makes it. A process must send
the notification before moving to another position, and doing so
dirties the scan. Thus there are at most $n$ errors at a clean test.
See [Debt.lean](Debt.lean) and [Accuracy.lean](Accuracy.lean).

## Why a decision is valid and persists

Use the logical word, writing $D$ for its data and $g$ for its mark
count. Write $e,r,c$ for the numbers of workers poised for a data
write, a mark raise and a mark clear, respectively. They are each
at most $n$. Protect a proposal $v$ by the inequality

$$
\operatorname{dist}(D,W_v)+e\le 2n.
$$

While $g>n$, a clean scan cannot see zero marks. No new data write
can be planned. A delayed data write changes the distance by at most
one and spends a unit of $e$. Thus protection persists across each
such step.

Maintain the following alternative throughout the execution.

* $g+r\le 2n$, or
* a participating process has a protected proposal.

When $g\le n$, the first inequality holds, and an existing delayed
raise cannot increase its left side. Planning a new raise requires
either an observation of more than $3n$ marks, implying $g>2n$, or
a scan matching the worker's own word. In the first case a protected
proposal already exists. In the second the worker's own proposal is
within distance $n$ and $e\le n$. This gives the induction in
[Limits.lean](Limits.lean) and [Confidence.lean](Confidence.lean).

At a return $g\ge5n+1$. The protected proposal lies within distance
$3n$ of the observation, so it is precisely the decoded value. Also
$g>4n+c$. This last inequality persists because a clean scan must
see more than $3n$ marks and cannot plan a clear. An old clear
spends its charge. Thus protection persists forever. Two protected
words would violate the code distance. See [Safety.lean](Safety.lean).

## Why a solo process finishes

In isolation a fresh scan restores each physical bit it probes.
No other process dirties the reader's flag. In the helping regime
every step that acts on a clean collection sets one missing mark
and preserves the helping condition. Outside this regime each
action clears a mark or brings the data closer to the worker's
own word. This gives a decreasing measure in [Descent.lean](Descent.lean).
[Progress.lean](Progress.lean) treats an interrupted attempt, including
an outstanding restoration or an obsolete write, before invoking
fresh-scan progress.

## Lower bound

The [swap-only coding argument](../SwapCodes/README.md) supplies
$q+1$ binary words separated by at least $n-1$. They are distinct,
so $q+1\le2^b$. Restricting to three words gives the other inequality,
since each bit separates at most two of their three pairs.
