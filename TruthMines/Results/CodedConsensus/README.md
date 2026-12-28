# Linear shared space for n-valued consensus using binary registers

[**`TruthMines.Results.CodedConsensus.linear`**](Linear.lean) proves that for
every positive $n$, at most $26n$ ordinary binary read/write registers
suffice for deterministic obstruction-free consensus among $n$ named
processes with $n$ possible input values.

[Ovens, *The Space Complexity of Consensus from Swap*, §6, p. 23](https://arxiv.org/pdf/2305.06507v2#page=23)
asks for the optimal space complexity of this task using binary
historyless objects. The upper bound reported there is
$O(n\log n)$, attributed to
[Ellen, Gelashvili, Shavit and Zhu](https://doi.org/10.1007/s00446-019-00361-3).
For example, agreeing on successive bits of the outcome can use a
separate linear-space binary consensus instance per bit. Here one
shared array encodes the whole outcome.

This gives order $\Theta(n)$ both for binary registers and for binary
historyless objects. The lower bounds are $n$ registers
([Ellen, Gelashvili and Zhu](https://doi.org/10.1137/20M1322923))
and $n-2$ binary historyless objects (Ovens, Corollary 19).
Restrict the inputs to two values to apply these bounds. Registers
are themselves historyless. The Lean result here is the upper bound.
It leaves the optimal constant open.

Build with `lake build TruthMines.Results.CodedConsensus.Linear`.

## Model

In [Model.lean](Model.lean), every process retains its own proposal
and its name. The shared bits start at zero. Each step reads one bit,
blindly writes one bit, or stutters after a return. A finite list of
process names specifies the entire execution. Every pair of returns
in it agrees, including returns at earlier prefixes. At the moment of
return, some process that has already taken a step must own the
proposal. Each process can finish alone after any finite prefix.
No fairness or bound on relative speeds is assumed.

## Code and algorithm

Choose the smallest power of two $L=2^m>12n$, so $L\le 24n$. Assign
distinct subsets of $\{1,\ldots,m\}$ to the $n$ proposals. For a proposal
$v$ assigned subset $S_v$, the bit of $W_v$ indexed by $T$ is the parity
of $|S_v\cap T|$. Toggling a coordinate in the symmetric difference
of two assigned subsets interchanges positions of agreement and
disagreement. Thus the words have distance $L/2>6n$. A buffer can
lie within distance $3n$ of at most one word. See
[Walsh.lean](Walsh.lean) and [Distance.lean](Distance.lean).

The shared bits are $L$ data positions, $n$ presence flags indexed
by proposal, and $n$ notification flags indexed by process. The
following is the code of process $i$ with input $d$. Every loop over
an array performs individual bit operations.

```text
present[d] ← true
repeat
    dirty[i] ← false
    for each x in the data array
        u[x] ← data[x]
    if dirty[i] then continue

    v ← the unique proposal within distance 3n of u, or d if none
    if not present[v] then v ← d
    if u = W[v] then
        if not dirty[i] then return v
    else
        x ← a position where u differs from W[v]
        data[x] ← W[v][x]
        for each process j
            dirty[j] ← true
```

All finite choices, including the scan order and the selection of a
mismatching position, are fixed functions in [Algorithm.lean](Algorithm.lean).
[Encoding.lean](Encoding.lean) checks the correspondence between the
three arrays used in the proof and operations on individual registers.

## Why a clean test bounds the error

Fix a reader $i$. A writer owes $i$ a notification if it is in the
notification loop and $i$ is still on its list. While the flag of
$i$ is clear, the number of discrepancies on coordinates already
collected is bounded by the number of writers owing it a notification.

* Clearing starts a new scan with no collected positions. The next
  read agrees with the current bit.
* A data write introduces at most one discrepancy. The writer now
  owes $i$ a notification. It cannot already have owed one at the
  time of this write.
* Removing $i$ from a writer's list raises the flag. Only the reader
  can clear it again, at the beginning of a new scan.

The bound applies at both flag tests. In particular a clean test
implies at most $n$ discrepancies, even if the buffer as a whole
never appeared in the array. See [Observation.lean](Observation.lean)
and [Clean.lean](Clean.lean).

## Why a decision survives delayed writes

Suppose a process returns $v$. Its confirmation read found a clear
flag, and its buffer equals $W_v$. The true array therefore differs
from $W_v$ in at most $n$ positions. Also $v$ was announced, since the
presence flags are permanent and even a fallback uses an announced
input. See [Validity.lean](Validity.lean).

Charge a process one unit if it has passed the first flag test and is
about to consult the presence flag for a different decoded proposal,
or if it is about to write for a different proposal. Maintain

$$
\operatorname{dist}(\text{data}, W_v) + \#\text{charged processes} \le 2n.
$$

This holds initially since there are just $n$ processes. A new
successful first test finds a buffer at distance at most $n+2n=3n$
from $W_v$, so it decodes to $v$. The presence flag for $v$ stays
true. No new charge arises. A write for $v$ cannot increase the
distance. Any other write increases it by at most one and spends its
writer's charge, as that process enters the notification loop.

Every return establishes this inequality for its own word and
preserves the earlier ones. Two different words cannot both be
within distance $2n$ of the array. See [Lock.lean](Lock.lean) and
[Safety.lean](Safety.lean).

## Why a solo process finishes

After any interrupted round the process either returns or gets a
fresh scan. For each fresh round measure the distance to the word
it selects. A zero distance ends the solo run. Otherwise one repair
decreases the distance to that word. If the repaired array is now
within $3n$ of it, the selection stays the same, including in the
fallback case. If the selection changes, the old distance had to
exceed $3n$ and the new selection is within $3n$. Thus the measure
strictly decreases on every nonterminal round. See
[Descent.lean](Descent.lean), [Solo.lean](Solo.lean) and
[Progress.lean](Progress.lean).
