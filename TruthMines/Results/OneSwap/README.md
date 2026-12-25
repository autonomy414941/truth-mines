# Four processes can solve 2-set agreement with one swap object

[`Claim.counterexample`](Statement.lean) (proved as `TruthMines.Results.OneSwap.counterexample` in [Solution.lean](Solution.lean)) gives a
deterministic obstruction-free protocol with three-step solo progress.
For $n=4$ and $k=2$ it uses **one** swap object, refuting the conjectured
lower bound $n-k=2$.

Sean Ovens states the conjecture in
[DISC 2023, §5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol281-disc2023/LIPIcs.DISC.2023.46/LIPIcs.DISC.2023.46.pdf#page=5)
and [*The Space Complexity of Consensus from Swap*, §6](https://arxiv.org/pdf/2305.06507v2).
The latter paper gives an $n-k$ upper bound and a
$\lceil n/k\rceil-1$ lower bound (Theorem 10). These give two and one
respectively for this instance. This proof closes that gap by construction.
It leaves the general space complexity open.

Build with `lake build TruthMines.Results.OneSwap.Solution`.

## Model and algorithm

In [Model.lean](Model.lean), the only shared state is one natural number.
Each step of a process that has not returned replaces that number with
a function of its own state and name, then uses the old number to update
its private state. There is no separate read. Inputs are arbitrary natural
numbers, so they can in particular be restricted to the three values of
the $(k+1)$-valued task. Start times, speeds and crashes are arbitrary.

[Algorithm.lean](Algorithm.lean) uses a pairing function to encode a rank,
an estimate and a sender in the shared number. The slot initially has
rank zero and no sender. Process $i$ starts with rank one, its own proposal
as its estimate, and a false flag.

```text
repeat
    (s, w, sender) ← Swap(rank, estimate, i)
    if s ≥ rank then estimate ← w
    rank ← max(rank, s) + 1
    if flag and sender = i then return estimate
    flag ← (sender = i)
```

The equality case matters. If the private rank and the old slot rank
tie, the process copies the slot. The flag records whether the previous
swap returned the process's own message. Thus three uninterrupted swaps
suffice to return from any reachable state. The initial dummy cannot be
adopted. Every decision is the input of a process that has already
taken a step. See [Basics.lean](Basics.lean).

## Tracing three hypothetical decisions

At any prefix select three of the five positions (four private states
and one slot) that have pairwise distinct estimates. The initial dummy
slot is ineligible. Call the selected positions **marked**. A mark in
a process that has returned is finished. We track the ranks of the
other marks and of the two unmarked positions.

The induction in [Invariant.lean](Invariant.lean) proves a rank condition
for **every** such selection. To take a step, pull the selection back
through the swap and use the condition before it. If the private rank
$u$ is at most the slot rank $s$, the estimates exchange positions, so
exchange the marks. If $u>s$, both new estimates are the old private
estimate. At most one can be marked. Pull that mark back to the private
position. See [Marking.lean](Marking.lean) and [Transfer.lean](Transfer.lean).

For a marked process that has just returned, pull the selection back
through its last **three** swaps together. The sender checks imply that
nothing else swapped between them. The first swap selects the estimate
of the larger rank (slot wins ties) and gives it private rank
$h+1$ for $h=\max(u,s)$. The second and third keep that estimate.
Thus the decision and the final slot agree in value, so the slot is
unmarked. Its rank is $h+2$. Pull the finished mark back to the winner
of the first swap. This argument groups steps only in the proof.
[Reach.lean](Reach.lean) recovers them from individual swaps.

## Rank condition

Write $s$ for the slot rank. When the slot is unmarked, write $r$ for
the rank of the other unmarked position. The following cases, with
private marked ranks listed in increasing order, are the unmarked-slot
part of [Ranks.lean](Ranks.lean).

| Unfinished marks | Condition |
| --- | --- |
| $x\le y\le z$ | $y\le\min(r,s+1)$ and $z\le\max(r,s+1)$ |
| $x\le y$ | Either $x<r$ and ($x\le s$ or $x=y$), or $x=y=r<s$ |
| $x$ | $x\le s$ and $x<r$ |

Initially the first row holds with all four private ranks equal to one.
The last row explains the obstruction to a third distinct decision.
The private mark cannot beat the slot. If it moves into the slot,
both unmarked ranks will strictly exceed it.

When the slot is marked, let the two unmarked private ranks be $r\le t$.
If $s<r$, the mark is blocked. To preserve it on any further swap,
a private rank at most $s$ has to take it, so the slot stays marked,
its rank cannot increase, and neither unmarked position can take it.
Otherwise require $r\le s<t$ and one of the following.

* With two more live private marks $x\le y$, require $y\le t$,
  $x\le r+1$, and $y\le r$ if $s>r$.
* With one more live private mark $x$, require $x<r$ or
  ($s=r$, $x\le r+1$ and $r+1<t$).

[Select.lean](Select.lean) isolates the swapping process in these
conditions. [Moves.lean](Moves.lean) proves the inequalities after every
transfer and each of the two ways to finish a mark. In particular, in
the second marked-slot case a return leaves a private mark strictly
below $t$ and at most $s+2$, exactly what the last row needs.

There is no case with all three marks finished. If three distinct
decisions ever occurred, their absorbing private states would give
just such a selection. [Safety.lean](Safety.lean) applies this argument
to all decisions made anywhere in a finite prefix.
