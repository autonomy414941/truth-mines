# Two registers suffice for 2-obstruction-free 2-set agreement among three processes

[**`TruthMines.Results.TwoRegisters.counterexample`**](Solution.lean) (specified as `Claim.counterexample` in [Statement.lean](Statement.lean))
refutes the conjecture in §6 of
[Ellen, Gelashvili and Zhu, *Revisionist Simulations*, arXiv v5](https://arxiv.org/pdf/1711.02455v5).
The conjectured space requirement for one-shot $x$-obstruction-free
$k$-set agreement is $n-k+x$ registers. For $n=3$ and $k=x=2$ this
predicts three. **Two suffice**, even with the requirement that a
returned value was proposed by a process that has already taken a step.

The formula gives the known upper bound of
[Bouzid, Raynal and Sutra, §7](https://doi.org/10.4230/LIPIcs.OPODIS.2015.18).
The lower bound in Corollary 33 of *Revisionist Simulations* is
$\lfloor (n-x)/(k+1-x) \rfloor+1$, which gives two here. The new result
proved here is the upper bound of two for this instance. The construction
uses process names. It leaves the anonymous and repeated variants aside.
The [sharp lower bound for $x=1$](../../SetAgreement/README.md) is consistent
with the example.

Build with `lake build TruthMines.Results.TwoRegisters.Solution`.

## Specification

[Statement.lean](Statement.lean) fixes three names and two addresses. The initial
shared memory is independent of every input. An actor starts with its
name and its own proposal. It may read one address, blindly write one
address, or be in an absorbing return state. All transitions are
deterministic. Register payloads have unbounded size. The protocol works
for any nonempty proposal type and never compares proposals.

* `Protocol.Safe 2` covers every decision up to each finite time, under
  arbitrary schedules. There are at most two values. For each decision
  the witness for validity has already taken a step at the time of return.
* `Protocol.TwoFree` allows any finite prefix. If one name is absent from
  some point on, every process scheduled infinitely often returns.
  With three names this covers every suffix run by a set of size at most
  two. A process can start arbitrarily late or stop at any point.
* `Protocol.Bounded` also gives a finite bound from each reachable
  configuration, for each excluded name, on the **total** remaining
  steps of nonterminal processes while that name is absent.
  [Budget.lean](Budget.lean) proves this by finite branching. If no bound
  existed, one could keep choosing successors with unbounded length,
  giving an infinite path of actual steps by at most two processes.

The witness is `(algorithm D).compile`. The construction first uses
two-slot scans, then implements them by ordinary reads below.

## The protocol

The two slots A and B store triples of round number, writer and estimate.
Initially both rounds are zero. Each process starts in round 1 with its
own proposal. The three roles rotate with the round number.

| Round modulo 3 | P | Q | R |
| --- | --- | --- | --- |
| 1 | Green | Blue | Red |
| 2 | Blue | Red | Green |
| 0 | Red | Green | Blue |

In [Algorithm.lean](Algorithm.lean) a scan in round $r$ always checks
first for entries from later rounds. Seeing one ends the whole operation
immediately with that entry's estimate. Prefer A if both are later.

Each attempt makes two posts, each followed by a scan.

1. Post the current triple to A. Scan both slots and save the B entry.
2. Post the same triple to B. Scan both slots. If either entry is older
   than $r$, retry from step 1 with the same estimate.

Otherwise the second scan has two current entries. This is a **normal
exit** from the round. The only observations used for the exit are A
from the second scan and B saved from the first scan, ignoring B if old.

* Q keeps its estimate.
* P copies Q's estimate if it sees Q, otherwise it keeps its own.
* R copies either other process it sees, preferring A, otherwise it keeps
  its own.

P decides the resulting estimate if it did not see R. Everyone who has
not decided starts the next round with the resulting estimate.

## Why three different decisions are impossible

Suppose there were three. Let $d$ be the smallest **round number** of a
decision. For every $1 \le r \le d$, all three decisions descend from
normal exits of round $r$. Indeed, an early return in round $r$ copies
an estimate that was already above $r$. Tracing copies back in execution
time must eventually reach a normal exit. The same induction down to
the initial proposals proves validity. See [Origin.lean](Origin.lean).

A process exits any given round at most once. Thus all three processes
must exit each such round normally with three distinct estimates. Q
keeps its own, so P cannot see Q. Now P also keeps its own, so R cannot
see either other actor. In particular no scan in the round can see a later
tag. See [Round.lean](Round.lean).

The main issue is a delayed write from an older round. We show by
induction through round $d$ that **once both slots have tags at least
$r$, both stay at least $r$**. For $r=1$ this follows from the form of
the writes. For the induction step use the following two facts.

1. After any normal exit from $r$, an interval with no round-$r$ scan
   cannot contain round-$r$ posts to both slots. By stability at $r$,
   the remaining writers can no longer retry, so these would be posts
   in their final attempts. They must be distinct writers, since one
   writer would have to scan between its posts. The A writer will see
   the B writer in its first scan and the B writer will see the A writer
   in its last scan. Neither writer can replace the relevant entry in
   time, and seeing a later tag is impossible. Of any pair, at least
   one would copy the other or another eligible writer, contradicting
   the distinct exits. See [Stability.lean](Stability.lean) and
   [Block.lean](Block.lean).
2. Once both slots reach at least $r+1$, somebody has already exited
   $r$. If any round-$r$ scan remained, consider the first one. It
   would have to see both entries at exactly $r$. That requires posts
   to both slots in the intervening interval, just ruled out. Thus all
   three processes are past $r$ and the tags cannot fall below $r+1$.
   See [Overlap.lean](Overlap.lean).

Finally, at most one process can miss both others in its successful
attempt. Such a process sees its own A at the end, so no one overwrote
that A during the attempt. Two such attempts must therefore be disjoint.
After the earlier B post both tags are at least $r$, so the later
process must see a current B in its first scan. This B cannot be its
own. Any B post by it after the earlier B post would already have forced
its final scan without a retry. But R must miss both others, and a
deciding P must also miss both others. This rules out a decision in
round $d$. See [Silence.lean](Silence.lean) and [Safety.lean](Safety.lean).

## Progress and individual reads

An actor that runs forever without deciding reaches arbitrarily high
rounds. Induct on a common eventual lower bound for the rounds of posts.
An actor stuck at this bound would eventually post to both slots, after
which it could no longer retry. In high rounds when the actor plays P
it must see R to avoid deciding. Its predecessor in the cycle must then
also reach arbitrarily high rounds. Iteration requires all three actors
to keep running. See [Progress.lean](Progress.lean) and
[Rotation.lean](Rotation.lean).

[Collect.lean](Collect.lean) stamps each write with the writer and its
private write counter. A scan reads A, B, A and retries if the A stamps
differ. A matching stamp proves that A was unchanged at the B read.
The proof projects each physical schedule to the writes and the middle
reads of successful scans. The proof may look ahead to the next turn of
a process to determine whether its scan will succeed. Only the proof
uses this information. See [Stamp.lean](Stamp.lean),
[Projection.lean](Projection.lean) and [Linearize.lean](Linearize.lean).

Under the progress hypothesis the projection eventually has no steps.
Otherwise some process would be selected infinitely often in it, yet
the projection never selects a terminated process. In particular,
physical writes cease. A process that keeps taking steps must then
either return or complete another successful scan, contradicting the
absence of projected steps. [Refine.lean](Refine.lean) proves both
safety and progress for the ordinary-register implementation.
