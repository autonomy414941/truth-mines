# Wait-free exact FIFO queues in Common₂

For every fixed finite number $n \ge 2$ of named processes, an initially empty, unbounded FIFO queue has a deterministic wait-free linearizable implementation using only atomic read/write registers and test-and-set bits. Every process can enqueue and dequeue arbitrarily often. Items are finite binary strings. A dequeue on an empty queue returns a distinct empty indication.

- [Statement](Statement.lean) · [Solution](Solution.lean) · [Executable witness](Queue.lean) · [Standalone paper](../../../papers/common-two-queue/main.tex) · [Check against the TCS500 specification](../../../papers/common-two-queue/external-check.md)
- [Problem TCS-3416](https://vaclavrozhon.github.io/TCS500/index.html#TCS-3416) · [Published Lean declaration](https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/Shared.lean#L77)

[David, Conjecture 1.2](https://www.cs.toronto.edu/~matei/docs/msc-thesis.pdf#page=8) records Li's conjecture that no such implementation exists for $n>2$ when each process may play both roles. [Afek, Gafni and Morrison](https://www.cs.tau.ac.il/~mad/publications/podc06.pdf) solved the stack problem. [Eisenstat](https://arxiv.org/abs/0805.0444) gave a queue for two enqueuers and any number of dequeuers. The construction here removes the role restrictions and answers the question in [Attiya, Castañeda and Hendler, p. 31:2](https://doi.org/10.4230/LIPIcs.OPODIS.2015.31).

The result concerns ordinary linearizability. It allows the order of overlapping enqueues to depend on later events. [Strong linearizability](https://arxiv.org/abs/2506.18401) requires a consistent choice across extensions of histories. The algorithm also uses unbounded space over time, including registers whose finite values may grow. It gives no uniform bound on the cost of calls over all histories.

## What Lean proves

In namespace `TruthMines.Results.CommonTwoQueue` the claim in [Statement.lean](Statement.lean) proved by `waitFreeExactFIFO` in [Solution.lean](Solution.lean) is

```lean
theorem waitFreeExactFIFO (n : ℕ) (hn : 2 ≤ n) :
    ∃ d : Driver n (RAM.Op ℕ ℕ Bits) (Bits × Bool),
      Effective.ActionRule d ∧ Correct RAM.hardware d ∧ Nonempty (Controller d)
```

The witness is `Queue.binary n`. Its three properties have the following meanings.

- [Effective.ActionRule](Statement.lean) requires a primitive recursive next action on standard Mathlib encodings. The inputs are the process name and local invocation count, request and local transcript of replies in the current call. This holds even on arbitrary finite transcripts.
- [Correct](Statement.lean) quantifies over **every** [schedule](Statement.lean). An idle process can accept either request. A tick of a busy process makes one memory access or returns a response. Invocations on busy processes, ticks of idle processes and pauses have no effect. [RAM.hardware](Statement.lean) provides two independent banks at natural-number addresses. Registers initially hold `[]` and support only read and write. A test returns the old Boolean and sets its bit to true. All bits start false.
- [Controller](Statement.lean) realizes the driver using just one private bit string and a [finite instruction table](Statement.lean). It receives the process identity in the initial string. Its next action specifies the new continuation string. The running code only receives the string. The simulation invariant is used only in the proof.

Correctness includes both safety and progress.

- For **every finite horizon**, [Covers and Linearizable](Statement.lean) retain exactly the accepted invocations and all actual responses. The proof supplies responses to all pending invocations, an allowed completion. [Linear and FIFO](Statement.lean) require a list with no repeated jobs, covering precisely that set, respecting process order and response-before-invocation, and following the three legal list transitions from the empty list. Equal payloads have distinct occurrences. `.item []` and `.empty` are different responses.
- [WaitFree](Statement.lean) requires every started call whose process gets infinitely many ticks to return after finitely many of them. The other processes may stop permanently. [Extension](Extension.lean) uses this result to construct a finite continuation with all pending invocations complete and no new invocations. That continuation witnesses safety of the prefix. Progress in the actual schedule is proved independently.

The [optional appendix](../../../papers/common-two-queue/external-check.md) also proves `CommonTwoCheck.solves : AtlasA.Shared.TCS3416`, checking the Turing machine, private word, timestamps, responses and schedules against the external model. The repository proof builds independently of that check.

## How the algorithm works

A single log operation appends a fresh record and returns the *unordered set* of preceding records. Every log call is implemented by individual reads, writes and tests. The proof works in one serialization of the log operations of a completed execution.

1. An enqueue logs an occurrence, then certifies the prefix of occurrences through its own. It labels the certificate with the number of earlier dequeue attempts at its first step.
2. Each dequeue attempt enrolls, learning its index $i$ and the current set of occurrences $U$. It computes a score $g$ and later posts the bid $[g,|U|)$ together with a certificate for $U$ at $i$.
3. Replay posted bids in enrollment order. Each takes the least free integer in its interval if one is available. The posting caller gets the unique **newly occupied** integer. This can be outside its own interval. If the set is unchanged, retry up to the bound below.
4. A successful caller starts with all occurrences consistent with its number in every visible certified prefix. It advertises its pool before competing for an occurrence. On losing it can add the other pools offered for that occurrence and try a fresh target. These advertisements, tests and scans are themselves log operations.

Two details explain why these rules work.

**When a dequeue can return empty.** A certificate of size $a$ at index $i$ supplies at least $a$ items at every enrollment $j\ge i$. Let $L$ be the largest certified size. Compute the score $G$ from zero by scanning all enrollments, increasing by one whenever below the largest applicable size. An attempt takes $g$ to be $G$ just before it enrolls. For the occupied set $S$ and number $W$ of unposted enrollments, the proof gives

$$
S\subseteq [0,G),\qquad 0\le |S|+W-G\le W.
$$

While no enrollment sees $G=L$, the middle quantity never increases, and every failed post decreases it. A caller that fails $1+W$ times, using the initial $W$, therefore spans a cut at which the queue is empty.

**How a dequeue finds its item.** Each increase of $L$ activates a batch of overlapping enqueues. A caller awarded number $r$ sees both boundary prefixes of the batch containing position $r$. Its pool contains the original occurrence at $r$ and stays inside that batch. The caller need never identify that representative. After failing on $k$ targets it has its own representative and those of the $k$ distinct winners, so it has a fresh target. The resulting injection extends to a permutation within each batch. Place enqueues when $L$ increases, successful dequeues when $G$ increases and empty dequeues at their witnessed cuts. After each step the queue is exactly the segment $[G,L)$ in that permutation.

## Proof map

| Argument | Starting points |
| --- | --- |
| Client, names and observations | [Client](Client.lean), [Records](Records.lean), [Projection](Projection.lean), [QueueOrigin](QueueOrigin.lean) |
| The two replays, insertion and bounds | [Parking](Parking.lean), [Score](Score.lean), [Ledger](Ledger.lean), [Capacity](Capacity.lean) |
| Location of grants and witnesses for empty returns | [Witness](Witness.lean), [Awards](Awards.lean), [Absence](Absence.lean) |
| Actual positions and certified batch boundaries | [Supply](Supply.lean), [Views](Views.lean), [Crossings](Crossings.lean), [Batches](Batches.lean) |
| Candidate pools, hidden representatives and the joint simulation | [Allocation](Allocation.lean), [Claims](Claims.lean), [Probe](Probe.lean), [Matching](Matching.lean) |
| Within-batch permutation and the legal FIFO list | [Permutation](Permutation.lean), [Blocks](Blocks.lean), [Completed](Completed.lean) |
| Log implementation, helped collects and single participation | [Log](Log.lean), [News](News.lean), [Snapshot](Snapshot.lean), [Single](Single.lean) |
| Contests, order across levels and substitution into the client | [Roster](Roster.lean), [Serialize](Serialize.lean), [LinearLog](LinearLog.lean), [Substitution](Substitution.lean) |
| Arbitrary interleavings, progress and completion | [Freedom](Freedom.lean), [Extension](Extension.lean), [Replay](Replay.lean), [Criterion](Criterion.lean), [Implementation](Implementation.lean) |
| Actual words and numeric addresses | [Codec](Codec.lean), [Pack](Pack.lean), [Wire](Wire.lean), [Transfer](Transfer.lean) |
| Effective local code and finite control | [Routine](Effective/Routine.lean), [Inline](Effective/Inline.lean), [Driver](Effective/Driver.lean), [Controller](Effective/Controller.lean), [Control](Counter/Control.lean) |

## Build and run

From the repository root, build the theorem and audit all its modules.

```sh
lake build TruthMines.Results.CommonTwoQueue.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled \
  TruthMines/Results/CommonTwoQueue/*.lean TruthMines/Results/CommonTwoQueue/*/*.lean
```

To execute the two-process example in the paper, save this block as `.lake/QueueExample.lean` and run `lake env lean -DautoImplicit=false .lake/QueueExample.lean`. The example uses the hardware and scheduler from the proof. The counts in `ticks` select specific interleavings. They are particular to this implementation.

```lean
import TruthMines.Results.CommonTwoQueue.Solution
import TruthMines.Results.CommonTwoQueue.Queue

open TruthMines.Results.CommonTwoQueue

#print axioms waitFreeExactFIFO

def ticks (p : Fin 2) (k : ℕ) := List.replicate k (Command.tick p)

def race (p q : Fin 2) : List (Fin 2 × Answer) := Id.run do
  let schedule :=
    [.invoke 0 (.enqueue [true,false,false])] ++ ticks 0 20 ++
    [.invoke 1 (.enqueue [])] ++ ticks 1 41 ++
    [.invoke 1 .dequeue] ++ ticks 1 60 ++ ticks 0 21 ++
    [.invoke 0 .dequeue] ++ ticks 0 60 ++
    ticks p 21 ++ ticks q 121 ++ [.invoke 1 .dequeue] ++ ticks 1 41
  let mut s : TruthMines.Results.CommonTwoQueue.System 2 RawReply RawMemory :=
    .initial RAM.hardware
  let mut out := []
  for cmd in schedule do
    let e := s.issue RAM.hardware (Queue.binary 2) cmd
    s := s.respond RAM.hardware e
    if let .finish j y := e then out := (j.1, y) :: out
  return out.reverse

#eval race 1 0
#eval race 0 1
```

Process 0 puts the three-bit word and pauses. Process 1 puts the empty string, finishes its enqueue, then receives removal number 0. Process 0 finishes its enqueue and receives number 1. Both advertise for the empty string and pause just before their tests. The schedules differ only in which of the two runs first from that point.

| Calls in return order | `race 1 0` | `race 0 1` |
| --- | --- | --- |
| Two enqueue responses | `(1, ack)`, `(0, ack)` | `(1, ack)`, `(0, ack)` |
| First dequeue to return | `(1, item [])` | `(0, item [])` |
| Second dequeue to return | `(0, item [true, false, false])` | `(1, item [true, false, false])` |
| Last dequeue | `(1, empty)` | `(1, empty)` |

In the first run, number 1 initially has only the empty string as a candidate. The advertisement from number 0 lets it recover the other item after losing its first test. The axiom report for `waitFreeExactFIFO` lists only `propext`, `Classical.choice` and `Quot.sound`.
