# When can a deterministic set agreement object match its task?

[De Azevedo Piovezan, Hadzilacos and Toueg, OPODIS 2019, §7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol153-opodis2019/LIPIcs.OPODIS.2019.16/LIPIcs.OPODIS.2019.16.pdf#page=14)
conjecture that this is impossible for all $n>k>2$. They also ask about
$(3,2)$ with port-dependent replies. Here **equivalence is possible
on the entire diagonal $n=k+1$**. For three permitted decisions the
boundary is exact.

| Ports | Can a deterministic linearizable $(n,3)$ object be equivalent to the task? | Reason |
| --- | --- | --- |
| 4 | Yes | [`Claim.diagonal`](Statement.lean) (proved in [Solution.lean](Solution.lean) via [Diagonal.lean](Diagonal.lean)) gives an implementation from any task solution and registers. |
| 5 or more | No | [`FivePorts.five`](../../FivePorts/Five.lean) extracts $(3,2)$ agreement from every such object. |

The negative comparison uses the published
[Chaudhuri–Reiners partial order theorem](https://www.cs.toronto.edu/~samvas/teaching/2415/handouts/ChaudhuriReiners1996SAPartialOrder.pdf#page=8),
also [Zhu, Theorem 1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol361-opodis2025/LIPIcs.OPODIS.2025.4/LIPIcs.OPODIS.2025.4.pdf#page=3).
It requires a bound of at least three decisions on three processes when
given arbitrary solutions of $(n,3)$ with $n\ge5$. This use of an external
impossibility parallels Theorem 31 in the 2019 paper. Both protocol
theorems are checked in Lean. [The five-port proof](../../FivePorts/README.md)
explains the new obstruction between the diagonal and the
[earlier $n\ge2k$ range](../../AgreementExtraction/README.md).

For $k=2$ the positive case at three ports complements Theorem 31, which
rules out equivalence from four ports onwards. For $k\ge4$ we leave
$k+1<n<2k$ open.

## Specification and prior work

Use the [ported model](https://drops.dagstuhl.de/storage/00lipics/lipics-vol153-opodis2019/LIPIcs.OPODIS.2019.16/LIPIcs.OPODIS.2019.16.pdf#page=2).
Any process may propose at any port. A second operation at the same port
must wait for the first to return. There is no limit on reuse. A proposal
alphabet with at least $n$ values can encode the $n$ port indices.

Number the ports cyclically. The first call at $i$ stores its proposal
and returns the first proposal at $i+1$ if present, or its own otherwise.
Cache this reply forever at $i$. The last new port in a full sequential
order contributes no new answer. Earlier prefixes have at most $n-1$
first proposals. [Agreement.lean](Agreement.lean) proves validity and
the decision bound on every history. To solve the task with the object,
each process calls its own port once and adopts the reply. `OneCall`
checks all decisions and their participating sources in any such order.

[Chan, Hadzilacos and Toueg, DISC 2017, Algorithm 2 and Theorem 13](https://drops.dagstuhl.de/storage/00lipics/lipics-vol091-disc2017/LIPIcs.DISC.2017.12/LIPIcs.DISC.2017.12.pdf#page=8)
implement a nondeterministic linearizable set agreement object, including
the use of per-port reply caches. [Zhu, OPODIS 2025, Algorithms 3–4 and Lemma 22](https://drops.dagstuhl.de/storage/00lipics/lipics-vol361-opodis2025/LIPIcs.OPODIS.2025.4/LIPIcs.OPODIS.2025.4.pdf#page=14)
implements set-and-read-next from agreement and registers. Zhu’s
[Algorithm 3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol361-opodis2025/LIPIcs.OPODIS.2025.4/LIPIcs.OPODIS.2025.4.pdf#page=5)
already gives the one-shot task rule using that primitive. Together these
results give an indirect route to the positive answer. Execute Algorithm 3
on first calls, linearize them at set-and-read-next, and cache the result. The
first calls can use their ports as process identities in Zhu's algorithm.
We give a direct reduction with linear register overhead that dispenses
with the snapshots in those constructions. The five-port obstruction
requires a separate argument.

## Direct implementation

All bits start clear. Proposal slots and reply caches start empty. There
is one shared task instance, with its own separate memory. Each call
first reads its port's cache and returns immediately on a hit. For a miss
at $i$, execute the following [program](Program.lean).

1. Publish the proposal in $P_i$. Read the gate bit, then set it.
2. If the read saw a clear gate, run role $i$ of the task with input
   $i$. Set the award bit of the port returned. A task participant
   is elected if it sees its own award bit set on a subsequent read.
3. Walk all $n$ directed edges, starting at $i$. On edge $u\to v$,
   read $P_u$, then $P_v$. If the former was present and the latter
   absent, set the warning bit of $u$.
4. Read the warning bit of $i$. If elected or warned, keep the local
   proposal. Otherwise read and take $P_{i+1}$. Cache the answer and return.

The fixed program uses at most $3n+9$ ordinary register accesses,
including the initial cache check. This count follows by inspection.
Only a first call can enter the task and it does so at most once.
All operations outside the task have fixed finite bounds, so every
wait-free task solution gives a wait-free implementation.

## Why this order works

Call an edge **forward** when the tail keeps its input, **backward**
when it takes the successor's input. These are constraints on the order
of first calls, even if proposal values coincide.

* [Doorway.lean](Doorway.lean) proves the directions cannot all agree.
  The earliest award writer awards a participant who cannot have checked
  before the first award. There is at least one elected port. At most
  $n-1$ can be elected. If all edges were forward, some port would have
  to be warned. A warning implies the successor posted later and after
  the gate closed. So the successor also needs a warning. Continuing
  around the cycle would strictly increase publication times forever.
* [Propagation.lean](Propagation.lean) and [Paths.lean](Paths.lean)
  prove that the source of every directed path posts before the final
  warning check at its destination. On a forward path a late source
  would force a warning and an even later successor at every step.
  On a backward path follow the destination's walk in the opposite
  direction to the path. On passing a backward edge with its tail
  present, the walk is past the head's publication by the end of the
  edge. Either it saw the head, or it warned the tail too late to
  affect it. In the latter case the tail had already checked and
  must itself have seen the head on its first edge.
* [Keys.lean](Keys.lean) gives each port the earliest final check of
  a reachable port, including itself. Break ties by the number of
  ancestors and then by port. These keys respect every edge and fit
  inside the calls. [Serialization.lean](Serialization.lean) checks
  the table on the complete list of predecessors at each retained call.

## Execution model

[Statement.lean](Statement.lean) gives local read results and the
individual register equations. Any strictly increasing sequence of
instruction times at each port is allowed. Skipped instructions can be
padded by local steps. A task invocation runs between closing the gate
and awarding. The proof uses only validity on the participating ports
and the decision bound. It even allows an answer naming a role that
submits later. [Reads.lean](Reads.lean) proves that every such answer
vector admits register observations and that **all** observations
satisfying the equations give the replies used in the proof.

[Calls.lean](Calls.lean) allows arbitrarily many cache reads, including
infinite histories. The interval from the first proposal write to the
cache store lies inside the first invocation. A repeat is represented
by its cache read. Well-formedness gives exclusive ownership until the
store. An incomplete call that has done only an empty cache check can
be dropped.

For a finite prefix, complete any pending first calls that have posted,
then pad unused ports after all real first calls. Padding cannot be an
early participant if there was a real call and cannot change any real
read. Cut the serialization at the observation time. All completed calls
are retained and any extra retained calls have already started. This is
the completion convention of Definition 6. For an infinite execution
there are only finitely many first-call instructions outside the task,
and only finitely many task steps by wait-freedom and the finite number
of roles. After their last actual step one can insert the completions
and padding before the remaining cache reads. Those reads use only
already completed ports. The same proof applies with the entire time
axis as observation window. These scheduling and padding conventions
explain the representation of executions in the Lean theorem.
