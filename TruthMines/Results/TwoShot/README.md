# A single-instance test for two-shot consensus

Fix a finite set of at least two processes. Allow atomic snapshots and
blind writes, plus one append-and-return log for each excluded process.
Each such log is shared by the remaining processes. For **any collection**
of total deterministic object types, the following are equivalent.

1. Some bank of instances from the collection solves wait-free binary
   consensus with these helpers, with at most two calls per process per
   instance.
2. Some type in the collection passes the single-object test below.
3. One instance of one type in the collection solves the same problem,
   with the same helpers and the same two-call bound.

The main Lean statements are [`criterion`, `single_iff` and
`robustness`](Solution.lean). In particular the necessary condition also
applies to protocols using just the bank and registers. State, operation
and return sets can be infinite. Instances can be initialized freely.

## Which problem this advances

[Nguyen and Sutra, PODC 2025, pp. 477–479, 486](https://hal.science/hal-05472541/document)
ask about robustness of the deterministic consensus hierarchy and
characterize deterministic two-shot types for **two processes**. Their
model permits process-specific operation restrictions. We take all
operations available to everyone, and handle arbitrary finite process
counts **relative to proper-subset helpers**. At two processes each
helper is private. At three and above the helpers can be powerful.
The statement keeps the two-shot bound on the actual processes in both
directions. It leaves open elimination of the helpers under this bound.

[Herlihy and Ruppert, Theorems 3.2–3.5](https://cs.brown.edu/~mph/HerlihyRu00/focs.pdf)
cover deterministic one-shot types for arbitrary process counts.
[Ruppert](https://www.eecs.yorku.ca/~eruppert/papers/dcn.pdf) treats
readable and read-modify-write types. Here a second call can be chosen
adaptively, change the object, and return only partial information.
The graph argument builds on the stopped execution in Nguyen and Sutra's
two-process necessity proof. An extra problem for more processes is how
to handle many different proper prefixes of released replies, including
executions where some processes see complete data and others do not.

For context, [Jayanti, §5](https://courses.csail.mit.edu/6.852/03/papers/p592-jayanti.pdf#page=21)
reports general robustness claims in the 1994 extended abstracts of
[Borowsky, Gafni and Afek](https://courses.csail.mit.edu/6.852/03/papers/p363-borowsky.pdf)
and [Peterson, Bazzi and Neiger](https://courses.csail.mit.edu/6.852/03/papers/p344-peterson.pdf).
Later accounts, including Nguyen and Sutra, treat general deterministic
robustness as unresolved. We use neither claim. The ordering and election
construction is related to the latter abstract's simulation. The test
here only schedules two actions per process, with explicit prerequisites
for the second actions. It gives no process an oracle for the order in
which the other processes observed the object.

[Chandra, Hadzilacos, Jayanti and Toueg, Lemma 5.1 and Theorem 5.2](https://courses.csail.mit.edu/6.852/08/papers/CHJT.pdf#page=17)
eliminate smaller consensus objects with unrestricted access to the
remaining types. One physical process can simulate two virtual processes
in their reduction. Applying this reduction directly would lose control
of the per-process quota. The theorems here make no use of that reduction
and make no assertion about unrestricted general robustness.

## Model

[`TruthMines/Core/Distributed/SharedMemory.lean`](../../Core/Distributed/SharedMemory.lean)
defines the shared-memory objects, decision trees, and configuration steps,
which [`Machine`](Machine.lean) and [`Consensus`](Consensus.lean) re-export
and specialize with two-shot quota and consensus predicates. A process starts
with its identity and its own input bit.
Its deterministic decision tree branches only on local responses.
One step selects one process and executes its next atomic instruction.
Stopping a process models delay or crash. Agreement and validity hold
for every finite schedule. Validity requires a decision to be an input
bit. In the construction a member of the winning team has already
published the selected proposal before the first object action.

Wait-freedom is expressed by a uniform bound on local steps.
The bound and the quota apply even on unused branches. For deterministic
protocols on finitely many processes with binary inputs this is natural.
Ignoring steps by finished processes, a tree of actual schedules has finite
branching. An infinite branch would schedule some unfinished process
infinitely often. Thus wait-freedom gives a finite bound by König's lemma,
and unreachable local branches may be pruned. This observation explains
the convention. The Lean proof uses the explicit bound throughout.

A helper skips actions by its excluded process and returns an empty log
to it. Other callers append their own identity and a message, receiving
the entire previous log. Tags multiplex channels. Helpers and register
accesses are free of the quota but count toward the step bound. Registers
are one array with atomic reads of the whole array and single-slot writes.
The construction uses single-writer slots. Although the array and message
types in [`Wires`](Wires.lean) have room for arbitrary data, any one
bounded protocol from a fixed initialization has finitely many reachable
calls and responses, by the same finite branching argument.

## The test

See [`Statement`](Statement.lean). Choose an initial state, a first operation for
each process and two nonempty teams. The first operation executed on the
instance determines the winning team. A rule maps an ordered list of
processes and their first replies to second operations (possibly passes).
It must preserve choices already made on a prefix. In particular those
entries cannot depend on unlisted replies.

* For every repetition-free list and announced first replies, consider
  physical histories. All listed processes have done their first action
  and got the announced response. Unlisted first actions may also have
  occurred. Only listed processes can have taken a second action. Before
  doing so they require the first actions of all their predecessors on
  the list. The order of physical first actions is otherwise unrestricted.
  For each process that has taken a second action, its own second reply
  must uniquely determine the winning team given this information.
  This is the `early` test.
* For a fixed complete tuple of first replies, call a vector of second
  operations good if it satisfies this distinguishability condition when
  **all** first actions precede **all** second actions. Join two good vectors
  if they agree at any one coordinate. The rule's outputs on all complete
  lists must be in a single connected component. Intermediate vertices
  need not be outputs of the rule. This is the `along` test.

For finite types this is a finite combinatorial criterion. Only the entries
on repetition-free lists matter, so unlisted outputs and values on other
lists can be filled arbitrarily. Physical histories have length at most
twice the process count. Connectivity is ordinary finite graph reachability.
The formal statement uses propositions and classical choice. It does not
include an executable decision procedure.

## Proof map

**Necessity.** [`Valence`](Valence.lean) and [`Location`](Location.lean)
find a critical state with every process poised on one bank instance.
A helper cannot serve here because its excluded process would also have
to be poised to change it. [`Pause`](Pause.lean) through
[`Blocks`](Blocks.lean) simulate the remaining memory on hypothetical
first replies and stop each process before its second action on that
instance, or on termination. A serial release of first replies gives a
prefix-stable rule. [`Replay`](Replay.lean) interleaves this background
schedule with any compatible history. The observer can finish without
using the instance again. This proves distinguishability.
If the complete choices are disconnected, [`Obstruction`](Obstruction.lean)
labels each local query by component membership. Completing a schedule
proves agreement of these labels. Two serial orders witness bivalence.
The shorter computation therefore has another critical state. Induction
on the depth bound yields a passing instance.

**Construction.** [`Tape`](Tape.lean) through [`Round`](Round.lean)
relate local program phases to one shared schedule. Each team first
selects a proposal via a helper excluding a member of the other team.
For each candidate leader, the remaining processes log their arrivals
after publishing their first replies. Prefix the leader to this order.
Each participant publishes its own prefixes. The election in
[`Leader`](Leader.lean) and [`Lockstep`](Lockstep.lean) preserves a
source that has already published. If any process finishes the election
before another starts it, all leaders agree.

A process seeing partial data can use the prefix through itself.
Those seeing complete data can reconstruct their leader's full order.
[`Route`](Route.lean) through [`Traverse`](Traverse.lean) reconcile
different complete orders along a walk of good vectors. For one edge
the shared coordinate needs no choice. A helper excluding that process
chooses the endpoint for the others. A publish-and-snapshot step ensures
the shorter walk returns the boundary vertex whenever the last edge
is taken. Unanimous inputs are preserved even with partial participation.
Only finitely many reply tuples arise from all first actions without
intervening second actions, as proved in [`Charts`](Charts.lean).

[`Interpolate`](Interpolate.lean) proves that either the entire vector is
good with complete prerequisites, or everyone uses one serial order.
Each process announces its second action and the set of replies seen
before taking it. Finally [`History`](History.lean) and
[`Decode`](Decode.lean) prove that the local final observation admits
the actual winner and rules out the other team. In the serial case
a prefix covering the announced actions suffices, even if additional
first replies are visible. [`Decide`](Decide.lean) and
[`Hierarchy`](Hierarchy.lean) recover the winning proposal and extend
arbitrary partial schedules to finished ones.
