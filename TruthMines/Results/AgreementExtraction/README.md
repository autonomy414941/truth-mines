# Extracting a smaller set agreement task from a deterministic object

Let a deterministic linearizable set agreement object have $n$ ports, at least
$n$ possible proposals and at most $k$ distinct responses per execution.
[`Claim.smaller`](Statement.lean) (proved as `TruthMines.Results.AgreementExtraction.smaller` in [Solution.lean](Solution.lean)) proves that for
every $1\le j<k$,

$$
n \ge (j+1)2^{k-j} \quad\Longrightarrow\quad
\text{one initialized instance and registers solve wait-free }
(j+1,j)\text{-set agreement}.
$$

The algorithm needs at most $k-j$ initialization calls. Each process makes
at most one call during the protocol. Different callers use different
ports. The task inputs can come from an arbitrary alphabet.

## Consequences for equivalence

[De Azevedo Piovezan, Hadzilacos and Toueg, OPODIS 2019, §7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol153-opodis2019/LIPIcs.OPODIS.2019.16/LIPIcs.OPODIS.2019.16.pdf#page=14)
conjecture that for $n>k>2$ no deterministic linearizable $(n,k)$-set
agreement object is equivalent to the corresponding task. Their Theorem 29
and Corollary 30 give two-process consensus when $k=2$ and $n\ge4$.
Their result at $(3,2)$ requires port-oblivious behavior.

* Set $j=k-1$. For **every** $k\ge2$ and $n\ge2k$, each such object
  solves $(k,k-1)$-set agreement.
* Set $j=1$. For $k\ge2$ and $n\ge2^k$, every such object solves
  two-process consensus.

The comparison uses the published
[Chaudhuri–Reiners partial order theorem](https://www.cs.toronto.edu/~samvas/teaching/2415/handouts/ChaudhuriReiners1996SAPartialOrder.pdf#page=8),
also [stated in task form by Zhu, Theorem 1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol361-opodis2025/LIPIcs.OPODIS.2025.4/LIPIcs.OPODIS.2025.4.pdf#page=3).
On $j+1\le k$ processes the minimum decision bound achievable from
arbitrary solutions to $(n,k)$-set agreement and registers is $j+1$.
Thus the object does something the task cannot do, while it also solves
its own task by one call per process. The Lean result is the positive
protocol theorem. The comparison invokes that published impossibility
in the same way as Theorem 31 in the 2019 paper. We do not claim that
$(j+1,j)$ **alone** can implement $(n,k)$, or settle the range $k<n<2k$.

## Model

[Statement.lean](Statement.lean) (building on [LinearizableObjects.lean](../../Core/Distributed/LinearizableObjects.lean)) uses Definitions 1, 5 and 6 of the 2019 paper.
The reply is a function of the port, the proposal and the whole finite
history of earlier calls. Earlier replies are determined by those calls.
Every proposal at every port has a reply after every prefix. The table
must respect validity and the bound on distinct replies across **all**
histories, including those with repeated ports. The proof makes no
symmetry assumption on ports or proposals.

As in Definition 8, initialization means executing a finite sequential
history. The protocol is a [state machine](../../Core/Distributed/WaitFreeSystems.lean)
over the atomic sequential specification. Linearizability permits this
ordering for overlapping calls. In a finite prefix we may include a pending
call at its linearization point and postpone that process's next step.
[Ports.lean](Ports.lean) proves well-formedness even across different
executions. [Progress.lean](Progress.lean) rules out log calls, proves
that reads use individual locations, and verifies wait-freedom on
infinite schedules. Safety holds on every finite schedule. Each decision
is an input of a process that has actually taken a step.

## Proof

Fix a different proposal for each port. At a given prefix a candidate is
a port whose call would return its own proposal, which has never been
returned before. All ports are candidates at the empty prefix.

1. If two candidates each change the other's reply, take just these two
   calls. Whichever goes second gets a different reply from its solo one.
   See [Pair.lean](Pair.lean).
2. Otherwise draw an arrow from $x$ to $y$ when calling $x$ leaves $y$
   a candidate. Every pair has at least one direction. With $m$ candidates,
   one has at least $\lfloor m/2\rfloor$ out-neighbors by
   [Half.lean](Half.lean). Append that call and keep those neighbors.
3. After $k-j$ such steps, at least $j+1$ candidates remain. Take any
   $j+1$. They cannot all get their solo replies in any order, since that
   would give $k+1$ distinct replies including initialization.
   [Capacity.lean](Capacity.lean) counts these replies and
   [Extraction.lean](Extraction.lean) proves the resulting alternative.

[Protocol.lean](Protocol.lean) turns either outcome into the same
algorithm. Each process publishes its input in its own register. Those
without an assigned call decide their own inputs. Those with calls do
likewise if they get their initialized solo reply. On a changed reply
a process clears its register, scans the registers in order, and takes
the first remaining input it finds.

The first caller gets its solo reply and leaves a permanent input, so
even the last scan must succeed. [Winner.lean](Winner.lean) proves this
for interleaved individual reads. The first process to clear its register
can never be copied because every scan starts after a clear. If nobody
has cleared yet, everyone who has decided used their own input, and
[Order.lean](Order.lean) prevents all processes having done so.
[First.lean](First.lean) and [Solution.lean](Solution.lean) thus find
one omitted input position on every prefix, regardless of repeated
task values or processes stopping between steps.
