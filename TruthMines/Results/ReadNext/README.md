# The exact set agreement power of write-and-read-next objects

For every $d\ge 2$, the $k$th set agreement number of unrestricted
$\mathrm{WRN}_d$ is
$$
k+\left\lfloor\frac{k}{d-1}\right\rfloor.
$$
The same formula holds for $\mathrm{SRN}_d$. More generally, suppose
the addresses of each object are the vertices of a directed graph
of directed girth $d$. A process writes a specified value at one vertex
and atomically observes the values at its outgoing neighbors. The
minimum number of decisions in deterministic wait-free set agreement
among $n$ processes is exactly
$$
n-\left\lfloor\frac nd\right\rfloor.
$$
[**`TruthMines.Results.ReadNext.sharp` and `TruthMines.Results.ReadNext.power`**](Solution.lean) (specified as `Claim.sharp` and `Claim.power` in [Statement.lean](Statement.lean)) check both
directions. The lower bound allows arbitrary reuse, even simultaneous
access to the same position, any number of copies, and ordinary
registers. The upper bound needs only the operation that sets a bit
permanently and reports **one** specified neighbor's bit.

## What this resolves

[Daian, Losa, Afek and Gafni, DISC 2018, §§3,7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol121-disc2018/LIPIcs.DISC.2018.17/LIPIcs.DISC.2018.17.pdf#page=5)
introduce the cyclic write-and-read-next object. A call writes a value
at $i$ and returns the last value at $i+1$ modulo $d$, or an empty
symbol. Their Algorithm 6 gives the grouping upper bound. Their
hierarchy proof uses **one-shot** positions. The survey by
[Raynal, §3.1](https://eatcs.org/beatcs/index.php/beatcs/article/download/594/603#page=13)
also restricts invocations. [Afek, Daian and Gafni, Lemma 4.1](https://arxiv.org/pdf/1709.06808#page=5)
already rule out two-process consensus for $d\ge3$.

[Zhu, OPODIS 2025, pp. 2,17](https://drops.dagstuhl.de/storage/00lipics/lipics-vol361-opodis2025/LIPIcs.OPODIS.2025.4/LIPIcs.OPODIS.2025.4.pdf#page=2)
identifies the gap in the unrestricted hierarchy and shows why the
one-shot simulation fails. Zhu establishes a hierarchy for the
set-and-read-next bit object using a simulation for systems of at most
$d$ processes. The new lower bound here gives the full set agreement
profile for arbitrary system sizes, including repeated overwrites of
arbitrary values. For example, 12 processes with unrestricted
$\mathrm{WRN}_3$ can achieve eight decisions and cannot achieve seven.

In particular the unrestricted WRN types form a strictly decreasing
hierarchy **for set agreement tasks**. For $e>d$, even $d$ processes
with $\mathrm{WRN}_e$ cannot solve $(d,d-1)$ agreement. Thus they
cannot implement $\mathrm{WRN}_d$. This leaves the reverse direction
of general linearizable object implementation open.

## Models

[Statement.lean](Statement.lean) and [Copies.lean](Copies.lean) let a process
inspect the whole memory without changing it, or post a predetermined
value to a location and continue as a function of its outgoing
neighbors. Private states and memory alphabets are arbitrary. A
disjoint union provides independent copies, with isolated vertices
for registers. Initial contents are independent of proposals. For
a cycle the sole outgoing neighbor is precisely the next position.
[Girth](Statement.lean) asks for an embedded cycle of length $d$ and a
sink in every nonempty induced subgraph of fewer than $d$ vertices.
Following outgoing edges in a finite set without a sink gives the
usual directed-cycle characterization. [Cycle.lean](Cycle.lean)
checks these conditions for the cyclic graphs.

The [underlying schedule model](../Interference/Statement/Protocol.lean) checks
validity and the decision bound on every finite execution. A process
scheduled infinitely often must return. The lower bound uses any finite
alphabet of more than $k$ proposals, so already excludes a protocol
for arbitrary proposals. The construction works for any alphabet
and only returns inputs already published. Process names may be
totally ordered.

## Why shorter batches save a process

Use the [execution chains](../Interference/README.md) with the
following new accounting. The existing general integer charge of two
would only give $n\le2k$.

* In [Batches.lean](Batches.lean) order passive reads before the
  writes and order competing writes to one location by process name.
  A later write there erases an earlier one. Independent writes
  commute on memory, even if they affect the callers' replies.
  Every set of distinct poised processes therefore forms a compatible
  batch.
* [Saturation.lean](Saturation.lean) proves that a solution must have
  a legal log of dimension at most $k$ with **all** processes frozen.
  Otherwise, unless a decision has already been reached, pick an
  unfrozen process. Its next event cones off the entire simplicial
  complex of allowed events. These fillings move the input chains to
  terminal chains, contradicting the input-box bound on the alphabet.
* A batch of $m$ events costs $m-1$ dimensions. If $0<m<d$,
  its written locations have a sink. The last writer there survives
  every allowed erasure, and no writer can change its observations.
  Hence at least one caller stays unfrozen. With no writes any caller
  works. [Sinks.lean](Sinks.lean) checks this against **all** possible
  continuations with that update, including simultaneous reads of
  many neighbors.
* Thus a short batch freezes at most $m-1$ processes. A batch of
  size $m\ge d$ freezes at most $m\le d(m-1)/(d-1)$. Unresolved
  initial proposals cost at least one dimension per affected process.
  Summing gives $n(d-1)\le kd$ in [Lower.lean](Lower.lean).

## Matching protocol

[Flags.lean](Flags.lean) uses one copy per group of $d$ processes,
placing them around a shortest cycle. Each process publishes its input
in its own register. Leftover processes return their inputs. Each group
member raises its bit and tests its successor's bit in a single call,
then loads the successor's input if the bit was set and its own otherwise.
A WRN operation with one fixed nonempty payload implements this
signal by testing the returned value for emptiness.

The first member to signal selects itself. Its predecessor, if it
signals, must select that same source. [Signals.lean](Signals.lean)
tracks this constraint and [Omission.lean](Omission.lean) removes one
redundant representative per group, including groups where no one
finishes. [Execution.lean](Execution.lean) and [Progress.lean](Progress.lean)
verify the actual steps and wait-freedom. Each process needs at most
three shared operations.
