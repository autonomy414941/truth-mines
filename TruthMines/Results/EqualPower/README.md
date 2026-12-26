# Equal set agreement power can conceal inequivalent deterministic objects

[**`TruthMines.Results.EqualPower.separation`**](Solution.lean) (specified in [`Statement.lean`](Statement.lean)) gives two finite deterministic
object types with no ports and the same set agreement power
$(1,\infty,\infty,\ldots)$. Even with registers and arbitrary copies
of the first type, a wait-free implementation cannot linearize one fresh
instance of the second for three clients.

[Zhu, OPODIS 2025, §6, p. 4:15](https://drops.dagstuhl.de/storage/00lipics/lipics-vol361-opodis2025/LIPIcs.OPODIS.2025.4/LIPIcs.OPODIS.2025.4.pdf#page=15)
asks about both removing ports and reaching consensus number one.
[Chan, Hadzilacos and Toueg, PODC 2018](https://doi.org/10.1145/3212734.3212775)
separate deterministic objects with ports at consensus numbers at least
two. [Taubenfeld, SIROCCO 2019, §§1–2](https://faculty.runi.ac.il/gadi/MyPapers/2019T-anonymousSMpowerSIROCCO.pdf)
uses anonymous shared memory. Here the base instances have global names,
the algorithm may use process identities, and ordinary registers are
available throughout. The distinction concerns **object implementation**.
It leaves open whether the two types solve different wait-free tasks.

## The objects

* $P$ is the [pulse object](../SubConsensus/Statement.lean). Two marks
  record the first value and the smaller of the two. A pulse seals the
  pair, supplying its own argument for a missing second mark and 0 for
  a missing first. The second pulse exposes the first field. Further
  pulses swap the two fields. A read returns the visible field or 0
  before exposure. Marks and pulses always return 0.
* $Q$ is $P$ with a second, independent component, DOR from
  [Lo and Hadzilacos, §3, Figs. 2–4](https://ftp.cs.toronto.edu/csrg-technical-reports/357/dor.ps)
  ([report](https://ftp.cs.toronto.edu/csrg-technical-reports/357/),
  [PODC 1997](https://doi.org/10.1145/259380.259428)).
  Every command acts on one component. The
  [complete table](Statement.lean) uses 0 for the enrollment acknowledgment.
  Each of the six enrollments and the reveal operation is always available
  to every process, including repeated calls with the same argument.
  The subscripts in the normal states record effective enrollments.
  In a normal state a reveal returns 0 exactly when at least two of
  3, 4 and 5 are present. The fresh and upset (`dead`) states return 1.

## Why the agreement numbers coincide

[Numbers.lean](Numbers.lean) quantifies over all nonempty finite process
sets, positive decision bounds and arbitrary input alphabets. The
[underlying model](../SubConsensus/Statement.lean) permits arbitrary
private state, register alphabets, initializations and repeated calls.
It checks safety on every finite execution and wait-freedom on infinite
schedules. Register reads may inspect the entire array. The positive
two-set agreement algorithm needs only single-slot reads and writes.
The [algorithm for $P$](../SubConsensus/README.md) runs unchanged
on the pulse components of $Q$, as checked in [Promote.lean](Promote.lean).

The main issue is ruling out two-process consensus **with both components
available together**. We use a descent based on Lo and Hadzilacos.
[Projection.lean](Projection.lean) restricts larger systems to two
participants. Wait-freedom and finite branching give bounded decision
trees. Consider a last bivalent configuration. Its two possible next
steps force opposite decisions.

1. The steps must be on the same instance and neither can be a read.
   A race between components commutes. For two silent pulse operations
   the two orders give identical replies and leave a matching field.
   The scheduler can keep that field visible, possibly by taking two
   pulses consecutively. [Pairing.lean](Pairing.lean) through
   [Together.lean](Together.lean) allow arbitrary DOR operations in the
   continuation. This leaves two enrollments.
2. [Contest.lean](Contest.lean) checks the finite table. Apart from
   commuting or erasing pairs, only 2 versus 3 at state 0 and 0 versus 1
   at the fresh state remain, up to order. In the first case, after
   both steps the states are 023 and 0123. Each process must next enroll
   5 on this component to keep the orders distinguishable. Two such
   enrollments destroy the distinction.
3. For the fresh race, the two orders leave states 01 and upset.
   Run the first caller up to its next enrollment other than 5.
   Delaying the original 1 until after this enrollment forces ticket 2.
   The other caller must next use 3 or 4, again ignoring 5.
   [Forced.lean](Forced.lean) checks this with arbitrary intervening
   steps on the pulse component and the rest of memory.
4. [Switch.lean](Switch.lean) through [Descent.lean](Descent.lean)
   convert the remaining computation into a shorter bivalent one.
   Start the disputed component at 012. Encode the two pending
   enrollments by 3 and 4, so a reveal detects whether both happened.
   Stop with the caller's own bit on reaching the unused member of
   $\{3,4\}$ in the original protocol. Stop with the other bit on
   reaching 5 when both flags are set. In a solo run only the first
   stop is possible. Conflicting decisions would put both callers at
   the same decisive ticket in the original runs. Executing it twice
   erases the difference between the two runs, which force opposite
   outcomes. The induction in [NoConsensus.lean](NoConsensus.lean)
   excludes such a descent.

## Why a pulse library cannot implement the product

[Client.lean](Client.lean) uses the timing pattern from Lo and Hadzilacos.
Client $i$ enrolls $i$, enrolls $i+3$, then reveals. At each enrollment
level the two leaders 0 and 1 wait **after** returning until another
client has returned at that level. Client 2 waits **before** invoking
until a leader has returned at that level. Only the scheduler applies
these delays. At least two clients are available until some reveal
returns. In every compatible atomic execution all reveals say which
leader enrolled first, by [Serial.lean](Serial.lean) and
[Shadow.lean](Shadow.lean).

[Library.lean](Library.lean) allows arbitrary persistent private states.
An invocation is a local step. Each subsequent step uses one base
operation and can also return the high-level reply. A purely local step
can ignore a register read. Wait-freedom is required on the scripts
without imposing the timing pattern. For safety we use only the subset
of schedules obeying the delays.

[Linear.lean](Linear.lean) permits a separate linearization for every
finite history. Interleave atomic product operations with the actual
steps, once between invocation and return for each completed operation
and optionally for pending ones. This is the usual real-time order
condition from [Zhu, §2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol361-opodis2025/LIPIcs.OPODIS.2025.4/LIPIcs.OPODIS.2025.4.pdf#page=3).
Given a serial order respecting precedence, insert each successive
operation just after the latest invocation so far in that order, breaking
ties in serial order. A missed return would put a later invocation
before an earlier completed call in the serial order. The `Fits` checks
track the counts and returned values as each client becomes idle.
No choice of linearization has to persist when the history grows.

In [Outcome.lean](Outcome.lean) either leader alone can complete its
first enrollment and force its own result. But every two enabled next
steps have a common possible reveal result. If one step erases another,
[Omit.lean](Omit.lean) leaves the one differing client idle and runs
the others until a reveal returns. If the steps commute, take both.
For a race on one pulse cell, [Coupled.lean](Coupled.lean) preserves
the common field with one or two steps by available clients. This
works even if the first step of a pair completes a reveal.
[Valence.lean](Valence.lean) covers all cases. Inducting on the
remaining active steps gives a unique possible result, contradicting
the two solo prefixes.
