# An entire inclusion order at one set agreement power

For each subset $A$ of the natural numbers there is a deterministic
shared object $O_A$ with no ports. All the objects have the same set
agreement power. **Copies of $O_B$ and registers can implement $O_A$
exactly when $A$ is a subset of $B$.**

* When inclusion holds, one operation on one copy suffices for each
  target call. The representation works from every target state.
* When inclusion fails, even implementing a single fresh instance for
  one particular finite number of processes is impossible. The lower
  bound permits any number of copies in arbitrary initial states, even
  with atomic reads of the entire register array.

[Solution.lean](Solution.lean) (specified in [Statement.lean](Statement.lean)) proves the family (`family`), the two implications
(`family_atomic` and `family_implements`), injectivity (`family_inj`), and a continuum-sized
antichain (`antichain`). For the antichain, choose exactly one member
of each pair $2i,2i+1$ according to the $i$th bit of a set. No two
different choices are comparable by inclusion.

[Zhu, OPODIS 2025, §6, pp. 4:15–16](https://drops.dagstuhl.de/storage/00lipics/lipics-vol361-opodis2025/LIPIcs.OPODIS.2025.4/LIPIcs.OPODIS.2025.4.pdf#page=15)
asks whether uncountably many distinct powers occur among deterministic
objects without ports. [Chan, Hadzilacos and Toueg, DISC 2017](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.DISC.2017.12)
obtain uncountably many powers via differing set agreement numbers,
using nondeterministic objects with ports. Zhu constructs a countable
strict chain without ports, distinguished by set agreement.
[The earlier two-type separation](../EqualPower/README.md) gives one
pair at consensus number one. Here there is an uncountable antichain
even with a common profile. The question about infinite multiplicity
for **every** profile remains open.

The comparison is by wait-free linearizable **object implementation**.
We make no claim that these objects solve different tasks. As in the
abstract state-machine model, operations and local transition functions
may be arbitrary mathematical functions. An object can depend on an
infinite set of primes. There is no finite-description or computability
requirement. In particular a continuum of finitely described machines
would be impossible.

## The objects

Write $L(S)$ for [the object indexed by a set of primes](Statement.lean).
It has two independent components. The [pulse component](../SubConsensus/README.md)
supplies two-set agreement. The other component has the following rules.

* There are 31 points and 31 lines, the translates modulo 31 of
  $\{0,1,3,8,12,18\}$. Each line has six points. A name consists of
  a point and one key bit per line. Put $n=31\cdot 2^{31}$, the number
  of names. The first mark stores its name. All marks are silent.
* There are $n+1$ reservation roles, three special roles per line and
  the rest ordinary. A reservation supplies a role and a vertex.
  Ordinary roles obtain the first point. A special role gets the key
  of its line and a block. This block is the whole line if the point
  lies on it, otherwise the singleton point.
* Vertex arguments are pairs $(p,i)$. The valid ones have $p\in S$
  and $0\le i<3p$. Indices run cyclically modulo $3p$. A record is
  coherent if every recorded vertex is valid, any two are equal or
  neighbors on one cycle, and all copies of each line have identical
  vertices. Coherence is checked at trial time.
* Each special role has one trial slot. A trial supplies its slot,
  a matching number and a key guess. It succeeds only if the role
  has been reserved, the record is coherent, the guess is correct,
  and every earlier trial on that line used the very same matching
  number and guess. On success it reveals the pair of the matching
  containing the point, or the singleton point off the line. The
  [menu of three matchings](Menu.lean) depends on $i$ modulo three.
  Every attempt spends its slot.
* Before the first mark, reservations and trials do nothing and return
  a dummy. After it, repeated mark names, reservation roles or trial
  slots destroy the page permanently and give a dummy. All operations
  are total. Neither role nor slot is tied to a process. Concurrent
  calls with identical arguments are legal, and a single process may
  use arbitrarily many different arguments.

For $T\subseteq S$, [Rename.lean](Rename.lean) translates a reservation
by keeping a valid $T$-vertex and replacing every invalid one with a
fixed vertex invalid for both types. The latter still occupies its role,
and makes coherence impossible. This gives a simulation of $L(T)$
on $L(S)$ with exact replies.

## What an implementation must do

We use a small part of [the standard linearizability requirement](https://drops.dagstuhl.de/storage/00lipics/lipics-vol361-opodis2025/LIPIcs.OPODIS.2025.4/LIPIcs.OPODIS.2025.4.pdf#page=3).
Take a prime $b$ of the target. Each of $n$ marker processes marks
its own distinct name. An extra process starts only after at least one
mark has returned. Each of the $n+1$ processes then reserves a distinct
role. Any assignment fixing the extra process's ordinary role is
allowed. A pattern assigns equal or neighboring vertices of the
$3b$-cycle to the lines. A special role requests its line's vertex.
Ordinary markers take line 0's vertex and the extra process takes
line 1's vertex. Each special role finally tries a common challenge
with the key it received. Ordinary roles do an ignored read.

These are restrictions on the tests an adversary needs to run. The
library learns each new argument only when invoked. It may keep
arbitrary private state, interleave reads, writes and object operations,
and invoke an instance repeatedly. It may always do local work by
ignoring the result of a read.

[Library.Passes](Statement.lean) requires wait-freedom on the scripts
even without the scheduling restrictions. Its safety test uses only
**complete** executions with the delay described above. Any linearization
must begin with a mark, since a reservation follows a returned mark.
If one marker ran alone through a return, it must be first. We then
allow any serialization of the calls in which the reservation of each
role precedes its trial, even dropping additional real-time constraints
and ignoring the mark replies. The serialization may depend on the
entire execution. [Serial.lean](Serial.lean) and [Interpret.lean](Interpret.lean)
check against the actual transition function that the reported blocks
and refined faces are all correct for the point on this one first mark.
[Witness.lean](Witness.lean) proves that a direct simulation passes the
test, including the wait-freedom and serialization conditions.

For a fixed $b$ there are finitely many request patterns, assignments
and challenges. In each resulting deterministic system a finitely
branching execution tree of unbounded depth in active steps would
give an infinite execution with some process running forever without
completion. [Necessary.lean](Necessary.lean) obtains a common finite
depth using wait-freedom. [Unroll.lean](Unroll.lean) through
[Transfer.lean](Transfer.lean) then justify reasoning with finite local
trees, including the separate continuations for future invocations.
Every completed prefix used to infer a response can be extended to a
complete execution. No access quota or fixed running time is assumed.

## Why a missing cycle cannot be simulated

1. **Races.** If the next steps force different answers for a group of
   observers, the steps must be marks on the same fresh page.
   Otherwise the orders commute on memory, one step erases another,
   or two idle observers can continue in tandem on the pulse component
   by the [paired-state argument](../EqualPower/Pairing.lean).
   [Marks.lean](Marks.lean) delivers the pending marks in a batch
   with any chosen first actor. Any duplicate destroys all information
   about who was first. Thus a last split with all $n+1$ actors is
   impossible. [Uniform.lean](Uniform.lean) gives both the consensus
   bound and a version for observing a common value after any first
   completion.
2. **Commitment.** Once a target reservation has returned, fix a
   challenge. Every actor's eventual face identifies the challenge
   face within the known block, since distinct lines intersect in at
   most one point. This common projection cannot vary across schedules.
   Two different challenges separate every pair of points in the
   block. Consequently runs through all reservations before trials
   have a unique early point. Once a target mark has returned this
   uniqueness holds even before any reservation returns. The point
   is independent of all later requests. Compare experiments by
   keeping one ordinary observer's input fixed and running it alone,
   using two adjacent vertices to pass from one constant pattern
   to the next. See [Lock.lean](Lock.lean) and [Commitment.lean](Commitment.lean).
3. **First split.** Solo markers can force different points. Take a
   last split before a mark returns. The $n$ pending source marks
   must use every name. After the batch the point chosen in the
   target is a nonconstant function $g$ of the source point alone.
   Changing the key bits can change at most 186 responses, from 93
   special roles and 93 trials. Couple the runs, stopping an observer
   whenever its responses differ. Enough ordinary observers remain
   to force the same point. See [Hidden.lean](Hidden.lean).
4. **Surplus role.** Drive markers toward their first source reservations,
   answering premature guesses adversely by fixing a new key opposite
   the guess. If all $n$ were poised before any marker returned, they
   would use distinct roles and leave one spare. At least two holders
   of each line remain. Assign them ordinary target roles. Restricted
   to source points on their line and fixing its key, they have the
   same initial information for all six points. Stop one if it takes
   the spare, before it communicates the reply. The other can still
   finish. Only one matching on the line can convey information, so
   $g$ must be constant on the pairs of some matching of every line.
   This contradicts parity. Thus there is a returned marker with all
   requests still free and no source reservation yet.
   [Matching.lean](Matching.lean) and [Return.lean](Return.lean) include
   the possibility of further guesses, extra calls and destruction.
5. **Exact coverage.** Now drive all $n+1$ actors. An early target
   reservation would put the whole image of $g$ in a single block.
   Choose a challenge separating two images. Every actor can decode
   this same nonconstant projection. Drive them through the challenge
   toward source reservations. With no spare role, a single holder
   per line suffices for the same parity contradiction.
   Hence all actors can be brought to their source reservations first.
   Deliver all of these. Each holder alone must then be able to
   obtain its own target face for any challenge. On its source line
   that face must be constant on some source matching.
6. **Geometry.** For any binary coloring with even sum on every line,
   summing over the six lines through a point gives the total plus
   that point modulo two. Hence the coloring is constant. Applied to
   individual fibers, this forces an odd multiplicity on some line
   whenever $g$ varies. On such a line the three target matchings,
   whose union is connected on the target block, force odd multiplicity
   at every point of the block. The six source points therefore map
   bijectively to a target line. The number of vertices on repeated
   matching edges distinguishes the three menus, so the colors must
   agree. Incoherence would allow the argument with any source color,
   a contradiction. All three copies must serve the same target line,
   exhausting its roles. Distinct odd lines therefore have distinct
   images. Summing all source lines modulo two and applying the dual
   parity argument forces every target line to appear.
   See [Fibers.lean](Fibers.lean), [Incidence.lean](Incidence.lean)
   and [Alignment.lean](Alignment.lean).
7. **Closing the cycle.** Each source reservation vertex determines
   the source vertex serving any chosen target line. Of a vertex and
   its two neighbors, exactly one has the required color. This
   inference is unanimous, hence invariant under scheduling by the
   $n+1$ actor argument. Running a holder alone up to its reservation
   shows that the inferred vertex for a line depends only on the
   request there. Now use constant patterns and patterns crossing
   each successive edge. The lift must go forward one edge each
   time and close after $3b$ steps. A source cycle of length $3p$
   must therefore have $p$ dividing $b$. Both are prime, so $p=b$.
   [Lifting.lean](Lifting.lean) and [Cover.lean](Cover.lean) give
   this obstruction, used in [Supports.subset](Necessary.lean).

## Fixing the whole profile

[Profile.lean](Profile.lean) tests solvability for every positive process
count and decision bound, with arbitrary proposal alphabets, individual
register accesses and ordinary object calls. The pulse component gives
two-set agreement at every process count. Consensus is impossible above
$n$. Keep the finite set of process counts at which consensus is possible.
[Transport.lean](Transport.lean) shows these sets are monotone under
the one-call simulations.

Among sets of primes omitting infinitely many primes, choose one with
a maximal number of positive consensus entries. Add arbitrary subsets
of every other omitted prime. Infinitely many remain omitted, so
monotonicity and maximality force all entries to stay fixed. Inclusion
of these enlarged sets encodes inclusion of arbitrary subsets of the
naturals. This proves equality of the profiles without determining
the common finite consensus number.
