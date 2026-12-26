# Why the fifth port changes three-set agreement

[**`TruthMines.Results.FivePorts.five`**](Solution.lean) (statement [`Claim.five`](Statement.lean)) proves that, given **any**
deterministic linearizable $(n,3)$ set agreement object with $n\ge5$,
three processes can solve wait-free two-set agreement with registers
and one initialized instance. Any five distinct ports and five distinct
proposal labels suffice, even when the object depends on the entire
history and distinguishes every port. Initialization means a finite
sequence of legal requests, as in Definition 8 of
[de Azevedo Piovezan, Hadzilacos and Toueg, OPODIS 2019](https://drops.dagstuhl.de/storage/00lipics/lipics-vol153-opodis2019/LIPIcs.OPODIS.2019.16/LIPIcs.OPODIS.2019.16.pdf#page=4).

This supplies the obstruction in the [classification for three
decisions](../CycleAgreement/README.md). The averaging argument in
[`AgreementExtraction`](../AgreementExtraction/README.md) stops at
six ports. At five, the adversary can preserve two other solo replies
after every first request. The additional information comes from
**a sequence of replies to the same process**.

## An indistinguishability test

Fix a different label at each of the five selected ports. Identify
each response with the name of the port that proposed it. Validity
justifies this encoding on all words, [including initializations](Replies.lean).

A test has an initialization and three scripts on pairwise disjoint
sets of ports. Run one script per process, in program order. Two
scripts have at most one call each. These short callers win if they see
their initialized solo replies. An empty script wins. The remaining
caller wins precisely when its sequence of replies is possible in a run
in which **each short caller is absent or loses**. This depends only
on the caller's own observations. One can precompute the finite list
of such sequences by interleaving the scripts at the fixed initial state.

Every nonempty subset of processes completing its scripts has a winner.
If the long caller participated and no short caller won, that very run
witnesses its win. Otherwise an empty script or the first short caller
wins. See [Play.lean](Play.lean) and [Keeper.lean](Keeper.lean).

To defeat a test the table must allow a full run with all three winning.
In particular, there must be two runs giving the same reply sequence
to the long caller. In one, both short callers participate and win.
In the other, each is absent or loses. [Tree.lean](Tree.lean) derives
the resulting disjunction over interleavings directly from the
inductive execution relation.

## No table defeats all tests

1. On three singleton scripts, a winning long caller must also have
   its solo answer. In the witnessing run any short caller going first
   would win. Thus all three solo answers must coexist in some order.
   The same applies to a pair with an empty third script.
2. Write $a\to b$ if $b$ gets its own label after $a$ at the empty
   initialization. The pair tests give at least one arc on every pair.
   A vertex with three out-neighbors would allow three distinct fresh
   answers after that vertex by the initialized three-singleton test.
   That would make four answers. Hence there are exactly ten arcs
   and every out-degree is two. [Normalize.lean](Normalize.lean)
   checks that some numbering puts this tournament in the form
   $a\to a+1,a+2$ modulo five. The proof checks all labelings with
   vertex zero fixed. [Solution.lean](Solution.lean) justifies renaming both
   the chosen ports and their proposal labels.
3. For this numbering, [Incompatible.lean](Incompatible.lean) lists
   118 tests and 60 capacity constraints that suffice for a contradiction.
   For instance, `R.meet [] [0,1] [2] [3]` compares the two replies to
   the caller at ports zero then one when the other two win, with its
   possible replies when each is missing or loses. Each capacity test
   rules out four distinct answers at selected positions in one word.
   For a word of length five the four choices involving the final reply
   are imposed. Validity and single-valuedness apply at every used word.

The list was selected by exploratory satisfiability searches. The proof
does not rely on completeness of the list or on those searches.
[Formula.lean](Formula.lean) associates propositions to the actual
reply equalities and subformulas. Every clause is backed by an
implication in [Clauses.lean](Clauses.lean) or an instantiated theorem.
The elaborator asks the SAT solver distributed with Lean for hints.
[Replay.lean](Replay.lean) assumes the negations of the literals of
each learned clause, builds ordinary Lean terms by unit propagation
and discharges those assumptions. Shared subproofs become auxiliary
theorems. Only the resulting proof terms are used, including for the
final empty clause.

## From a test to two-set agreement

The [protocol](Protocol.lean) uses three single-writer registers.
Publish the task input, run the script, and on winning decide the
published input. On losing, mark one's own register while preserving
its value. Read every flag, then look for a published input at a location
that was unmarked when read. Adopt that input even if it is now marked.

* [Trace.lean](Trace.lean) projects each schedule onto the sequential
  play of the shared instance. [Rows.lean](Rows.lean) relates registers
  to private states and records how much of each script has run.
* At the boundary between the two collects there is a published,
  unmarked location. Otherwise all publishers, including the scanner,
  have finished their scripts and lost, contradicting the winner
  property on just that subset. Its flag was clear during the earlier
  read and its input stays available. [Live.lean](Live.lean) and
  [Collect.lean](Collect.lean) justify this even with arbitrary delays.
* [Omitted.lean](Omitted.lean) shows that the first process to mark
  can never be copied. Before any mark, having all three decide would
  require all three to win, which the selected test precludes.
* [Progress.lean](Progress.lean) checks wait-freedom on infinite
  schedules and that each read uses a single register. [Task.lean](Task.lean)
  checks disjoint access across scripts, participating-input validity
  and at most two decisions for every finite schedule. The state machine
  uses the atomic specification. Linearizability permits the same order
  of calls, including any pending requests that took effect.
