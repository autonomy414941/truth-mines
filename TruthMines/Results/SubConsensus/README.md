# A deterministic object below two-process consensus with unlimited two-set agreement

[**`TruthMines.Results.SubConsensus.power`**](Solution.lean) (specified in [`Statement.lean`](Statement.lean)) gives one finite
deterministic type, with every operation repeatable by every process,
whose set agreement power is

$$
(1,\infty,\infty,\ldots).
$$

It solves consensus for one process only. For **every** nonempty finite
process set and **any** input alphabet, copies of the type and registers
solve wait-free two-set agreement. The same algorithm of course meets
every larger decision bound.

[Daian, Losa, Afek and Gafni, DISC 2018, §8](https://drops.dagstuhl.de/storage/00lipics/lipics-vol121-disc2018/LIPIcs.DISC.2018.17/LIPIcs.DISC.2018.17.pdf#page=15)
ask whether a deterministic type can do this. They also ask about any
ratio of decisions to processes below two thirds. The bound here is
two decisions independent of the number of participants.
[Zhu, OPODIS 2025, §§2–3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol361-opodis2025/LIPIcs.OPODIS.2025.4/LIPIcs.OPODIS.2025.4.pdf#page=4)
obtains an unrestricted deterministic hierarchy at consensus number one.
The three-position set-and-read-next construction there gives two
decisions among three processes. Applying it to disjoint triples allows
the number of decisions to grow with the number of triples. The key
difference here is that **arbitrarily many processes can participate
in a single choice among three symbols**, with no bound on how many
propose the same symbol.

## The pulse object

The letters are 0, 1, 2. [Statement.lean](Statement.lean) defines the whole
sequential specification. There are 31 states in the datatype, seven
operations including their arguments, and three possible replies.

* A mark with argument $v$ fills an empty buffer with $v$. With just one
  mark $a$ already present it stores $(a,\min(a,v))$. Further marks do
  nothing.
* A pulse with argument $u$ seals the buffer if still open. The sealed
  pair is $(0,u)$ for an empty buffer, $(a,u)$ for a single mark $a$,
  and the stored pair for a full buffer. The second pulse makes the
  first field visible. Each further pulse swaps the two fields.
* Reading returns the visible field, or 0 before the second pulse.
  Marks and pulses always reply 0. No operation inspects the caller's
  identity.

## Keeping two choices

Each participant marks its letter, pulses twice with its letter and
reads. The first pulse must follow some mark, so both choices are
proposed letters. Everyone reads a live field and all readings belong to
one fixed pair. For example, marks 2 and 0 followed by two pulses give
a visible 2. The next pulse exposes 0, and a fourth exposes 2 again.

For general inputs each process writes its proposal to its own register
and starts with its own ID as candidate. Use a common enumeration of all
functions $g$ from the three letters to process IDs. Each has its own
fresh instance. A process skips an instance if its candidate is outside
the image of $g$. Otherwise it picks a preimage, runs the four-call
protocol and replaces its candidate by $g$ applied to the answer.
Finally it reads the proposal of its surviving candidate. All choices,
including preimages, can be fixed in advance. The program uses $n^3$
instances and at most $4n^3+2$ steps per process. The register array
read uses only the single selected slot.

The proof in [Program.lean](Program.lean) through [Publish.lean](Publish.lean)
makes no assumption that one round finishes before the next begins.
A candidate leaving a round occurs at the entrance of a process which
has already entered that round. This preserves publication before use.
The set of candidates shrinks by inclusion. After the round for $g$ at
most two members of its image remain. Three different final candidates
are impossible since their triple had its own round. The proof extends
any finite execution to a completed one, preserving earlier decisions.

## Why two processes cannot agree

At a critical configuration take two processes whose next steps force
opposite decisions. The steps must access the same instance and neither
can be a passive read. The two orders of the steps leave all private
states identical since marks and pulses are silent. All other memory
agrees. The following table specifies a field that agrees at the disputed
instance in both runs. The names of the fields refer to the order at
sealing.

| Steps in opposite orders | Starting condition | Matching field |
| --- | --- | --- |
| two marks | empty | second, by symmetry of minimum |
| two marks | at least one mark | first |
| mark and pulse | empty | second, the pulse argument |
| mark and pulse | at least one mark | first |
| two pulses | open | first, including default 0 when empty |
| any two silent steps | already sealed or live | both resulting states coincide |

A solo observer might eventually see a difference. The scheduler can
instead **keep the differing field hidden**. Once the common field is
visible, schedule pulses at this instance only in consecutive pairs,
so nobody reads between swaps. While waiting for two pulses, run any
process whose next step is not such a pulse. Its reply is identical in
the two runs. If every process is poised to pulse, take two of them.
Before any field is visible, the scheduler may use a single pulse to
arrange the initial parity. In the two-mark case the full buffer is
already immune to further marks.

[Link.lean](Link.lean) checks all starting states and the one- or
two-pulse rule. [Tandem.lean](Tandem.lean) and [Common.lean](Common.lean)
construct common continuations by decreasing the remaining step budget.
Some process must decide identically, contradicting the split.
[Lower.lean](Lower.lean) allows even an additional log helper for each
proper subset missing one process, as in the
[two-shot model](../TwoShot/README.md). The agreement algorithm uses
none of these helpers.

## Quantifiers and verification

[Statement.lean](Statement.lean) permits arbitrary deterministic private
state machines, register alphabets, initializations, banks and repeated
calls. Safety holds on every finite schedule. On every infinite schedule
each infinitely scheduled process must decide. [Depth.lean](Depth.lean)
uses finite branching to derive a bound on active steps.
[Prune.lean](Prune.lean) compiles any purported consensus solution to
bounded decision trees, including proof that cutoff leaves do not
introduce spurious decisions. [Lift.lean](Lift.lean) checks the other
direction needed for the construction. The proof reuses decision trees,
the common-site lemma and execution tapes from the two-shot development.
It imposes **no access quota** on the lower bound.
