# The deterministic wait-free consensus hierarchy is not robust

[**`TruthMines.Results.Nonrobust.nonrobust`**](Solution.lean) (specified as `Claim.nonrobust` in [Statement.lean](Statement.lean)) gives two finite
deterministic types $X,Y$ and $n=8{,}912{,}896$ processes. Together with
registers they solve wait-free binary consensus for $n$ processes. Neither
type can do so alone with registers, even with arbitrarily many instances
in arbitrary initial states. Every operation is available to every process
at every step.

## Which question this answers

[Jayanti, §§3.1–3.2 and 5](https://courses.csail.mit.edu/6.852/03/papers/p592-jayanti.pdf#page=8)
defines $h_m^r$ using multiple copies and registers. A positive answer
to robustness would let us replace a collection solving consensus by
a single member of that collection, still allowing registers. The example
violates this implication. In the terminology of property P3, all the
base types have level below $n$. Consensus makes them jointly universal
at $n$, so in particular they can implement a type at level $n$.
This last interpretation uses the standard universality and nonempty
levels results in Theorem 3.2.1 and Proposition 3.3.3 of Jayanti.

The distinction between two 1994 announcements and the current open
problem matters here.

* [Peterson, Bazzi and Neiger, pp. 344–345, 352](https://courses.csail.mit.edu/6.852/03/papers/p344-peterson.pdf#page=9)
  state the opposite corollary for deterministic $n$-process types.
  Their model includes identical ports, so the two transition functions
  here can simply ignore the port. Both have finite tables. The mixed
  protocol has a fixed access bound and the impossibilities even allow
  unbounded code.
* [Borowsky, Gafni and Afek, Theorem 3.9 and Corollary 3.10](https://courses.csail.mit.edu/6.852/03/papers/p363-borowsky.pdf#page=8)
  also announce robustness, via a sketch of a composition argument.
  The obstruction here arises precisely when one object's response
  determines a later operation on another, whose response is used back
  on the first. The proof below refutes the general robustness conclusion
  without relying on either simulation argument.
* [Jayanti, §5](https://courses.csail.mit.edu/6.852/03/papers/p592-jayanti.pdf#page=21)
  reports the announcements and distinguishes the negative results
  with fixed ports or nondeterminism.
  [Ruppert, pp. 1158 and 1167, Theorem 22](https://www.eecs.yorku.ca/~eruppert/papers/dcn.pdf#page=3)
  discusses the earlier claim and proves robustness for readable and
  read-modify-write types. Neither table here offers a state read or
  returns the old state on every operation.
  [Nguyen and Sutra, PODC 2025, pp. 477–478, 486](https://hal.science/hal-05472541/document#page=2)
  explicitly identify the general deterministic question as open.
  Their two-shot setting and the repository's [two-shot results](../../TwoShot/README.md)
  bound accesses per process per instance. There is no such hypothesis here.

## The model

[Object](../../TwoShot/Machine.lean) has a total transition function of
state and operation, with **no caller parameter**. A name or role is
an ordinary argument. Impersonation, repeated calls, guessing and
withholding calls are all allowed. The tables are computable by finite
set operations. The large process set comes from including every possible
bit vector in the name space.

[System](../../SubConsensus/System.lean) allows arbitrary local state and
chooses the next instruction from that state and process identity.
A local step can ignore a read. Wait-freedom quantifies over infinite
schedules and requires a decision for each process scheduled infinitely
often. Safety holds on every finite prefix. In the negative direction
`Can` allows snapshots of all registers and even an ordered log for each
subset excluding one designated process. The proof needs only validity
with respect to all inputs. In the positive direction `Together` rules
out log operations, requires each read to depend on just one location
chosen beforehand, and proves validity with respect to processes that
have taken steps.

This is the binary consensus formulation. For the standard object
interpretation, see [Jayanti, §4.2](https://courses.csail.mit.edu/6.852/03/papers/p592-jayanti.pdf#page=13).
Run the protocol on each process's first proposal and cache the result
locally for later calls. At the first return, a proposal of its bit has
already started. Linearize that proposal first, completing it if pending,
then order the other completed proposals by return time. This respects
real time and every response. An initially decided object just returns
its fixed bit. Linearizable base calls admit the atomic ordering used
in the proof, and nine completed calls suffice for progress. Conversely,
an implementation must work on atomic base objects when each process
makes one proposal, giving a system of the kind excluded here.

## Seventeen squares

Use the labels $\mathbb Z/17$. A process name is $(w,d,x,k)$, with two
bits $w,d$, label $x$, and a bit $k_r$ for each label $r$. Roles range
over the same set. There are 17 special roles $(0,0,r,\mathbf 0)$.
Each has one four-element block

$$
\begin{matrix}
r & r+1 \\
r+4 & r+5
\end{matrix}
$$

and singleton blocks elsewhere. Challenge $d=0$ divides the square into
rows, $d=1$ into columns. Call the resulting classes *faces*. Every
ordinary role has only singleton blocks and faces.
[Squares](Squares.lean) and [Geometry](Geometry.lean) prove three facts.

1. For fixed $d$, two labels in one block have equal face precisely
   when equal or adjacent in the cycle of stride $1$ or $4$, respectively.
2. Any two different labels are more than three steps apart for some
   choice of $d$. The sets $\{\pm1,\pm2,\pm3\}$ and
   $\{\pm4,\pm8,\pm12\}$ are disjoint modulo 17.
3. Suppose a coloring is constant on both pairs of one matching in
   each square, allowing an independent choice per square. Then it is
   constant everywhere. An unequal adjacent pair forces the column
   matching and repeats the ordered pair of colors four positions
   further on. Iteration visits every position, a contradiction.

## The two transition tables

[Tables](Tables.lean) gives all states and transitions. A fresh instance
ignores nonmarks until the first mark. It remembers the first marked name
and keeps a set of all marked names, a book of reservations by role and
a set of roles already redeemed. A duplicate mark, reservation or
redemption breaks the instance permanently. Breaking and all subsequent
calls give a fixed dummy reply. A reservation and a redemption are
separate slots. Even a failed redemption spends its slot.

| Operation | $X$ | $Y$ |
| --- | --- | --- |
| Mark a name | Silent | Silent |
| Reserve a role with a block argument | Record the block. Disclose the first name's $d$ to a special role only. | Disclose the block of the first label, plus $k_r$ for special role $r$. |
| Redeem a role | Return the first $w$ if the test below passes, else zero. | For a special role with a correct guess of $k_r$, return the first label's face under the supplied challenge. Otherwise return a dummy. |

The $X$ test requires a reservation for this role and **one marked
label** satisfying every reservation and the face supplied in this
redemption under the first $d$. Each test is independent of the
contents of previous redemptions.

Both tables also allow a voting initialization. Only marks matter in
this mode. Return the first marked $w$ until a repeated $(d,x,k)$
breaks the instance. There are exactly $n/2$ distinct such arguments.

## Why the combination works

[Mixed](Mixed.lean) uses two voting instances of $X$, one fresh $X$,
one fresh $Y$, and two register bits. Each process takes nine steps.

1. Vote in the instance for its team $w$, using the input bit in
   place of $w$ and keeping the remaining name fields.
2. Publish the returned team proposal in the team's register.
3. Mark its own name on $X$.
4. Mark its own name on $Y$.
5. Reserve its own role on $Y$ to get the block and any key bit.
6. Reserve that block on $X$ to get the challenge if needed.
7. Redeem on $Y$ using the challenge and key bit. An ordinary role
   ignores this reply since its block is already a singleton.
8. Redeem the resulting face on $X$ to obtain the winning team.
9. Read that team's register and decide.

The first name marked on $Y$ has already been marked on $X$ at every redemption
on $X$. Its label witnesses all the tests, even when the first two
markers differ. The first $X$ marker already published its team result.
[Leaders](Leaders.lean) through [Correct](Correct.lean) reconstruct
the memory and each process's local state on every prefix. No barrier
between steps is assumed.

## What a single-type critical state would require

[Depth](../../SubConsensus/Depth.lean) and [Prune](../../SubConsensus/Prune.lean)
derive finite decision trees from wait-freedom by finite branching on the
scheduler's choices. There are finitely many input vectors. Take a last
bivalent configuration, so the next process to run determines the
decision bit.

* [Silence](Silence.lean) compares two runs whose shared memories differ
  only at one instance. If fewer replies can differ than there are
  processes in identical private states, run these processes in tandem,
  freezing each on its first different reply. Some unfrozen process can
  finish and give the same answer in both runs.
* [Exchange](Exchange.lean) through [Forks](Forks.lean) force every
  process to be poised to mark a single fresh instance. For different
  addresses, commuting calls or an erased update give a common outcome.
  A log excludes a process, so cannot serve everyone. After a mark the
  two orders of a pair of operations leave the same object state, so
  an idle third process suffices. For a voting instance, after racing
  two marks fewer than $n-2$ replies can still differ.
* Execute all the marks in any order before giving anyone another step.
  A duplicate destroys all information about the order. The marks must
  therefore permute the names. The resulting private states are identical
  across orders and the shared state differs only in the first marked name.
  By [Costs](Costs.lean) and [Classification](Classification.lean),
  at fixed $w$ on $X$ or fixed $x$ on $Y$, only reservations and
  redemptions of the 17 special roles could distinguish two orders.
  Since $34<n$, the decision depends only on $w$ or on $x$, respectively.

## Why the source $Y$ fails alone

The decision would be a nonconstant coloring of the first label.
[Guesses](Guesses.lean) runs each process to just before its first
reservation on this instance. If any process tries to redeem a special
role beforehand, keep the first names for which its key bit makes the
guess wrong. A repeated attempt breaks the instance. At every stage
there are still first names for **every** label. This selects among legal
mark orders of a deterministic object.

The pending reservations must be distinct, since a duplicate would
erase the difference and give the second caller a common reply.
Execute all reservations. For a square $r$, let just the process that
reserved its role resume. Restrict the label to the square and fix its
own key bit. The other processes' private replies are inaccessible.
[PrivateChoice](PrivateChoice.lean) can keep making guesses for other
unspent slots wrong. The process sees at most one matching of its own
square, with the choice made before seeing the face. The decision must
therefore be constant on each of that matching's two pairs. The third
geometric fact gives the contradiction in [OracleBound](OracleBound.lean).

## Why the verifier $X$ fails alone

[VerifierBound](VerifierBound.lean) proves by induction on local tree
depth that no configuration with agreement has two possible decisions.
At a last split the classification above forces a split by $w$. After
all the silent marks every tree has strictly smaller depth. From here
the induction hypothesis applies also to trees with modified stopping
rules, whenever agreement can be proved.

1. **Stop before redemption.** Fix $d$ and compare the two first
   values of $w$. Until a redemption on the disputed instance, the
   processes cannot tell them apart. No process may finish. A rejected
   redemption would spend a slot with an identical reply and leave
   at most $n-1$ informative slots, contradicting [Charge](Charge.lean).
   Stop each process immediately before its first redemption and use
   the proposed role and face as its local output. In any completed
   stopped run, two proposals for one role would break the instance
   with a common reply to the second caller. Hence the roles form a
   permutation, all are reserved, and all proposed faces come from one
   label. A singleton reservation makes that label unique.
   [Payments](Payments.lean) and [Stop](Stop.lean) also let us complete
   any partial stopped run.
2. **Lock a face.** Once some role is reserved, each local output
   determines the face for that reserved role. Indeed the reservation
   fixes a block, and labels in the block with any common output face
   are adjacent or equal, so have the same face for the reserved role.
   A binary test of that face gives agreement on each run. Induction
   forces the answer to be independent of the run. This is
   [Projection](Projection.lean).
3. **Stop earlier.** Before the first reservation, run everyone to
   the brink of their next access to this instance. All must be about
   to reserve, since a new mark breaks the instance and an unreserved
   redemption fails. These reservations again permute the roles and
   specify one *early label*, independently of $d$. If even one
   process is poised to reserve, its reservation can be moved before
   the remaining steps elsewhere. The locked face for each of the two
   challenges then determines a unique early label.
   [First](First.lean) and [Front](Front.lean) justify this exchange.
4. **Separate possible branches.** If the early label is fixed to $L$,
   take the first reservation in any run. Its locked face implies that
   the final label of a completed stopped run is at distance at most
   one from $L$ for the chosen $d$. Thus two early labels at distance
   greater than three can be distinguished by **each** proposed
   redemption. A common proposal would give a path of length at most
   three via the two final labels. See [Radius](Radius.lean).
5. **Rule out an early split.** At a last branch with different early
   labels, everyone must still be poised elsewhere. For each pair of
   different branch labels choose a separating challenge and a binary
   test as above. These tests may use different continuations, but
   preserve all pending calls and the states of their targets. This
   is exactly the generality of [Forks](Forks.lean). Classification
   forces another fresh $X$ and at most two branch labels, determined
   by the new first $w$. Now a **single** challenge separates the two.
   The stopped tests give a shorter bivalent computation with agreement,
   impossible by induction. Hence the early label is fixed.
   See [Descent](Descent.lean).
6. **Rule out a fixed label.** Choose a first name with $w=1$ and
   a label far from this fixed label for its own challenge. Let that
   process run alone after just its mark. Through the first proposed
   redemption its view is the same as if all marks had been made.
   The proposed face must fit its own label. Otherwise the redemption
   returns zero, and we can insert every other silent mark now.
   Compare with the all-marks run with first $w=0$ and the same $d$.
   The private states coincide, the decisions must differ, and at most
   $n-1$ informative slots remain. This is impossible by the freezing
   argument. But the required face contradicts the distance bound of
   step 4. See [Lone](Lone.lean) and [VerifierBound](VerifierBound.lean).
