# Simultaneous contention in wait-free set agreement

[**`TruthMines.Results.Interference.capacity`**](Solution.lean) (specified as `Claim.capacity` in [Statement.lean](Statement.lean)) gives sharp
contention thresholds for deterministic wait-free $k$-set agreement.
[**`TruthMines.Results.Interference.simultaneous`**](Solution.lean) (specified as `Claim.simultaneous` in [Statement.lean](Statement.lean)) locates the contention in a
**single reachable configuration**, even if every process can access every
object and the choice of which object to use depends on earlier replies.

## What counts as a race

Fix $n$ processes, a finite alphabet of more than $k$ possible proposals,
and any number of atomic objects. At each step a process chooses a single
object and two functions of its old state, an update and a private
continuation. All of these choices are determined by the process's
current private state. This is the read-modify-write (RMW) model in
[Statement.lean](Statement.lean). Neither object states nor private states need be
finite. A private step can use an identity update and ignore its reply.

Consider the processes whose very next operation is on an object $a$.
Apply either of the following tests to pairs of distinct processes in the
**same** configuration.

| Test | When a pair counts | $r$ |
| --- | --- | --- |
| Changing | Both operations would change $a$ if run next. Neither is a blind write. | 1 |
| Algebraic | The two updates fail all three global identities below. | 2 |

A blind write has both functions constant. Thus a read, an ordinary write,
or a compare-and-swap whose comparison already fails contributes nothing
to the changing test. For the algebraic test, the identities on functions
$f,g$ on the state space of $a$ are

$$
 f\circ g=g\circ f,\qquad f\circ g=f,\qquad g\circ f=g.
$$

One identity holding for all object states suffices to exclude this pair.
The chosen identity may differ between pairs. This is a global version of
the commutation and overwrite test. [Herlihy, Theorem 4](https://courses.csail.mit.edu/6.852/05/papers/p124-herlihy.pdf#page=11)
uses a pointwise test for three-process consensus. The algebraic theorem
here leaves open the case in which the applicable identity can also depend
on the state. The changing test explicitly uses the current state.

Count each process with at least one rival once. Equivalently, take the
largest group at $a$ in which each member has a rival in the group. The
**peak** for a test is the maximum of this count over all reachable states,
inputs and objects, with zero for no races. See [`Racing` and
`Limited`](Statement.lean).

## Sharp bounds

For either test a protocol with peak at most $c$ exists exactly when

$$
 n \le k\max(r,c).
$$

For $k>0$ the optimal peak is therefore zero if $n\le rk$ and
$\lceil n/k\rceil$ otherwise. The proof gives the following stronger
constraint on **every** solution. There are $s\le k$ different objects
and groups of sizes $m_1,\ldots,m_s\ge 2$ racing at those objects in one
configuration, with

$$
 \sum_{a=1}^s m_a + r k \;\ge\; n + r s.
$$

The groups are disjoint since each process has a unique next operation.
For instance, with $n=9$ and $k=3$ the changing test forces at least seven
processes at one object, eight across two, or nine across three. The two
tests may witness different configurations.

For the upper bound [Groups.lean](Groups.lean) assigns processes to $k$
groups. A group of capacity at most two uses a swap with an initially
empty location. Larger groups use a location that retains the first
proposal. Each process takes one step and decides the first proposal of
its group. Both the algorithm and the lower bound are checked.

## Relation to prior results

* [Dwork, Herlihy and Waarts, Theorem 4.1.4](https://cs.brown.edu/people/mph/DworkHW97/p779-dwork.pdf#page=16)
  force all $n$ processes to be poised at one variable for ordinary
  wait-free consensus. The changing test gives the $k$-set extension
  while excluding blind writes and calls with no immediate effect.
  The theorem here concerns the poised configuration. The paper's model
  also measures costs of overlapping invocation and response intervals.
* [Herlihy and Rajsbaum, §4](https://cs.brown.edu/people/mph/HerlihyR94/p324-herlihy.pdf#page=6)
  and [Set-Consensus Collections Are Decidable, Theorem 1](https://arxiv.org/pdf/1607.05635#page=6)
  bound agreement using objects with prescribed participation and
  output limits. A bound on simultaneous racers allows arbitrarily many
  participants over an object's lifetime. One process may call it many
  times. Neither the object type nor its total set of users determines
  which invocations actually race in a given state.
* At zero algebraic peak the lower bound gives $n\le 2k$. This covers
  the question about swap and readable swap in [Ovens, p. 3](https://arxiv.org/pdf/2305.06507v2#page=3).
  Reads commute with constant updates, and constant updates overwrite
  each other. The swap-only implication was already accounted for by
  earlier implementation and set-consensus results, as explained in
  [review of #561](https://github.com/tomato414941/truth-mines/pull/561#issuecomment-7761886014).
  The advance here is the simultaneous constraint with unrestricted
  object types and the sharp quantitative thresholds.

## Proof outline

All processes have their proposals before any steps. Safety requires
validity and at most $k$ distinct decisions on every finite execution.
Wait-freedom quantifies over infinite schedules and requires each process
scheduled infinitely often to decide. [Bound.lean](Bound.lean) derives
a uniform bound on active steps by finite branching. The formal proof
of the lower bound uses the following chain construction over
$\mathbb F_2$.

1. An execution cell consists of a product of input faces, a chronological
   log of completed batches of operations, and a pending batch. A completed
   batch with $m$ operations contributes $m-1$ dimensions. A pending
   batch contributes one per operation. A precedence in a batch means
   that the later operation erases the earlier one. Incomparable compatible
   operations commute on memory. A boundary term splits off a lower
   ideal, forgets an overwritten operation, drops a pending operation,
   or takes an input face. [Log.lean](Log.lean) proves that the double
   boundary cancels. In the mixed case the forgotten operation belongs
   in the earlier block precisely when some operation there is above it.
2. Execute a linear extension of each batch. Refining a completed batch
   preserves memory. Freeze any process whose input or private state
   could vary under refinement. Further batches use only unfrozen
   processes. [Budget.lean](Budget.lean) bounds the number frozen by
   $r$ times the completed dimension, including the input faces. A
   nonsingleton batch always costs at most twice its dimension. For
   charge one, one participant in every batch must have a fixed reply
   and never be deleted.
3. [Piece.lean](Piece.lean) filters by the number of completed batches
   and then by decreasing completed dimension. At a fixed level only
   deletion of pending operations remains. This is the augmented
   simplicial boundary on sets of pairwise compatible poised operations.
   If each required cycle fills there, the lifted fillings move the
   input chains to terminal chains. Cone from fixed decisions to label
   those chains. Every label set has one joint witness execution.
   The existing [input-box obstruction](../../Core/Distributed/ExecutionCells/Boxes.lean)
   then contradicts safety.
4. Thus [Critical.lean](Critical.lean) finds a reachable state in which,
   after excluding $f$ processes, all remaining processes are active and
   the compatibility complex has nonzero reduced homology in degree
   $j-1$ with $f+rj\le rk$. [Dominate.lean](Dominate.lean) uses
   [Meshulam's edge deletion and explosion argument](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p27/pdf/#page=5)
   to find $j$ disjoint conflict pairs whose endpoints collectively
   have a conflict with every remaining process. So all of them race
   at at most $j$ locations.
5. [Changing.lean](Changing.lean) labels a call with no effect as passive
   unless it is a blind write. Per location a compatible batch consists
   of passive calls, at most one other nonblind update, then blind writes
   in process order. The last participant there has an invariant reply.
   [Algebraic.lean](Algebraic.lean) instead uses global overwrite
   precedence with ties broken by process and allows arbitrary replies.
   Both labelings erase to exactly the original program steps.
