# Unbounded failure of robustness at two shots

Two fixed finite deterministic types have individual two-shot consensus
numbers **one** and **two**, yet together they solve wait-free binary
consensus for **every** finite process count. All operations of either
type are available to every process. There are no ports or caller tests.

See [`separation`](Solution.lean) for the combined theorem and
[`CanSolve`](Statement.lean) for the resource convention. We use the
[deterministic schedule model](../TwoShot/Machine.lean). Each physical
process can make at most two calls to **each instance**. There is no
bound on how many instances can be supplied. Initialization is free.
Atomic register snapshots and writes are available. The predicate
`Ordinary` forbids all log-helper instructions on every branch. The
construction only consults a single bit of each snapshot.

## Motivation and scope

[Nguyen and Sutra, PODC 2025, pp. 477–479, 486](https://hal.science/hal-05472541/document)
use the per-process two-shot convention and characterize the types
solving two-process consensus. Their motivation is the robustness
question for the consensus hierarchy. The example here answers the
composition question negatively in that bounded-use setting, with an
unbounded gap. Even the same two object types work for every process
count. For comparison, [Herlihy and Ruppert, Theorem 3.5](https://cs.brown.edu/~mph/HerlihyRu00/focs.pdf)
exclude boosting deterministic one-shot types.

[Moran and Rappoport](https://www.researchgate.net/publication/221233743_On_the_robustness_of_h_m_r_Preliminary_version)
obtain nonrobustness for hard-wired objects where a process is limited
to one fixed port per instance. Here there is no restriction on the
choice of operations. The restriction counts calls to an instance,
regardless of their arguments. [Kleinberg and Mullainathan](https://ecommons.cornell.edu/entities/publication/060c9c07-8520-4350-9611-bec49f424a25)
study resource bounds on the **number of copies** available.
The impossibilities here allow an arbitrary bank of copies.

The theorem concerns a genuine restriction of [Jayanti's hierarchy
with registers and many copies](https://courses.csail.mit.edu/6.852/03/papers/p592-jayanti.pdf).
The restriction matters. With enough calls a single process can advance
the gate to the permanent phase by itself. This example leaves general
unrestricted-use robustness open.

## Objects

Both tables are given in [Statement.lean](Statement.lean).

* **Gate** has nine states and four operations. A mark of bit `b`
  returns false. It stores the first bit forever and counts marks,
  saturating at three. A probe of bit `b` returns `b` before two marks.
  At two marks a false probe returns the winner and spoils subsequent
  true probes, which then return false. An unspoiled true probe returns
  the winner. From three marks on every probe returns the winner.
* **Pair** has four states. Its only argument is a bit. The first two
  callers get the first argument. After the second call the instance
  forgets the bit and always returns false.

## Why the individual bounds hold

[Restrict.lean](Restrict.lean) embeds schedules of a smaller group,
keeping the other processes idle. This step uses the prohibition on
log helpers. We then apply the necessary [single-object test](../TwoShot/Test.lean)
to the smaller group. The necessary direction allows helpers, so it
applies a fortiori to the smaller register protocol.

For a gate shared by two processes, [Observer.lean](Observer.lean) and
[Forced.lean](Forced.lean) rule out every opening pair and initialization
except opposite marks on an empty gate. In particular we compare an
observer's solo call both to going second and to going first followed
by a hidden call. Identical state and observer response suffice for a
contradiction. With opposite marks, a lone announcement forces a probe
of the announcing process's own mark bit. Otherwise that process cannot
tell whether the opposite mark came first and stayed unannounced.

After both marks, the only possible safe vectors are the two diagonal
pairs of probes. In a mixed pair the false probe can go first and spoil
the true probe, leaving the true prober unable to tell the two orders
apart. The two diagonals share no coordinate. The two orders of releasing
the first replies force different diagonals, in violation of connectivity.
[Diagonal.lean](Diagonal.lean) formalizes this argument.

For the pair type the state after two calls is independent of their
order in every possible initial state. A third process cannot distinguish
opposite first teams if those first two responses stay hidden.
[Lower.lean](Lower.lean) gives both impossibilities.

## The mixed tournament

Fix an order of the processes. A round pits the first process (captain,
team true) against the remainder (team false). The latter first agree
on one proposal by the same construction recursively, on disjoint
instances. The captain need not wait for them. Each process publishes
its team's agreed bit and marks its team on the round's gate.

There is one fresh pair instance between the captain and each challenger.
The captain votes true in all its matches. Each challenger votes false
in just its own match. Each process probes the gate with the conjunction
of its match results, then returns the bit published by the team named
in the response.

A true probe requires the captain's earlier mark. A false probe requires
an earlier mark by a challenger who got false. If the two probe bits
differ, the true prober must be a challenger distinct from that false
voter, since a true result for the captain would require all matches to
return true. Thus by the later probe three distinct marks have occurred.
In particular, with one mark a process probes its own team, and with
two marks a true probe can never have been spoiled. Every probe returns
the team of the first mark.

[Budget.lean](Budget.lean) checks per-instance usage syntactically,
[Layer.lean](Layer.lean) decomposes an arbitrary interleaving into the
recursive and outer work, and [Pair.lean](Pair.lean) through
[Gate.lean](Gate.lean) verify the timing argument on that same schedule.
[Tournament.lean](Tournament.lean) establishes agreement and validity,
including prefixes in which some processes stop. The construction uses
one gate per round, one pair instance per unordered pair, and two
register bits per round.
