# Robustness of deterministic consensus hierarchies
Status: open

## Target
[Jayanti's hierarchy with registers and multiple copies](https://courses.csail.mit.edu/6.852/03/papers/p592-jayanti.pdf). If deterministic wait-free binary consensus for n processes is solvable from objects drawn from a collection of total deterministic types plus shared registers, does one type from the collection suffice together with registers? Use arbitrary initial states and no access restrictions. Compare [Ruppert](https://www.eecs.yorku.ca/~eruppert/papers/dcn.pdf) on readable and read-modify-write types and the [Aspnes discussion](https://www.cs.yale.edu/homes/aspnes/pinewiki/WaitFreeHierarchy.html).

## Central gap
In a critical state every process is poised on one object. Deciding the first team from a local response may require multiple calls to it. Later steps may also use other object types. Need a reduction removing these other types or a counterexample.

[Nguyen and Sutra, PODC 2025, pp. 478, 486](https://hal.science/hal-05472541/document) explicitly describe robustness as open and give an exact characterization for two processes with two shots. Aim now for a characterization for **arbitrary n** with each process allowed at most two calls per object. First work relative to helpers on proper subsets, then study removing the helpers. A quota per physical process must not be conflated with a quota per virtual port.

## Ruled out
* **Argument.** Cannot grant an online observer the exact sequence of released replies and ask it to choose the next probes centrally. Take an empty cell. The first mark stores a hidden bit. More marks do nothing. A silent pulse exposes the stored bit, the next pulse erases it permanently, pulses before a mark do nothing. A read sees a bit only during exposure. An observer that serializes announcements can assign the first responder the pulse and everyone else a read. For two real processes a critical pair must be two different marks on an empty cell, since a read or a no-op cannot be critical and any remaining two modifying calls are identical. In the two opposite orders, both private states are identical and only the hidden bit differs. Run both worlds in tandem. Until a pulse on that cell replies are identical. Run each process up to its pulse there, possible by wait-freedom, then run both pulses and the worlds coincide. Thus no such consensus is possible. This is a warning about the visibility assumptions of [Peterson, Bazzi and Neiger, §2](https://courses.csail.mit.edu/6.852/03/papers/p344-peterson.pdf#page=3), not a claim about their ambiguously indexed history notation.
* **Argument.** Private roles cannot be enforced by an unrestricted deterministic object. A lower bound based only on a worker not using other unclaimed roles fails in this model.

## Next
For two shots, simulate the interval between a first reply and the choice of a second query. A sequential order of releases of first replies gives a family of choices indexed by ordered prefixes. For a fixed complete tuple of first replies, consider the graph of safe vectors of second queries. Two vectors are adjacent if some process has the same choice. If the reachable vectors are disconnected, the other instances solve team consensus by deciding the component. Otherwise, reconcile alternative orders by interpolation in this graph. Before all first replies arrive use a common prefix order. Precompute candidate orders for each possible leader using separate helpers excluding that leader. Run an agreement protocol with one round per excluded actor, so any disagreement implies all processes have already posted their first replies.

## Branch / PR
None.
