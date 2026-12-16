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

## Progress
**Lean, PR #585.** Necessity for the two-shot case is proved for arbitrary deterministic types (including infinite alphabets). Stop each process before its second access to a critical instance. Simulate all other steps from hypothetical first replies. Serial releases define a prefix rule. An observer that has exhausted its quota on this instance forces local distinguishability for every compatible physical history. If full choices lie in different components of the safe-vector graph, the simulated steps solve consensus with strictly fewer remaining steps. Iterate. This argument also allows a log object for each proper subset missing a specified process.

For the converse, orders prefixed by each possible leader and the election timing property are now checked. If someone finishes the election before someone else starts it, all leaders agree. Otherwise all orders can be recovered. Adjacent safe vectors share one coordinate, so a helper excluding that process can choose the side. Lean checks the walk protocol, including preservation of unanimous inputs for any subset of participants. A finite uniform walk bound suffices even for infinite replies because the case of all first calls before all seconds gives only finitely many tuples.

Lean now verifies the whole relative equivalence for all finite process counts at least two. The execution tape checks the interleavings of the publication, election, selection and decoding stages. The final snapshot determines the winner by restricting its potential histories to a single available prefix or the complete graph case. Checked the physical quota on every local branch.

## Next
Investigate unrestricted repeated access. [Chandra et al., §5](https://courses.csail.mit.edu/6.852/08/papers/CHJT.pdf#page=17) eliminate smaller consensus helpers when accesses to remaining types are unrestricted but have one physical actor execute two virtual processes, so there is no immediate physical two-shot conclusion. For unbounded access, try to replace the background by proper-subset helpers between successive calls, handling interaction with future replies. A task simulator cannot automatically be used as an online implementation. Start by analyzing two real processes.

## Branch / PR
[two-shot-hierarchy, PR #585](https://github.com/tomato414941/truth-mines/pull/585) submitted.
