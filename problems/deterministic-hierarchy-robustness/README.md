# Robustness of deterministic consensus hierarchies
Status: open

## Target
[Jayanti's hierarchy with registers and multiple copies](https://courses.csail.mit.edu/6.852/03/papers/p592-jayanti.pdf). If deterministic wait-free binary consensus for n processes is solvable from objects drawn from a collection of total deterministic types plus shared registers, does one type from the collection suffice together with registers? Use arbitrary initial states and no access restrictions. Compare [Ruppert](https://www.eecs.yorku.ca/~eruppert/papers/dcn.pdf) on readable and read-modify-write types and the [Aspnes discussion](https://www.cs.yale.edu/homes/aspnes/pinewiki/WaitFreeHierarchy.html).

## Central gap
In a critical state every process is poised on one object. Deciding the first team from a local response may require multiple calls to it. Later steps may also use other object types. Need a reduction removing these other types or a counterexample.

## Ruled out
None yet.

## Next
Check the status and assumptions of the announced high gap arguments. Study the residual task after the first operation and whether the reconstruction of the decision can be localized to one object.

## Branch / PR
None.
