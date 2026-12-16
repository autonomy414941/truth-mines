# Qubit depolarizing channel capacity

Status: open

Determine the threshold for positive unassisted quantum capacity of the memoryless qubit depolarizing channel ([Open Quantum Problems C11](https://openquantumproblems.com/p/C11)), using total nonidentity Pauli probability q and Bloch multiplier t=1−4q/3. Is the threshold 1/4?

## Baseline and approach

* Literature. [Goel, §§2–3,6](https://hexagonmath.org/2612.01781v1) proposes a tensor-power quadratic criterion for zero quantum capacity and a three-use violation at q=0.22139222. [Aharodni](https://github.com/qqhgdkktu/depolarizing-threshold) reports a sharp three-use ceiling near 0.22139222157712458. The Gaussian transfer from an operator witness to positive capacity is a separate preprint argument.
* Plan (unverified). Study higher tensor powers by pricing the two orientations of a transition with Hilbert norms, then compare the symmetrized cost to the gain. Seek an exact violation beyond the three-use ceiling or a tensor-stable upper bound. Distinguish finite operator claims from outside transfer results.
