# Qubit depolarizing channel capacity

Status: open

Determine the threshold for positive unassisted quantum capacity of the memoryless qubit depolarizing channel ([Open Quantum Problems C11](https://openquantumproblems.com/p/C11)), using total nonidentity Pauli probability q and Bloch multiplier t=1−4q/3. Is the threshold 1/4?

## Baseline and approach

* Literature. [Goel, §§2–3,6](https://hexagonmath.org/2612.01781v1) proposes a tensor-power quadratic criterion for zero quantum capacity and a three-use violation at q=0.22139222. [Aharodni](https://github.com/qqhgdkktu/depolarizing-threshold) reports a sharp three-use ceiling near 0.22139222157712458. The Gaussian transfer from an operator witness to positive capacity is a separate preprint argument.
* Plan (unverified). Study higher tensor powers by pricing the two orientations of a transition with Hilbert norms, then compare the symmetrized cost to the gain. Seek an exact violation beyond the three-use ceiling or a tensor-stable upper bound. Distinguish finite operator claims from outside transfer results.

## Collective inputs and a converse route

* Computation. At the reported three-use crossing I found no improvement by general real or parity-restricted optimization through 7 uses or complex optimization through 6. The second variation at the optimum tensored with a spectator admits an explicit Hilbert-space test, splitting the two orientations by output spectral ratios (see log). No positive direction in the sampled cases, including sums of two optimum block observables. A permutation compression using Gelfand–Tsetlin matrices tests collective logical Dicke pairs on m identical triples. One excitation against two at m=2,…,10 gives twice Goel's ratio from 0.935296 to 0.982198, still below 1. No global exclusion follows.
* Argument. The [Lyu–He subspace comparison](https://arxiv.org/abs/2612.20408) suggests comparing stabilizers to self-dual random-subspace noise. Full less-noisy domination of the depolarizing law by such flagged noise fails strictly below q=1/4. The tangent at prior (3,3,1,1)/8 exchanging the first two masses has normalized Fisher information 1/2 after averaging the flag law over Pauli permutations. The actual four-letter symmetric channel gives 3t²/(2+t)>1/2. This prior is also visible in [Iyer et al., §4.2](https://arxiv.org/abs/2612.21041).
* New approach (argument, missing inequality). Price Pauli-character predictions on isotropic supports with a compatible-pair kernel. If the tensor inequality in the log holds even slightly above t=2/3, the stabilizer threshold is strictly below cloning. At t=1/√2 it would separate stabilizers from the unrestricted threshold using the preprint lower bound. Numerical tests pass through all connected simple graphs up to six vertices and a sample up to eleven. A positive-coefficient polynomial relaxation does not suffice at one natural parameter.
* Other direction. Compare the receiver and environment using correlated pure or randomized signal pairs. [Mergen, §§IV–VI](https://www.gokhanmergen.com/agentic-information-theory/papers/qubit-private-quantum-gap.pdf) already gives a private threshold 0.22662194 via random common biases. An advantage for mixed signal states need not transfer to unassisted quantum capacity.

## Tensor-power converse and threshold

* Independent check (argument and computation). At the prior (3,3,1,1)/8 and tangent (1,−1,0,0), the input Fisher information is 16/3. The three binary pair partitions give 0,4,4, so their normalized average is 1/2. The noisy four-letter law gives 3t²/(2+t), strictly larger for t>2/3. Rational recomputation at t=2/3 and 7/10 agrees. Full less-noisy domination cannot prove a new upper bound.
* Plan (argument to test). Given the extensive small-block searches, seek a proof by relating receiver and environment tangent norms, with special attention to a converse for arbitrary entangled block inputs. Explore singular limits that could instead yield violations arbitrarily near cloning. This directly targets the unrestricted positive-capacity threshold.
