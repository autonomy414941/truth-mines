# Friedgut–Kalai Fourier entropy–influence conjecture

Status: open

## Target

Is there an absolute C such that every Boolean sign function on the fair cube satisfies H(p) ≤ C I, for p(S) = f̂(S)², H the Shannon entropy in bits and I = E |S|? See [the problem and bibliography](https://teorth.github.io/optimizationproblems/constants/71a.html). Seek a proof or counterexample in full generality.

## Central gap

On high tensor powers, almost all spectral mass lies on about 2^(mH) labels of weight mI to leading order. Can the exact dyadic Walsh transform of a sign realize this many almost equal entries at that weight? Use [Euclidean and arithmetic tensor geometry](https://github.com/openai/math/blob/main/CONTENTS.md#family-379), in particular comparison of Archimedean error with a divisibility constraint on tensor powers. The geometry or arithmetic mechanism used in any submission must be proved internally.

## Ruled out

* Argument. The percolation paper [Shmalo](https://arxiv.org/abs/2609.15388) concerns special crossing events despite a general solution tag in one index. [Uyar](https://github.com/aliuyar1234/fourier-entropy-influence-lean4) covers threshold functions and disjoint compositions. [Potapov](https://arxiv.org/abs/2609.21563) treats flat nonzero spectra. None gives a bound for unrestricted Boolean signs.

* Argument. Small spectral tail mass is insufficient to control the derivative matrix. On weight-d derivative rows a frequency of weight j occurs in binom(j,d) rows, amplifying the squared Frobenius error.
* Argument. The Walsh conjugate U of the sign diagonal has normalized entry entropy log₂ N + H and moving bit tests through U costs total commutator rank N I. A rank-only inequality for arbitrary involutions fails. Mix two equal blocks of coordinate unit vectors by off-diagonal normalized Hadamard matrices and fix their complement. Each bit test has commutator rank two but the sum of row entropies grows like dimension times log dimension.

## Next

Test whether the joint structure of all bit defects or an integral filtration avoids the separate rank obstruction. In particular the initial projections of all commutators are simultaneously diagonal in Walsh coordinates.

## Branch / PR

No submission. Pausing to examine an arithmetic tensor construction for private information retrieval.

## Current strategy

Attempt the unrestricted conjecture via a finite multiscale argument
using all characters together. View the information revealed about
a random frequency by noisy or partial input measurements as a
function of scale. Seek a total bound paid for by the expected
number of frequencies hit, exploiting the exact unit modulus of the
sign function. Also check the unrestricted min-entropy problem,
whose solution would itself directly answer an external open problem.
