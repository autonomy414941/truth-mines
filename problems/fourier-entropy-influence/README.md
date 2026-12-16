# Friedgut–Kalai Fourier entropy–influence conjecture

Status: open

## Target

Is there an absolute C such that every Boolean sign function on the fair cube satisfies H(p) ≤ C I, for p(S) = f̂(S)², H the Shannon entropy in bits and I = E |S|? See [the problem and bibliography](https://teorth.github.io/optimizationproblems/constants/71a.html). Seek a proof or counterexample in full generality.

## Central gap

On high tensor powers, almost all spectral mass lies on about 2^(mH) labels of weight mI to leading order. Can the exact dyadic Walsh transform of a sign realize this many almost equal entries at that weight? Use [Euclidean and arithmetic tensor geometry](https://github.com/openai/math/blob/main/CONTENTS.md#family-379), in particular comparison of Archimedean error with a divisibility constraint on tensor powers. The geometry or arithmetic mechanism used in any submission must be proved internally.

## Ruled out

* Argument. The percolation paper [Shmalo](https://arxiv.org/abs/2609.15388) concerns special crossing events despite a general solution tag in one index. [Uyar](https://github.com/aliuyar1234/fourier-entropy-influence-lean4) covers threshold functions and disjoint compositions. [Potapov](https://arxiv.org/abs/2609.21563) treats flat nonzero spectra. None gives a bound for unrestricted Boolean signs.

## Next

Study 2-adic filtrations of the Walsh matrix and use tensor concentration to look for an approximate version of the granularity argument. Check whether rank comparison or geometric prices of shared labels can control leakage into high levels.

## Branch / PR

No submission yet.
