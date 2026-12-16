# Quasipolynomial worst-case slice-deletion reconstruction in arbitrary dimension

Status: open

## Target

Recover every binary n by ... by n array in d dimensions from independent traces formed by deleting each slice independently. Seek a quasipolynomial bound for all fixed d and explicit dimension dependence. [Zhong and Zhang, Theorem 1.1(2)-(3)](https://arxiv.org/abs/2407.11795) give exp(O(n^(5/9) (log n)^(5/2))) for cubes and exp(O(n^(3/5) log n)) for fixed d at least four. [PR 674](https://github.com/tomato414941/truth-mines/pull/674) concerns only the two-dimensional case.

## Plan

Argument to test. Represent a trace by applying independent ordered sublists of the index set, one on each axis, shared by every other axis. Use a recursive class of triangular states on the whole tuple of masks. A new axis can use the statistic on a lower-dimensional slice as its initial mark. This needs a product-stable class for the entire inner family, not a norm bound on the final inverse alone. Track the decreasing aperture required by common masks on every level, and the loss of the initial gap when this step is iterated. Prove the joint inverse unbiased on the observed array, including empty slices, without revealing hidden indices.

## Progress

Literature and registry check in progress.
