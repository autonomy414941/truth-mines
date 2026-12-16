# Quasipolynomial worst-case slice-deletion reconstruction in arbitrary dimension

Status: solved

## Target

Recover every binary n by ... by n array in d dimensions from independent traces formed by deleting each slice independently. Seek a quasipolynomial bound for all fixed d and explicit dimension dependence. [Zhong and Zhang, Theorem 1.1(2)-(3)](https://arxiv.org/abs/2407.11795) give exp(O(n^(5/9) (log n)^(5/2))) for cubes and exp(O(n^(3/5) log n)) for fixed d at least four. [PR 674](https://github.com/tomato414941/truth-mines/pull/674) concerns only the two-dimensional case.

## Plan

Argument to test. Represent a trace by applying independent ordered sublists of the index set, one on each axis, shared by every other axis. Use a recursive class of triangular states on the whole tuple of masks. A new axis can use the statistic on a lower-dimensional slice as its initial mark. This needs a product-stable class for the entire inner family, not a norm bound on the final inverse alone. Track the decreasing aperture required by common masks on every level, and the loss of the initial gap when this step is iterated. Prove the joint inverse unbiased on the observed array, including empty slices, without revealing hidden indices.

## Progress

Literature. The prior-art survey agrees with the comparison above and returned no competing bound in general dimension. OpenAlex rate limited the registry search.

Lean. A tensor is a nested list terminating in a bit. A mask is a tuple of ordered index lists, with a product deletion distribution. The joint inverse on masks is unbiased. It can be evaluated from the visible array alone. The key alignment identity handles an empty axis by observing that every subsequent test is constant for all deeper masks.

Lean. The matrix triangular recurrence now accepts a graded family of coefficient functions closed under rank enlargement, conjugation and multiplication. Iterating this gives admissible functions of an entire tuple of masks. For an incoming product count M, the next axis receives RM with R of order (log n)^3. The aperture decreases by R at each step. An improved scale inequality removes any need for M to be bounded by n.

Lean. The normalized joint inverse in the inner axes is a bounded linear functional on the coefficient class. Applying it leaves a one-axis scalar triangular state. This gives a dimension induction for the inverse bound. In a separate induction for separation, normalize each statistic on the full slice alphabet, use it as the initial mark at the first differing slice, and prove that the resulting aggregate satisfies the new degree bound.

Lean. For every fixed deletion probability in (0,1), at all sufficiently large n simultaneously for all dimensions d ≥ 1, hypermatrix_trace_reconstruction gives a deterministic decoder from at most exp(15 (log n)^(2d²+134d)) independent traces with worst-case failure at most exp(-n^d). The side length threshold is independent of dimension. This bounds samples only. All 23 changed and 12 downstream modules passed the compiled audit. Static checks passed.

## Branch / PR

[Ready PR 677](https://github.com/tomato414941/truth-mines/pull/677)
