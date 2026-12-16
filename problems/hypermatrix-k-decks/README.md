# Dimension-independent exponent for ordinary and principal hypermatrix decks

Status: solved

## Target

Solve [Zhong and Zhang, Problem 1](https://arxiv.org/abs/2401.03906). For every fixed dimension d at least three, can every binary array of side n be reconstructed from the multiset of all subarrays of side k for k of order n^α with a common constant α < 1? Include principal decks, where the axes use the very same index set. Theorem 1.1 gives O_d(n^(d/(d+1))). Aim for n^(1/2+o(1)) including d = 2.

## Approach

Argument to test. Build a statistic with a gap at least exp(-polylog n) by the latest-anchor induction over a slice alphabet. Unlike reconstruction from random traces, ask that this statistic have small polynomial degree as a function of the Boolean indicators of retained indices. A function of degree k whose values are computed from the surviving array alone is determined on the full array by the k-deck. This works even when indicators on different axes coincide.

Argument to test. Enforce the degree condition through a bounded-error polynomial approximation of geometric weights z^j on 0 ≤ j ≤ n. The spectral disk guarantees that the phase squared is controlled by damping. Approximation on an ellipse should cost only sqrt(n) times a polylogarithmic factor in degree. Products add degrees. Each new axis should multiply the degree by at most a polylogarithmic factor.

Literature. The primary paper explicitly poses both deck questions together and gives a separate sufficient question on peak polynomials. This approach targets the decks directly. No competing solution found in the initial literature scan. GitHub searches were partly rate limited and OpenAlex rate limited the registry search.

## Progress

Lean. For every allowable weight z at rank one and aperture at most 1/4, every n ≥ 4 and L ≥ 3+log n, the function m ↦ z^m on 0 through n has a polynomial approximant of degree at most ceil(2 L sqrt n) and uniform error at most exp(-L). The proof uses the Cauchy formula between concentric circles, geometric remainders for both kernels, and symmetrization. For w of radius 1−t or 1/(1−t), the real part of (log z)(w+w⁻¹+2) is at most 6t². Taking t = 1/sqrt n bounds the exponential on this ellipse. The conclusion is stated as a degree bound under substitution of any Boolean linear length.

Argument to test. Restrict one group of axes at a time with a common mask. A monomial supported on j indices survives in exactly binom(n-j,k-j) members of the k-deck. Seek weights on submasks of the k surviving positions by triangular inversion. This would recover the full value for tests with degree at most k in each group separately. Use one group for the principal deck and d singleton groups for the ordinary deck.

Lean. For true and approximate values bounded by B at rank r, allow error r B exp(-L). Products multiply B and add ranks. Each history sum uses one indicator, one polynomial of the gap and a mark on the prefix. Approximate the aggregate after amplifying a first unequal slice, then normalize. The degree grows by at most (log n)^4 per axis. The gap stays positive with L = (log n)^(132d).

Lean. The inversion described above works. Sum identical scores over the multiset of cards. The scores use only the retained positions in their visible order. This even handles any fixed partition of the axes into groups with one shared index set per group.

Lean. For every fixed d ≥ 1 and every α strictly between 1/2 and 1, hypermatrix_deck_reconstruction proves that at all sufficiently large n both ordinary and principal decks determine the full array at every card side length from ceil(4 sqrt(n) (log n)^(136d)) to n. The lower endpoint is at most n^α. This answers Problem 1. It leaves the separate peak-polynomial Problem 2 open. All 20 modules passed the compiled audit. Static checks passed. GitHub searches succeeded on the final pass, OpenAlex was still rate limited.

## Branch / PR

[Ready PR 682](https://github.com/tomato414941/truth-mines/pull/682)
