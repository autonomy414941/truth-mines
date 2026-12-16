# Optimal size across the short-overlap regimes

Status: open

## Target

Determine the leading asymptotic size S_1^k(q,n) for codes forbidding every overlap of length 1 through k, including the transition as h=n−k varies. Determine the first correction at least when h exceeds logarithmic size. See [Blackburn et al.](https://arxiv.org/abs/2211.10309v4), Theorem 2 and Sections V–VII, and [Stanovnik](https://doi.org/10.1007/s12190-025-02441-z), Sections 3 and 5.1. Their general bounds and constructions leave a constant-factor gap for small alphabets. The endpoint h=1 comes from the full non-overlap problem. [PR 649](https://github.com/tomato414941/truth-mines/pull/649) proves the finite envelope B_k q^n with B_k=k^k/(k+1)^(k+1), leaving sharpness for fixed alphabets open.

## Strategy

Argument pending verification. Try to prove S_1^k(q,n)/(B_k q^n)=1−q^(−h)+o(1) uniformly in h,q. For h above logarithmic size expect ratio 1−1/((q−1)k)+o(1/k). Establish a realization theorem for arbitrary integer profiles. For the upper bound work at the first positive root truncated at floor(k/2) and view products reaching a level in the second half as incoming mass. Each such level has mass at most d=qt−1. By the excess estimates of PR 635, an h-step interval can consume at most 1−q^(−h) times the remaining mass plus a small error. Pairs of two late indices have only O(h²d²) mass. For the lower bound evaluate the greedy digits at t=(1+1/k)/q. The early coefficients give geometric overshoot probabilities. To get the next term sum the bounds on the overshoot tails and optimize the full-root scale with a quadratic remainder.
