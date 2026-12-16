# Generalized trace reconstruction with few random coordinates

Status: open

## External question

[Rivkin, Valiant and Valiant, Section 1.1](https://arxiv.org/abs/2412.00674) ask whether strong lower bounds survive when all but k source probabilities are zero or one. Their unrestricted lower bound is exponential in the square root of n even for constant coordinate error. A generic sparse population guarantee pays for up to 2^k atoms.

## Strategy

Argument to test. Interpolate the variable positions of a competing cube with geometric linear statistics. For any target word, kill the farther of two possible projected values at each position. This leaves at most one competing word for a separate pairwise test. Bound the inverse of multiplication by a linear statistic directly by perturbed thinning, so that multiplying k factors costs only O(k² log n) in log samples in addition to the pairwise cost. Aim at unknown positions, arbitrary real probabilities and a reduction from the product model. A bound for arbitrary dependencies among the k positions would be stronger.

## Prior art

Initial reading checked Definition 1, Theorem 2 and Section 1.1 of the paper. No matching interpolation result found in web searches.

## Proof development

Lean. A multiplication operator on arbitrary trace statistics pulls a geometric bit sum through the deletion expectation. Nodes (1+n⁻⁴)^j give norm growth at most n³ for j≤n. Linear combinations implement Lagrange weights on unknown variable positions with loss n^O(k). For each candidate face and target x, iteratively annihilate one of the two bit slices with a squared normalized affine factor. Each factor preserves the expected value at x and nonnegativity on every source. This leaves at most one word for the nonnegative single-word test from the sparse population argument. The resulting probe grows as exp(O((log n)^131 + k² log n)).

Argument to finish. Index probes by candidate face and target. A probe for x bounds the mass deficit at x of any candidate fitting the empirical table. Sum over the true support, of size at most 2^k. Include independent Bernoulli coordinates explicitly in the theorem.
