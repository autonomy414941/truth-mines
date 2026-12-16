# Uniform zero-error gap for the agreement-or-erasure channel

Status: open

Two independent senders use letters from an arbitrary finite alphabet. The receiver gets the letter if they agree and a single erasure sign otherwise. [D’yachkov et al., §II.D and §III.C](https://arxiv.org/pdf/1701.06085#page=5) define the erasure MAC and study the rate for separating fixed-size subsets. The one-use entropy ceiling is 1.5 bits total at two users, by [PR 701](https://github.com/tomato414941/truth-mines/pull/701). Is the zero-error sum rate uniformly bounded away from this for every alphabet size? Target the unrestricted rectangular code problem, with a consequence for the paper’s two-item designs.

## Progress and revised strategy

**Lean.** The entropy argument with subprobabilities works. No extra positive atoms are needed. Pad the geometric means by four zeros, merge smallest pairs until four remain, and use compactness plus the strict four-symbol characterization. A separate rectangle argument and exponential weighting also check. For arbitrary choices of two letters per row, if E is the expected total number of exceptions in two independently chosen words, then the natural log of the number of ordered pairs is at most 1.027 n + 10 E. This uses [the binary adder bound](https://github.com/tomato414941/truth-mines/pull/671) and constant-output subrectangles retaining at least one eighth of a Cartesian product in one coordinate, independently of alphabet size.

**Argument in progress.** Replace the compactness step by an explicit estimate. For g the vector of geometric means write Z(t) = t(t−1/2)² and Q(t) = t(1−2t)(1−3t). Subtract 8(t−1/2)² from Q(t) above 1/2. The modified polynomial has nonnegative sum on every probability vector by merging to three points and applying Schur. The tangent at 1/2 for the erasure term should now give at least 0.15 (1 − ∑g + ∑Z(g)) of entropy deficit, controlling exceptions to the at most two letters with g > 1/3. Aim for an explicit alphabet-independent numerical rate gap.
