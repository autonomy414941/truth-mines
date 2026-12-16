# Population recovery from independent deletion traces

Status: open

## External question

[Narayanan, Theorem 1.2 and Section 1.2](https://arxiv.org/abs/2004.06828) gives a sample bound ε^(-2) exp(Õ(n^(1/3)) ℓ²) for ℓ-sparse populations of arbitrary binary strings and asks about improving the exponent. The lower bound of [Ban et al.](https://arxiv.org/abs/1904.05532) reaches n^Ω(ℓ) in a broad range. Target a quasipolynomial dependence on n for fixed support and the sharp support exponent up to logarithmic factors.

## Strategy

Argument to test. Interpolation by multiplying centered separating functions costs O(ℓ² polylog n) in log samples by the existing circular trace machinery. Investigate how to avoid paying twice for the support size. An end-to-end result must recover arbitrary real masses in total variation, uniformly without a minimum mass assumption.

## Prior art

Initial prior-art pass completed and located both papers. No earlier quasipolynomial sample result for arbitrary sparse populations found.

## Stronger target

Argument to test. Obtain a sample upper bound ε^(-2) exp(O(ℓ² (log n)^131)) using only empirical joint probabilities for the output length and O(ℓ (log n)^3) selected bits. Seek stability against every candidate distribution, including dense ones. Squared products of separating functions annihilate the positive side of a signed difference. Compress the opposite side to a bounded number of points while preserving all observed low-order statistics, then choose a point carrying significant mass. The decoder could use the whole probability simplex, eliminating subset search at the level of the feasibility problem. The quadratic dependence on support size in log samples remains a gap.
