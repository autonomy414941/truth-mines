# The one-way endpoints for cancellative pairs

For any two cancellative families F,G on an n-element set,

    |F|^42 |G|^101 ≤ 2^(101n).

The result applies in both orders. In the nonadaptive zero-error region of Blackwell's binary multiplying channel, if the second rate is 1−d bits per use, the first is **at most (101/42)d**. Time division gives d. Thus the order at the endpoint is linear. The exact coefficient remains open.

The public results live in `TruthMines.Results.CancellativeRegion` ([Statement.lean](Statement.lean), [Solution.lean](Solution.lean)): `corner_bound_nat` (including empty families) and `corner_bound` (the logarithmic version, proved via [Corner.lean](Corner.lean)), and `no_feedback_corner`. The latter uses injectivity of the common output for every fixed opposite message in each direction, the shared [`NoFeedback` definition](../../Core/InformationTheory/BinaryMultiplyingChannel/RateDefinitions.lean).

## Context

[Tolhuizen (2000)](https://doi.org/10.1109/18.841182) constructed nonadaptive zero-error rate pairs, including the symmetric pair of rate log₂(3/2). [Gu and Shayevitz (2021), Theorems 2 and 4](https://www.mdpi.com/1099-4300/23/11/1518) give outer and inner bounds for discrete memoryless two-way channels. The sharp product bound of [Fang and Huang (2026), Theorem 1.1](https://arxiv.org/abs/2609.01483) gives R₁+R₂ ≤ log₂(9/4). That line leaves a positive allowance for R₁ as R₂ tends to one.

If G has size 2^((1−d)n), erasing any member of F must leave G distinguishable, so every member of F has size at most dn. Counting all sets up to that size would only give R₁ ≤ h₂(d) for d ≤ 1/2. Even the independent-input vanishing-error region contains (h₂(d)/2,1−d). The finite slope here uses zero error and the fixed input words.

## The weighted inequality

Say that F decodes against G if, for every fixed b in G, the difference a ∖ b determines a in F. A cancellative pair has this property in both directions. The following bound needs it in **one direction**.

For X(x) = ∑_{a∈F} x^|a| and Y(y) = ∑_{b∈G} y^|b|, take t ≥ 1, 0 ≤ x ≤ 1 and y ≥ 0. Then

    X(x)^t Y(y) ≤ max(1+y, (1+x)^t (1+y/2^t))^n.

[Weighted.lean](Weighted.lean) proves this as `Decodes.enumerators`. Its multivariate version `Decodes.weighted` permits distinct weights xᵢ,yᵢ at every position and takes the product of the corresponding maxima.

To prove it, split at a coordinate and delete it from all sets. Let a,b be the resulting zero and one slice weights of F and c,d those of G. Write M = max(a,b), S = a+b. With K the bound on the remaining coordinates, induction gives

    M^t c ≤ K,    S^t d ≤ K.

Indeed each slice of F decodes against the zero slice of G. Against the one slice, even the union of both slices must decode, and the two slices must be disjoint if the one slice of G is nonempty. These are the set-theoretic steps in [CancellativeFamily.lean](../../Core/Combinatorics/CancellativeFamily.lean).

For M > 0 write S = (1+q)M with q ∈ [0,1]. Then

    (a+xb)/M ≤ 1+qx
    (a+xb)/S ≤ (1+qx)/(1+q) ≤ 1−q + q(1+x)/2.

Raise both estimates to t and use convexity to interpolate the endpoint values. Add the second estimate with weight y to the first. [Interpolation.lean](Interpolation.lean) checks that the two endpoints give exactly the claimed factors.

## From weights to rates

Now require decoding also in the reverse direction. Let m be the largest size of a member of F. Projection gives m ≤ n−log₂ |G|. Use t = 7/4, x = 449/1600 and y = 1. The factor is 2 and x^6 ≥ 2^(−11), both checked by integer powers. Since X(x) ≥ |F| x^m, we get

    log₂ |F| ≤ (4/7)(n−log₂ |G|) + (11/6)m
             ≤ (101/42)(n−log₂ |G|).

Taking the zero coordinates of a fixed input word as its set turns the AND output into the union of the two zero sets. With one message fixed, this union is determined by the opposite difference. This gives the channel statement at every block length.
