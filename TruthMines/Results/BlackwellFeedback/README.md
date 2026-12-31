# Feedback strictly helps zero-error exchange on Blackwell's channel

In each use, both terminals choose a bit and both receive its AND with the opposite bit. The two messages vary independently over a Cartesian product. Decoding must be right for **every** pair, with a single fixed block length. The units below are bits per use in each direction.

In `TruthMines.Results.BlackwellFeedback` ([Statement.lean](Statement.lean), [Solution.lean](Solution.lean)) the main results are

* `feedback_achievable` and `feedback_lower` in [Achieve.lean](Achieve.lean) give **0.5972** with feedback, using the shared `Talk` and [`ZeroErrorAchievable`](../../Core/InformationTheory/BinaryMultiplyingChannel/RateDefinitions.lean) of the [adaptive converse](../BlackwellPerfect/Capacity.lean).
* `noFeedbackCapacity_le` and `feedback_gain` in [Separation.lean](Separation.lean) give the sharp nonadaptive upper bound **log₂(3/2)** and a strictly positive gain **greater than 0.0122**. A nonadaptive encoder chooses a whole word from its message. Injectivity of the output in each argument with the other fixed expresses perfect decoding. [`NoFeedback.protocol`](../../Core/InformationTheory/BinaryMultiplyingChannel/Rates.lean) implements these codes in the adaptive model.

[Van Overveld (1991), p. 98](https://pure.tue.nl/ws/files/3509975/345254.pdf#page=106) discusses fixed-length zero-error codes with adaptation. [Bloemen (1996), §2.7](https://pure.tue.nl/ws/portalfiles/portal/1340998/463500.pdf#page=61) distinguishes this model from zero error at variable length. For nonadaptive codes, [Tolhuizen (2000)](https://doi.org/10.1109/18.841182) achieved log₂(3/2), and [Fang and Huang (2026), Theorem 1.1](https://arxiv.org/abs/2609.01483) proved the matching upper bound on cancellative pairs. We give a Lean proof of that upper bound to make the separation self-contained. The adaptive optimum remains open, between 0.5972 and 0.623.

## An adaptive protocol that improves its own rate

Suppose a perfect exchange of rate at least r is already available. Choose a threshold w ≤ 1/2, an integer m and a budget k = (2−w)m. Each message is an m-element subset of 3m positions. First both terminals send zeros at their own positions and ones elsewhere. After 3m uses, both know the union U of their sets. Let i = 2m−|U| be their intersection size. Each terminal can recover the other set from its own set, U and the intersection.

* **Small union.** If |U| ≤ k, test membership in the intersection by sending the two membership bits simultaneously at each position of U. The output supplies the answer. Pad to the common length.
* **Large union.** Now i < wm. Given U and one's own set, there are at most D = binom(m,i) possibilities for the opposite message. This branch is paid for by the previous perfect exchange.

For the second branch, let M = binom(3m,m) and let C be the alphabet obtained by repeating the previous exchange for k uses. Choose a coloring of the M messages by C such that every candidate list contains at most L messages of any one color. To see existence, a bad event consists of a list and L+1 distinct entries all of one color. Each fixed tuple is monochromatic in a fraction |C|⁻ᴸ of colorings. Hence

    M D^(L+1) < |C|^L

suffices. [Lists.lean](Lists.lean) proves this by counting. The coloring may depend on the public U. There is no random seed or probability of failure in the resulting code.

After the color exchange, each receiver sends a request specifying one coordinate that distinguishes each pair of remaining candidates. Its partner answers with the corresponding bits. Both rounds use time division. The length bound includes the requests in both directions and the answers in both directions. [Resolve.lean](Resolve.lean) proves correctness on the promised lists, and [Union.lean](Union.lean) assembles the branches, including continuations on unreachable histories.

## Finite accounting

Take L = 100000 and m = 10⁸ t. The positive integer t is a multiple of the previous block length and is large enough that (3m)^(L²) ≤ 2ᵗ, L² ≤ t and 3m+1 ≤ 2ᵗ. [Width.lean](Width.lean) supplies a finite witness. The total length is 3m+k+4t. With h₂ denoting binary entropy, sufficient conditions for a new rate s are

    h₂(w) + 0.00005 ≤ r (2−w)
    s (5−w+0.00000004) ≤ 3 log₂ 3 − 2 − 0.00000001.

The first pays for the union bound using D ≤ 2^(m h₂(w)). The second uses M ≥ 3^(3m)/(2^(2m)(3m+1)). [Rates.lean](Rates.lean) checks the steps with integer logarithm certificates.

| r | w | s |
| ---: | ---: | ---: |
| 0.5 | 0.270 | 0.582 |
| 0.582 | 0.365 | 0.594 |
| 0.594 | 0.382 | 0.5965 |
| 0.5965 | 0.386 | 0.597 |
| 0.597 | 0.387 | 0.5972 |

This is an existence proof with very large block lengths. Repeating the final exchange gives unbounded lengths.

## Nonadaptive comparison

Represent an input by its set of zero coordinates. With the first set fixed, the opposite set is determined by its difference with the first. Apply the scaled vacant-mask construction from [Sandglass](../Sandglass/README.md) with insertion odds two. Write a and b for the conditional probabilities that a coordinate is absent from the respective sets given a mask omitting the coordinate. Let φ(z) = (1+z) ln(1+z) − z ln z and h denote binary entropy in nats.

[Scalar.lean](Scalar.lean) proves φ(2b) ≥ h(b)+2b ln 2. Multiplying by a and averaging gives H(B|mask) plus the expected mask size times ln 2 at most H(mask|A). The entropy tangent at 1/3 bounds H(mask) by n ln(3/2) plus this same size term. Combine with the swapped inequality and the chain rule. [Cancellative.lean](Cancellative.lean) obtains ln |A| + ln |B| ≤ 2n ln(3/2) for arbitrary finite nonempty alphabets.
