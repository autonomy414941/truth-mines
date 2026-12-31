# The zero-error feedback corner of the binary multiplying channel

In each use two terminals send bits and both see their AND. Each input may depend on the sender's message and all preceding outputs. The two messages range over a full Cartesian product, and each receiver must decode the other message correctly for **every** pair after a fixed number of uses.

Let F(d) be the supremal forward rate when the reverse rate is at least 1−d, both in bits per use. The main result in [Solution.lean](Solution.lean) (specified in [Statement.lean](Statement.lean)) is `TruthMines.Results.BlackwellPulse.corner_limit`,

    lim    F(d) ln ln(1/d) / (d ln(1/d)) = 1.
    d ↓ 0

`boundary` uses the existing operational closure [ZeroErrorPair](../../Core/InformationTheory/BinaryMultiplyingChannel/RateDefinitions.lean), converting nats to bits. Every lower bound uses the same [Talk](../../Core/InformationTheory/BinaryMultiplyingChannel.lean) tree as the converse.

## Context and consequences

[Van Overveld (1991), pp. 97–98](https://pure.tue.nl/ws/files/3509975/345254.pdf#page=106) investigates the zero-error region with adaptation. [Bloemen (1996), §2.7](https://pure.tue.nl/ws/portalfiles/portal/1340998/463500.pdf#page=61) distinguishes fixed-length zero-error codes from variable-length strategies. The limit concerns only the former.

The three regimes have different leading orders. These comparisons follow from the limit and the linked bounds.

| Criterion at reverse rate 1−d | Forward rate, in bits per use |
| --- | --- |
| [Zero error without adaptation](../CancellativeRegion/README.md) | Between d and 101d/42 |
| Zero error with adaptation | Asymptotic to d ln(1/d) / ln ln(1/d) |
| [Vanishing error with adaptation](../BlackwellSharp/README.md) | Asymptotic to d ln(1/d) / (2 ln 2) |

In particular the multiplicative benefit of feedback at zero error tends to infinity, and the zero-error fraction of the vanishing-error rate tends to zero. The [symmetric feedback separation](../BlackwellFeedback/README.md) and [exclusion of a Shannon point](../BlackwellShannon/README.md) previously gave strict gaps at particular rates.

## Achievability by marking a column

The forward message is one of L columns. The reverse message has two parts.

* A binary matrix with t rows and L columns, every column containing at least one 1.
* One r-bit tag per row, chosen from all words except the all-zero word.

In each row, the first terminal sends ones except for a zero in its column. The second terminal sends the row and compares it with the output. On a match, it sends the ordinary tag with the first terminal listening. On the first mismatch, the changed bit identifies the column. The second terminal sends the reserved stop word in place of its tag. This happens for every message pair.

The first terminal can now restore that row by changing its selected bit back to one. All earlier rows were received exactly. For the remaining uses only the second terminal has data to send. The remaining rows, their ordinary tags and the single displaced tag fit into the time left. Thus [Rounds.lean](Rounds.lean) and [Matrix.lean](Matrix.lean) give a deterministic perfect exchange with

    n = t(L+r)+r,
    |A| = L,        |B| = (2^t−1)^L (2^r−1)^t.

For 2L ≤ 2^t and 2t ≤ 2^r, Bernoulli's inequality gives log₂ |B| ≥ n−r−2. [Finite.lean](Finite.lean) pads to length ⌈(r+2)/d⌉ by sending additional reverse bits, when the exchange fits. This step gives the estimate at all small deficits.

Write d = exp(−u) and fix 0 < c < 1. Take L = 2^m with m = ⌊cu / ln 2⌋, t=m+1 and r=⌈ln u / ln 2⌉+3. Then nd tends to zero and the forward rate is at least d log₂ L / (r+3). [Scale.lean](Scale.lean) and [Lower.lean](Lower.lean) prove the lower estimate with arbitrary leading constant below one.

## Converse by variable-order path weights

Fix a sufficiently large integer k and put p=1/k, D=1+p. Associate to each terminal a nonnegative path weight, initially one. A terminal sending zero does nothing to its weight. A terminal sending one multiplies it by an amplitude depending on the output. The k-th powers of the two allowed amplitudes sum to at most one. For each fixed local message, perfect decoding implies that the sum of final k-th powers over opposite messages is at most one.

Write P and Q for the final left and right weights. [Holder.lean](Holder.lean) gives

    (∑ P^(k−1) Q)^k ≤ |A|^(k−1) |B|.

The left amplitude is 2^(−p) on either output. Within a right private input history class at the current public history let y be the fraction sending one. The two right amplitudes are z and 1−z^k with

    z = 16/k   if |y−1/2| ≤ 1/k,
        3/4    otherwise.

Write C = 1/2−(16/k)^k. [Predictions.lean](Predictions.lean) establishes the following uniform inequalities for either left input.

    (1−y)^D + y^D z ≥ C,
    2^(p−1) ((1−y)^D + y^D (1−z^k)) ≥ C.

For the first inequality use x^D ≥ x−p. For the second, [Curvature.lean](Curvature.lean) proves

    2^p ((1−y)^D + y^D) ≥ 1 + p(y−1/2)^2.

Near the center, z^k is already small. Away from the center, the quadratic term covers the loss because 2(3/4)^k ≤ 1/k³ for large k.

The [path induction](../BlackwellShannon/Moments.lean) works separately for each fixed left message. Splitting a right class by its next input gives exactly the two terms in the corresponding inequality above. At a leaf the class has size at most one by perfect decoding. This yields ∑ P^(k−1) Q ≥ |A| |B|^D C^n. Combining with Hölder, [Converse.lean](Converse.lean) gives, in **nats**,

    ln |A| + k ln |B| ≤ nk (ln 2 + 4(16/k)^k).

Finally choose k = ⌈b u / ln u⌉ with b>1. For any e strictly between one and b the loss (16/k)^k is at most exp(−eu) for large u. [Order.lean](Order.lean) and [Upper.lean](Upper.lean) implement this estimate and pass to rate pairs. Taking b arbitrarily close to one gives the matching upper bound.
