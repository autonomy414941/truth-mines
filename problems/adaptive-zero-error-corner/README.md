# Endpoint behavior for zero-error feedback on Blackwell's binary multiplying channel

Status: open

## Target

Determine the order of the forward rate at reverse rate 1−d as d tends to zero for fixed-length, adaptive zero-error exchange. See [van Overveld (1991), p. 98](https://pure.tue.nl/ws/files/3509975/345254.pdf#page=106) on adaptive zero error, [Bloemen (1996), §2.7](https://pure.tue.nl/ws/portalfiles/portal/1340998/463500.pdf#page=61) on fixed-length and variable-length criteria.

## Central gap

Time division attains d. For vanishing error the forward rate grows as h₂(d)/2 to first order, with the correction settled by [PR #565](https://github.com/tomato414941/truth-mines/pull/565). [PR #595](https://github.com/tomato414941/truth-mines/pull/595) bounds the nonadaptive zero-error rate by 101d/42. The strict symmetric zero-error feedback gain [PR #593](https://github.com/tomato414941/truth-mines/pull/593) leaves the adaptive endpoint order undetermined.

## Ruled out

- Argument: an induction splitting the family of input words at the first coordinate relies on the remaining word being independent of the output. With feedback the same message may have different remaining codewords.
- Argument: a naive ℓᵖ operator norm induction for the admissible-pair matrix at a history fails. The pattern [[0,1],[1,1]] can split into the off-diagonal matching and the bottom-right singleton by one AND. Both have norm one while the pth power of the original norm exceeds two for every p>1, by testing (ε,1) for small positive ε.

## Next

Look for an amortized quantity accounting for the creation of a missing rectangle in an earlier round. Also investigate correlated zero-error strategies that might produce a divergent forward to deficit ratio.

## Branch / PR

No submission yet.

## Matching strategy

Lower candidate. Send one of L columns by marking it with a zero until acknowledged. The reverse sender has an arbitrary T-by-L bit matrix with no column entirely zero, and T ordinary r-bit tags excluding one reserved word. In each round it sends a row, compares with output and replaces exactly the first successful tag by the reserved word. The first sender then stops marking. Resend the displaced tag at the end. At the single successful round the marked bit was a one. Before that it was zero. This permits perfect decoding, in T(L+r)+r uses. Choose T about log₂ L and r about log₂ T. The loss is only r+O(1) bits. Time sharing with one-way communication handles intermediate deficits.

Converse candidate. Combine the two path likelihoods with exponents 1−1/k, 1/k and a right history size raised to 1+1/k. The left prediction is fair when active. At right active fraction y use output-zero amplitude u chosen as 16/k if |y−1/2|≤1/k and 3/4 otherwise. Output-one amplitude 1−u^k suffices. For a silent left bit, (1−y)^(1+1/k)+u y^(1+1/k) ≥ 1/2. For an active bit the slack in (1−y)^(1+1/k)+y^(1+1/k) ≥ 2^(−1/k)(1+(y−1/2)^2/k) pays for (3/4)^k off center. The loss at the center is at most (16/k)^k. Hölder should give log |A| ≤ k(n ln 2−log |B|) + O(nk(16/k)^k), enough with k ~ ln(1/d)/ln ln(1/d) to match the lower bound. Aim at the exact limit in Lean.
