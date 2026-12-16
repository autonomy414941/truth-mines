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
