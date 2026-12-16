# Symmetric zero-error capacity with feedback on the binary multiplying channel

Status: open

## Target

Determine if the symmetric point of Shannon's independent-input region, near 0.61695 bits per use in each direction, is achievable with fixed-length zero-error feedback. See [van Overveld (1991), pp. 97–98](https://pure.tue.nl/ws/files/3509975/345254.pdf#page=106) on whether Shannon's inner bound can be achieved with zero error.

## Central gap

[PR #579](https://github.com/tomato414941/truth-mines/pull/579) rules out the full region by an unequal point. For the symmetric question, [PR #575](https://github.com/tomato414941/truth-mines/pull/575) gives a universal 0.623 converse via path weights and history classes. [PR #593](https://github.com/tomato414941/truth-mines/pull/593) achieves 0.5972 by constant-weight silences and adaptive list refinement. [PR #600](https://github.com/tomato414941/truth-mines/pull/600) handles endpoint behavior only.

## Ruled out

- Computation: symmetric optimization of a common one-step rule at fixed power 1.05 on a grid including 0.01 and 0.98 gives a bound near 0.633. Limiting constraints come from pairs of nearly deterministic private classes with one or both highly active. This is diagnostic evidence, not a continuous impossibility certificate.
- Argument: restricting fixed zero sets as in cancellative pairs omits dependence on common output histories.

## Next

Investigate the constraints on jointly reachable private history classes. The one-step bound treats arbitrary correlations as free. Can temporal or structural constraints improve the bound enough to exclude the symmetric independent point? Also examine achievable rates using the disjoint-set exchange left by an initial constant-weight block.

## Branch / PR

No submission yet.

## Disjoint-set approach

The old free-correlation bound has a structural difficulty even when grouping steps. A product of adverse one-use distributions over pairs of active fractions is available to the adversary if the bound still allows arbitrary private-class correlations at the start of each block. This motivates returning to achievability.

After one use per coordinate, with each party silencing m of the N positions, let U be the publicly observed union. On U the complements of the two silence sets are disjoint P,Q of equal sizes. Put p=|P|/|U|. The previous protocol spends min(1,(1−p)h₂(p/(1−p))/r) uses per coordinate to exchange these sets, either by testing for gaps everywhere or by list coloring at rate r. Improving this choice around p between 1/3 and 0.39 may close the gap. A numerical two-stage test with fresh independent local labels and a single common query rule for each coordinate did not improve the direct gap query at p=1/3. Investigate larger local trees and variable transcript lengths with weighted residual list bounds.

## Two rounds with an extra payload

A promising construction predicts the lower bound log₂ α ≈ 0.605380, where α³ = α+2. The old lower bound had two mutually exclusive strategies, intersection or private labels. Here both are used in each hard branch.

Each party selects m silences among n positions and has an additional n bits of payload. The first output gives the union, with size 2m−i where i counts shared silences. Inside it the complements are disjoint j-subsets with j=m−i. Let k=max(⌊m/2⌋−i,0). Mark j−k of the j positions by zeros, leaving k unmarked. Choosing the unmarked subset encodes up to binom(j,k) extra labels. One AND on each union position reveals all marked locations. Each terminal knows their ownership since the two j-sets are disjoint. The remaining list has at most binom(i+k,k) times the ceiling of 2ⁿ/binom(j,k) candidates. Resolve by the list coding argument of #593.

The crucial ratio binom(i+k,k)/binom(j,k) is binom(m,i)/binom(m,i+k). Thus at price r in nats, writing x=exp r, the second-stage cost excluding the n-bit payload is at most m ln(x(x+1)/2)+O(ln m), including i above one half by AM–GM. Choosing m by averaging the binomial expansion of (1+2/(x(x+1)))ⁿ gives a strict upgrade for x³<x+2. The goal is the full cubic lower bound in Lean.
