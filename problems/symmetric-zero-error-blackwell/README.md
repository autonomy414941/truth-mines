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
