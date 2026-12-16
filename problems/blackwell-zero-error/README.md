# Adaptive zero-error capacity of the binary multiplying channel

Status: open

## Target

Determine whether deterministic fixed-length feedback codes for Blackwell's binary multiplying channel can achieve Shannon's independent-input inner bound with zero error. [Van Overveld (1991), p. 98](https://pure.tue.nl/ws/files/3509975/345254.pdf#page=106) poses this question. [Bloemen (1996), end of §2.7](https://pure.tue.nl/ws/portalfiles/portal/1340998/463500.pdf) reports the belief that the fixed-length zero-error region is strictly smaller than the vanishing-error region. The latter already contains 0.6331358 bits per use symmetrically by #572. The symmetric Shannon inner point is about 0.61695.

## Central gap

For worst-case correctness one can change the distribution on pairs of inputs at each joint history. The size of a terminal's set of possible messages telescopes on every path. Can an adversarial distribution reduce the receiving gains at small enough change-of-measure cost to separate the two capacities?

## Ruled out

- Argument: upper bounds on cancellative pairs apply to nonadaptive codes. Their encoders select complete words before either sees a channel output. Here future inputs may depend on all common outputs.

## Next

Combine the two directional Kraft inequalities with a lower bound on tilted path weights, using only the two local fractions of active inputs at every node. First seek a pointwise inequality strong enough to rule out the symmetric Shannon point. Also check asymmetric directions.

## Branch / PR

No submission yet.

## Candidate upper bound

Use two local predictors with nonnegative amplitudes, whose squares sum to at most one. For each fixed message at one end the sum of squared path amplitudes over all opposite messages is at most one, since a perfect code always distinguishes them. Thus the sum of products of left and right amplitudes is at most the square root of the product of the alphabet sizes.

Try an induction for the reverse bound on any perfect history rectangle of sizes a and b with n remaining steps, namely (ab)^(17/16) times 0.615^n. Let x be the active fraction within a local history, and c=(1−x)^(17/16), u=x^(17/16) times the output-zero amplitude when active, v similarly for one. It suffices to ensure cc' + uc' + cu' + vv' ≥ 0.615 for every two active fractions. A grid computation suggests 0.6152 is possible. The resulting symmetric upper rate about 0.623415 would strictly separate fixed-length zero error from vanishing error. It would leave the Shannon inner point open.
