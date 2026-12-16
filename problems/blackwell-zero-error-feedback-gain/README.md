# Does feedback improve zero-error communication over the binary multiplying channel?

Status: open

## Target

Determine if Blackwell's binary multiplying channel has strictly larger symmetric deterministic fixed-length zero-error capacity with feedback than without. Without feedback the sharp rate is log₂(3/2), by [Tolhuizen (2000)](https://doi.org/10.1109/18.841182) and [Fang–Huang (2026)](https://arxiv.org/abs/2609.01483) on cancellative pairs. See also [van Overveld (1991), p. 98](https://pure.tue.nl/ws/files/3509975/345254.pdf#page=106) on adaptive zero error.

## Central gap

The previous zero-error problem concerned comparison to vanishing-error feedback rates. [PR #575](https://github.com/tomato414941/truth-mines/pull/575) proves the symmetric upper bound 0.623 and [PR #579](https://github.com/tomato414941/truth-mines/pull/579) excludes a Shannon product-input point. Neither determines the comparison with nonadaptive zero error.

## Ruled out

- Argument: representing full feedback strategies by a single set of zero coordinates ignores that these coordinates can depend on the transcript. Cancellative pairs give the exact nonadaptive baseline only.

## Next

For a fixed k-use pair of strategy alphabets and nonnegative weights on each side, measure the largest weight of a single transcript conditional on each opposite label. Try to make the geometric mean of the sums of own weight divided by opposite maximum exceed (3/2)^k. If so, convert the witness to a zero-error code by random list thinning on repeated blocks and interactive list disambiguation with sublinear overhead.

## Branch / PR

No submission yet.

## New approach

Small-block optimization did not improve on 1.5^k. Instead use all sets of m silences in a word of length 3m. The output shows their union, with size 2m−u where u is the intersection size. If u≥wm, spend at most (2−w)m further queries on union coordinates, testing both silences to reveal their intersection. Otherwise each terminal has at most binom(m,u) possible opposite messages. If a perfect code has rate r>h₂(w)/(2−w), repeat it to send a random bin label of more than h₂(w)m bits. A union bound over all neighbor lists and labels gives a deterministic choice reducing every candidate list to constant size. Disambiguate by sending a bounded number of coordinate indices and replying with bits, adding only O(log m) channel uses. This yields rate 3 h₂(1/3)/(5−w). Starting at time division r=.5, iterate w=.27,.365,.383,.386 to cross .597. Aim to check the no-feedback comparison too.
