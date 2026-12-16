# Does feedback improve zero-error communication over the binary multiplying channel?

Status: solved

## Target

Determine if Blackwell's binary multiplying channel has strictly larger symmetric deterministic fixed-length zero-error capacity with feedback than without. Without feedback the sharp rate is log₂(3/2), by [Tolhuizen (2000)](https://doi.org/10.1109/18.841182) and [Fang–Huang (2026)](https://arxiv.org/abs/2609.01483) on cancellative pairs. See also [van Overveld (1991), p. 98](https://pure.tue.nl/ws/files/3509975/345254.pdf#page=106) on adaptive zero error.

## Central gap

Closed in Lean. Feedback achieves 0.5972, strictly more than 0.0122 above the nonadaptive capacity. The proof includes the nonadaptive converse with the same fixed-length criterion. The separate [PR #575](https://github.com/tomato414941/truth-mines/pull/575) gives the upper bound 0.623 and [PR #579](https://github.com/tomato414941/truth-mines/pull/579) excludes a Shannon product-input point.

## Ruled out

- Argument: representing full feedback strategies by a single set of zero coordinates ignores that these coordinates can depend on the transcript. Cancellative pairs give the exact nonadaptive baseline only.
- Lean: equality of the two capacities is impossible, by `TruthMines.BMC.Feedback.feedback_gain` and `feedback_achievable`.

## Protocol

Use all sets of m silences in a word of length 3m. The output shows their union, with size 2m−u where u is the intersection size. If u≥wm, spend at most (2−w)m further queries on union coordinates, testing both silences to reveal their intersection. Otherwise each terminal has at most binom(m,u) possible opposite messages. If a perfect code has rate r>h₂(w)/(2−w), repeat it to send a bin label. A union bound over all neighbor lists and labels gives a deterministic choice reducing every candidate list to constant size. Disambiguate by sending a bounded number of coordinate indices and replying with bits. With m=10⁸t, 4t additional uses suffice. Starting at time division r=.5, iterate w=.270,.365,.382,.386,.387. All lengths are fixed, though extremely large. The nonadaptive converse comes from Fang–Huang's mask with odds two.

## Next

The exact feedback zero-error capacity is open in [0.5972,0.623]. A significant next question is whether it reaches Shannon's symmetric independent-input value. For the lower bound a hard subproblem is exchanging two disjoint sets of known sizes, each knowing only its own set, via AND queries.

## Branch / PR

`zero-error-feedback-gain`, [PR #593](https://github.com/tomato414941/truth-mines/pull/593), Ready. Local build, compiled audit of 36 Lean modules and static gate passed.
