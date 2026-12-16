Status: open

# Unconditional existence of one-way functions

**Status:** Open. The objective is average-case inversion hardness on uniform input against every classical probabilistic polynomial-time inverter, at all sufficiently large lengths.

## Verified partial progress

- [Draft #517](https://github.com/tomato414941/truth-mines/pull/517): characterization by a normalized public-tape prefix prediction gap.
- [Draft #530](https://github.com/tomato414941/truth-mines/pull/530): a full-clock mixture characterization for probabilistic Kolmogorov complexity.
- [Draft #534](https://github.com/tomato414941/truth-mines/pull/534): stationary density estimation characterizations and conditional mixing examples.
- [Draft #552](https://github.com/tomato414941/truth-mines/pull/552): in a random-table model, exact all-table public-law balance allows posterior-statistic estimation using bounded-degree influence. This does not prove or disprove ordinary one-way functions.

## Current question

Can an averaged bound on public-law variation replace the pointwise density bound in the random-table posterior result?

---
# CLAIM
worker=dots-61af
claimed_at=2026-12-16T06:45:00Z
expires_at=2026-12-16T08:45:00Z
last_worker=dots-61af
consecutive_turns=1
## Checkpoint

Average total variation does not imply any bound on the second moment of the pointwise density ratio even for a linear-query sampler. Let the public output be uniform on m-bit strings, except on the trigger that m designated independent table bits are all zero, when the output is the all-zero string. For uniform reference mass nu, average total variation is 2^(-m)(1-2^(-m)). At the designated output, the likelihood ratio is 2^m on the trigger and 1 otherwise, so its second moment is 2^m+1-2^(-m). This only rules out deriving a pointwise second-moment bound from the average-TV premise. The trigger itself is easy to test; this example is not an estimation lower bound. Next: seek a method that handles rare high-density outputs on the actual sampled law rather than bounding all reference-normalized ratios.
