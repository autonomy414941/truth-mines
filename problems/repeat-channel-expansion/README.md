# Large-alphabet capacity of deletion and repetition channels

Status: solved

## Target

Determine the first correction beyond p ln q − h(p) for the q-ary iid repeat channel when the positive copy count can confound a single survivor with two of them. Here p is the probability of at least one copy, strictly between zero and one. Primary example: each letter is independently deleted, sent once or sent twice, with fixed positive probabilities. Compare [Cheraghchi and Ribeiro](https://arxiv.org/abs/1910.07199), [sticky channel results](https://arxiv.org/abs/2607.28281) and the [pure deletion expansion](https://github.com/tomato414941/truth-mines/pull/556).

## Central gap

Verified correction −p² ln ln(q)/(q |ln(1−p)|). The receiver cannot reliably distinguish two identical consecutive survivors from one repeated symbol. A source avoiding repeats at about ln ln(q)/|ln(1−p)| input lags pays an output entropy loss at only p times that many lags.

## Ruled out

- Argument: revealing every positive copy count as a separate block would give the pure deletion channel with a positive order 1/q correction and would lose the ambiguity in the problem.

## Approach

Lean already checks the channel in run-length coordinates, the mutual information tests, and a fixed fractional saving on log q for each extra survivor in a run. Use a surrogate law that normally emits a singleton length but with probability 1/q draws the duration of a geometric number of survivors. Two-survivor runs get a strict discount thanks to a common atom with the singleton. The conditional cost of the collapsed trace is bounded by the mask cost plus a constant times geometrically discounted equal pairs. To charge the first flag, the only ambiguity after a deletion requires either the current symbol or the preceding retained symbol at the next retained position.

The converse is complete in Lean. A sum of missing distinct-letter counts on all shorter prefixes pays for the exceptional case where a repeat already occurred inside the current window. For output lag weights r and t (1/2 ≤ r < t < 1), independent deletion replaces them on the input side by d+p r and d+p t, with common factor p². Split the input lags at ln ln q / |ln d|. Before the split, spend the log q saving on adjacent matches. After it, dominate the r score by the t score. The window coefficient can approach p/|ln d|.

## Construction

The lower bound matches in Lean for every finite positive copy distribution. The source avoids K preceding letters. A decoder guesses the deletion mask and the hidden repeats from the collapsed trace. It fills deleted coordinates using the known survivors on both sides. A counter for each visible symbol records how many positions it can exclude. The only overlap to pay for is a repetition within distance 2K.

## Extension

Lean proves the expansion for countably supported copy laws by taking the supremum over finite cutoffs for each observed run length. An overlapping pair of durations remains overlapping at every resolution with uniform lower bounds on both masses. The Poisson case has coefficient (1−exp(−λ))²/λ for all λ>0. The equivalence of the finite-resolution formula with countable output information and the operational coding theorem for finite mean are external.

## Next

The expansion has been reviewed and merged. The next open case for repeat channels is disjoint support for one versus two positive counts with possible overlaps only for longer runs.

## Branch / PR

repeat-channel-expansion, [PR #601](https://github.com/tomato414941/truth-mines/pull/601). Both reviewers approved. Build and compiled audit passed on all 29 modules.
