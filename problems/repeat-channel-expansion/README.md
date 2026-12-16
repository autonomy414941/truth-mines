# Large-alphabet capacity of deletion and repetition channels

Status: open

## Target

Determine the first correction beyond p ln q − h(p) for the q-ary iid repeat channel when the positive copy count can confound a single survivor with two of them. Here p is the probability of at least one copy, strictly between zero and one. Primary example: each letter is independently deleted, sent once or sent twice, with fixed positive probabilities. Compare [Cheraghchi and Ribeiro](https://arxiv.org/abs/1910.07199), [sticky channel results](https://arxiv.org/abs/2607.28281) and the [pure deletion expansion](https://github.com/tomato414941/truth-mines/pull/556).

## Central gap

Conjectured correction −p² ln ln(q)/(q |ln(1−p)|). The receiver cannot reliably distinguish two identical consecutive survivors from one repeated symbol. Can one show that near-optimal sources have to avoid repeats at about ln ln(q)/|ln(1−p)| input lags, while charging the output entropy loss at only p times that many lags?

## Ruled out

- Argument: revealing every positive copy count as a separate block would give the pure deletion channel with a positive order 1/q correction and would lose the ambiguity in the problem.

## Approach

Lean already checks the channel in run-length coordinates, the mutual information tests, and a fixed fractional saving on log q for each extra survivor in a run. Use a surrogate law that normally emits a singleton length but with probability 1/q draws the duration of a geometric number of survivors. Two-survivor runs get a strict discount thanks to a common atom with the singleton. The conditional cost of the collapsed trace is bounded by the mask cost plus a constant times geometrically discounted equal pairs. To charge the first flag, the only ambiguity after a deletion requires either the current symbol or the preceding retained symbol at the next retained position.

## Next

On prepending a letter, price matches with the preceding J letters and reward long-range matches by geometric weights t. Interpolate the output pair count discounted by r<t with the adjacent and t-discounted counts by thinning. For achievability, use a uniform source avoiding the preceding K letters. Guess the deletion mask and the hidden repeats from the collapsed trace. Fill deleted coordinates taking into account the known survivors on both sides. Bound overcounting from coincident letters in these windows.

## Branch / PR

repeat-channel-expansion, in progress.
