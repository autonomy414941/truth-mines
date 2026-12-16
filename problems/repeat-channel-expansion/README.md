# Large-alphabet capacity of deletion and repetition channels

Status: open

## Target

Determine the first correction beyond p ln q − h(p) for the q-ary iid repeat channel when the positive copy count can confound a single survivor with two of them. Here p is the probability of at least one copy, strictly between zero and one. Primary example: each letter is independently deleted, sent once or sent twice, with fixed positive probabilities. Compare [Cheraghchi and Ribeiro](https://arxiv.org/abs/1910.07199), [sticky channel results](https://arxiv.org/abs/2607.28281) and the [pure deletion expansion](https://github.com/tomato414941/truth-mines/pull/556).

## Central gap

Conjectured correction −p² ln ln(q)/(q |ln(1−p)|). The receiver cannot reliably distinguish two identical consecutive survivors from one repeated symbol. Can one show that near-optimal sources have to avoid repeats at about ln ln(q)/|ln(1−p)| input lags, while charging the output entropy loss at only p times that many lags?

## Ruled out

- Argument: revealing every positive copy count as a separate block would give the pure deletion channel with a positive order 1/q correction and would lose the ambiguity in the problem.

## Next

For the converse use the collapsed trace and a reference law on the actual run lengths, with a penalty proportional to ln q for adjacent equal survivors. Interpolate two geometrically discounted match counts with that penalty. For the lower bound generate a uniform input avoiding a short window of letters. Count completions of the missing positions conditional on visible letters, accounting for collisions between opposite sides of each gap.

## Branch / PR

No submission yet.
