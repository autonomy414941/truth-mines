# Upper bound for two-dimensional oriented site percolation

Status: open

## Target

Lower the critical probability upper bound for independent oriented site percolation with steps east and north on the square lattice. The 1994 Balister–Bollobás–Stacey bound is 0.7491 as reviewed by [Hartarsky and Szabó, `5.7.2](https://arxiv.org/pdf/2103.15621v1). Numerical estimates are near 0.70549. Aim to close most of the gap.

## Central gap

Need a positive survival bound uniform in time. A nonnegative supermartingale that is one on the empty state and strictly smaller on a singleton suffices. Products of finite matrices that decay exponentially on long dense inputs have trouble giving a compatible drift on arbitrary words.

## Ruled out

- Argument: the 0.72599 printed in the abstract of the 1993 paper is explicitly corrected in the later literature. Compare against both values.
- Argument: one cannot directly use a bond calculation with the same p. A child of two wet parents is open with probability p, not 1−(1−p)².

## Next

Try matrix products over a half-line, with common diffusive tails and local corrections that cancel in the drift sum. The recent [oriented bond proposal](https://github.com/lefttosolve2/open-math-agents/pull/295318) uses a related two-generation method. In the site model, the update depends only on the OR of adjacent bits. Seek an operator comparison exploiting this simplification and shared continuations. Check finite inequalities in exact arithmetic.

## Branch / PR

oriented-site-survival, in progress.
