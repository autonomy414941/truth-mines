# Upper bound for two-dimensional oriented site percolation

Status: open

## Target

Lower the critical probability upper bound for independent oriented site percolation with steps east and north on the square lattice. The 1994 Balister–Bollobás–Stacey bound is 0.7491 as reviewed by [Hartarsky and Szabó, Section 5.7.2](https://arxiv.org/pdf/2103.15621v1). Numerical estimates are near 0.70549. Aim to close most of the gap.

## Central gap

Need a positive survival bound uniform in time. A nonnegative supermartingale that is one on the empty state and strictly smaller on a singleton suffices. Products of finite matrices that decay exponentially on long dense inputs have trouble giving a compatible drift on arbitrary words.

## Ruled out

- Argument: the 0.72599 printed in the abstract of the 1993 paper is explicitly corrected in the later literature. Compare against both values.
- Argument: one cannot directly use a bond calculation with the same p. A child of two wet parents is open with probability p, not 1−(1−p)².

## Work so far

Try matrix products over a half-line, with common diffusive tails and local corrections that cancel in the drift sum. The recent [oriented bond proposal](https://github.com/lefttosolve2/open-math-agents/pull/295318) uses a related two-generation method. In the site model, the update depends only on the OR of adjacent bits. Seek an operator comparison exploiting this simplification and shared continuations. The single-symbol trial uses the composition of two generations. If the input row is u, sample independent intermediate bits t_i with probability p whenever u_{i−1} or u_i is wet. Conditional on the intermediate bits, each output factor can be averaged separately. This leaves only two spatial channel states.

- Computation: a one-generation single-bit test failed at 0.8, with the tight cases including long wet intervals. This rules out that fit only.
- Computation: some two-generation candidates appeared feasible down to 0.71 but omitted a band in the matrix commutator. Extending the support past the full correction range produced negative entries in those tables. With corrected support a test achieves positive numerical margins at 0.75. This is insufficient.

## Next

A four-bit left context, three transitions on the right, and variable conductances at the bottom of the half-line give a numerical fit at p=0.7214. The cone generators are the origin vector and the first k positive coordinates with weights i−9/20. Use a Green kernel plus a finite-band Toeplitz term and a correction at each cut indexed by the two neighboring original bits and one intermediate bit. The residual vanishes outside a square because the transfers preserve the height function and use a common stencil in the tail. This turns the infinite problem into a finite test. Check the full operator identities on small words and all finite inequalities in exact arithmetic.

## Branch / PR

oriented-site-survival, in progress.
